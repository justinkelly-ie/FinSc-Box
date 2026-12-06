module FinScBox.SpreadPoly

import Data.Nat
import FinScBox.BoxInt
import FinScBox.Interfaces
import FinScBox.Box
import FinScBox.RecBox
import FinScBox.TimeStream

%default total

------------------------------------------------------------------------
-- 5. PUREMULTISET SPREAD POLYNUMBERS & GOH CYCLOTOMIC FACTORS
------------------------------------------------------------------------

||| Monomial indeterminate `x = { { [] : 1 } : 1 }` inside `(RecBox BoxInt)`.
||| Because `Num (RecBox BoxInt)` defines `(+)` = `unionRecBox`, `(*)` = `mulRecBox` (Cauchy convolution),
||| and `fromInteger c` = `{ [] : c }` (degree-0 constant `c * x^0`), every polynomial in `Z[x]`
||| is natively a `(RecBox BoxInt)` with zero extra types.
public export
polyX : RecBox BoxInt
polyX = wrapRecBox (scalarKeyRecBox 1)

||| 3-term Cigler-Herbig scaled spread polynomial recurrence directly in `(RecBox BoxInt)`:
|||   `Z_{n+3}(x) = (3 - x) * Z_{n+2}(x) + (x - 3) * Z_{n+1}(x) + Z_n(x)`
public export
spreadZ : Nat -> RecBox BoxInt
spreadZ Z               = emptyRecBox
spreadZ (S Z)           = polyX
spreadZ (S (S Z))       = 4 * polyX - polyX * polyX
spreadZ (S (S (S Z)))   = 9 * polyX - 6 * polyX * polyX + polyX * polyX * polyX
spreadZ (S (S (S (S k)))) =
  go k polyX (4 * polyX - polyX * polyX) (9 * polyX - 6 * polyX * polyX + polyX * polyX * polyX)
  where
    stepSpreadZ : RecBox BoxInt -> RecBox BoxInt -> RecBox BoxInt -> RecBox BoxInt
    stepSpreadZ zn zn1 zn2 = (3 - polyX) * zn2 + (polyX - 3) * zn1 + zn

    go : Nat -> RecBox BoxInt -> RecBox BoxInt -> RecBox BoxInt -> RecBox BoxInt
    go Z       zn zn1 zn2 = stepSpreadZ zn zn1 zn2
    go (S rem) zn zn1 zn2 = go rem zn1 zn2 (stepSpreadZ zn zn1 zn2)

||| O(1) degree extractor for univariate polynomial keys `scalarKeyRecBox d` (`[]` -> `0`, `{[]:d}` -> `d`).
public export
polyMonomialDeg : (RecBox BoxInt) -> Nat
polyMonomialDeg m = maybe 0 boxToNat (extractScalarKeyRecBox m)

||| Algebraic derivative `d/dx` on univariate `(RecBox BoxInt)` polynomials in `Z[x]`:
||| `c * x^0 -> 0`, `c * x^(S d) -> (c * cast (S d)) * x^d`.
public export
derivePoly : RecBox BoxInt -> RecBox BoxInt
derivePoly =
  foldMapRecBox (\k, c =>
    case polyMonomialDeg k of
      Z     => emptyRecBox
      S deg => singletonRecBox (scalarKeyRecBox (cast deg)) (c * cast (S deg)))

||| Extracts `(leadDeg, leadCoeff)` of a non-zero `(RecBox BoxInt)` polynomial in `Z[x]`.
public export
polyLeadTerm : RecBox BoxInt -> Maybe (Nat, BoxInt)
polyLeadTerm =
  foldRecBox (\k, c, best =>
               if boxIsZero c then best
               else let d = polyMonomialDeg k
                    in case best of
                         Nothing      => Just (d, c)
                         Just (bd, _) => if d >= bd then Just (d, c) else best)
             Nothing

||| Highest degree `eMax` of a univariate `RecBox BoxInt` polynomial (`0` when empty/constant).
public export
polyDegree : RecBox BoxInt -> Nat
polyDegree = maybe 0 fst . polyLeadTerm

||| Exact Euclidean polynomial quotient in `Z[x]` over `(RecBox BoxInt)` when leading terms divide cleanly.
public export
divExactPoly : (RecBox BoxInt) -> (RecBox BoxInt) -> RecBox BoxInt
divExactPoly num den =
  case (polyLeadTerm num, polyLeadTerm den) of
    (Just (dNum, _), Just (dDen, cDen)) => go (S dNum) dDen cDen emptyRecBox num
    _ => emptyRecBox
  where
    go : Nat -> Nat -> BoxInt -> (RecBox BoxInt) -> (RecBox BoxInt) -> RecBox BoxInt
    go Z        _    _    qAcc _   = qAcc
    go (S remF) dDen cDen qAcc rem =
      case polyLeadTerm rem of
        Nothing => qAcc
        Just (dRem, cRem) =>
          if dRem < dDen
            then qAcc
            else
              let q = divBox cRem cDen
                  r = modBox cRem cDen
              in if r /= 0 || q == 0
                   then qAcc
                   else
                     let shift = minus dRem dDen
                         term  = singletonRecBox (scalarKeyRecBox (cast shift)) q
                     in go remF dDen cDen (qAcc + term) (rem - term * den)

||| Builds the divisor-factor `Box (RecBox BoxInt) Nat` mapping each divisor `d | n` to `Psi_d(x)`
||| (`gohDivisorBox 0 = BoxLeaf`, `lookupBox n (gohDivisorBox n) = Psi_n(x)`).
public export
gohDivisorBox : Nat -> Box (RecBox BoxInt) Nat
gohDivisorBox Z = BoxLeaf
gohDivisorBox n =
  let tbl = go n 1 BoxLeaf
  in filterBox (\d => dividesNatPos d n) tbl
  where
    dividesNatPos : Nat -> Nat -> Bool
    dividesNatPos Z _ = False
    dividesNatPos d m = remLoop m m
      where
        remLoop : Nat -> Nat -> Bool
        remLoop _     Z     = True
        remLoop Z     (S _) = False
        remLoop (S f) remM  = if remM < d then False else remLoop f (minus remM d)

    lookupPsi : Nat -> Box (RecBox BoxInt) Nat -> RecBox BoxInt
    lookupPsi d t = let p = lookupBox d t in if p == emptyRecBox then 1 else p

    stripDivs : Nat -> Nat -> Nat -> (RecBox BoxInt) -> Box (RecBox BoxInt) Nat -> RecBox BoxInt
    stripDivs Z       _ _ cur _   = cur
    stripDivs (S rem) d k cur tbl =
      if d >= k then cur
      else let nxt = if dividesNatPos d k then divExactPoly cur (lookupPsi d tbl) else cur
           in stripDivs rem (S d) k nxt tbl

    go : Nat -> Nat -> Box (RecBox BoxInt) Nat -> Box (RecBox BoxInt) Nat
    go Z       _ acc = acc
    go (S rem) k acc =
      let psi = stripDivs k 1 k (spreadZ k) acc
      in go rem (S k) (setBox k psi acc)

||| Computes the `n`-th irreducible Cigler-Herbig spread polynomial factor `Psi_n(x)` for any `n >= 1`
||| (`gohPsiFactor 0 = 1`).
public export
gohPsiFactor : Nat -> RecBox BoxInt
gohPsiFactor Z = 1
gohPsiFactor n =
  let p = lookupBox n (gohDivisorBox n)
  in if p == emptyRecBox then 1 else p

||| Multiset `{ Psi_d(x) : 1 | d | n }` of irreducible Cigler-Herbig spread polynomial factors of `Z_n(x)`.
||| Collapsing with `productRecBox` (`*`) recovers `spreadZ n`; `+`, `-`, `.*.` act directly on factors (zero `List`).
public export
gohDivisorFactors : Nat -> RecBox BoxInt
gohDivisorFactors n =
  foldBox (\_, psi, acc => acc <+> wrapRecBox psi) emptyRecBox (gohDivisorBox n)


public export
evalPolyAt : Num a => RecBox BoxInt -> a -> a
evalPolyAt =
  \p, x =>
    foldRecBox (\k, c, acc =>
                  let deg = polyMonomialDeg k
                  in acc + fromInteger (unwrapBox c) * powNatNum x deg)
               (fromInteger 0)
               p

||| Evaluates the degree-`deg` homogenization `den^deg * P(num / den)` of a `(RecBox BoxInt)` polynomial `P`,
||| connecting rational spread evaluation `Z_y(4 * B_1^2 / R_1^2)` to integer Pythagorean powers `4 * B_y^2`.
public export
evalHomogPoly : (deg : Nat) -> RecBox BoxInt -> (num, den : BoxInt) -> BoxInt
evalHomogPoly deg p num den =
  foldRecBox (\k, c, acc =>
                let d = polyMonomialDeg k
                in acc + c * powNatNum num d * powNatNum den (minus deg d))
             0
             p

||| Streams irreducible Cigler-Herbig spread polynomial factors `Psi_d(x)` across ticks `d = 1..n`.
public export
streamGohDivisorFactors : (n : Nat) -> TimeStream OpenFuture (RecBox BoxInt)
streamGohDivisorFactors n =
  let divs = gohDivisorBox n
  in MkTimeStream 1 (\d =>
       if d == 0 || d > n
         then StreamDone
         else let p = lookupBox d divs
              in if isEmptyRecBox p then StreamSkip else StreamYield p)

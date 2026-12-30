module FinScBox.PolyNumber

import Data.Nat
import Decidable.Equality
import FinScBox.BoxInt
import FinScBox.Interfaces
import FinScBox.Coord
import FinScBox.Box
%default total

------------------------------------------------------------------------
-- INTEGER POLYNUMBERS (`PolyNumber = Box BoxInt Nat`) & STERLING DEFINITION
------------------------------------------------------------------------

||| Univariate integer polynumber `sum_{d >= 0} c_d * x^d` represented directly as `Box BoxInt Nat`,
||| sharing the `MonoidCoord k => Num (Box BoxInt k)` monoid-ring algebra with multivariate `Box BoxInt (Space n)`.
public export
PolyNumber : Type
PolyNumber = Box BoxInt Nat

||| Sterling recognition predicate certifying canonical AVL balance, strict `Nat` key order, and zero-pruning.
public export
isPolyNumber : PolyNumber -> Bool
isPolyNumber = isCanonicalBox

||| Total `Dec` recognizer certifying external or constructed `PolyNumber` candidates.
public export
recognizePolyNumber : (p : PolyNumber) -> Dec (isPolyNumber p = True)
recognizePolyNumber = recognizeBy isPolyNumber

||| Smart constructor packing a verified `PolyNumber` into a certified `Subset`.
public export
toPolyNumber : (p : PolyNumber) -> Maybe (Subset PolyNumber (\x => isPolyNumber x = True))
toPolyNumber = toSubsetBy isPolyNumber

||| Monomial indeterminate `x = { 1 : 1 }` inside `PolyNumber`.
public export
polyX : PolyNumber
polyX = singletonBox 1 (MkBoxInt 1)

||| Algebraic derivative `d/dx` on univariate `PolyNumber`s in `Z[x]`:
||| `c * x^0 -> 0`, `c * x^(S d) -> (c * cast (S d)) * x^d`.
public export
derivePoly : PolyNumber -> PolyNumber
derivePoly =
  foldMapBox (\deg, c =>
    case deg of
      Z   => BoxLeaf
      S d => singletonBox d (c * cast (S d)))

||| Extracts `(leadDeg, leadCoeff)` of a non-zero `PolyNumber` in O(log N) right-spine steps.
public export
polyLeadTerm : PolyNumber -> Maybe (Nat, BoxInt)
polyLeadTerm = maxEntryBox

||| Highest degree `eMax` of a univariate `PolyNumber` (`0` when empty/constant).
public export
polyDegree : PolyNumber -> Nat
polyDegree = maybe 0 fst . polyLeadTerm

||| Exact Euclidean polynomial quotient in `Z[x]` over `PolyNumber` when leading terms divide cleanly.
public export
divExactPoly : PolyNumber -> PolyNumber -> PolyNumber
divExactPoly num den =
  case (polyLeadTerm num, polyLeadTerm den) of
    (Just (dNum, _), Just (dDen, cDen)) => go (S dNum) dDen cDen BoxLeaf num
    _ => BoxLeaf
  where
    go : Nat -> Nat -> BoxInt -> PolyNumber -> PolyNumber -> PolyNumber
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
                     let term = singletonBox (minus dRem dDen) q
                     in go remF dDen cDen (qAcc + term) (rem - term * den)

||| Evaluates the degree-`deg` homogenization `den^deg * P(num / den)` of a `PolyNumber` `P`
||| in any ring `Num a` (recovering `evalPolyAt p x` at `deg = 0, den = 1` with zero extra `* 1` steps).
public export
evalHomogPoly : Num a => (deg : Nat) -> PolyNumber -> (num, den : a) -> a
evalHomogPoly deg p num den =
  foldBox (\d, c, acc =>
             let remD = minus deg d
                 term = fromInteger (unwrapBox c) * powNatNum num d
             in acc + (if remD == 0 then term else term * powNatNum den remD))
          (fromInteger 0)
          p

||| Evaluates a `PolyNumber` at any `Num a` value `x`.
public export
evalPolyAt : Num a => PolyNumber -> a -> a
evalPolyAt p x = evalHomogPoly 0 p x (fromInteger 1)

||| Multivariate symbolic indeterminate `x_i` (`1` at unit basis vector `e_i` in `Z[x_0, ..., x_{n-1}]`).
public export
polyVar : {n : Nat} -> Fin n -> Box BoxInt (Space n)
polyVar i = singletonBox (unitSpace i) (MkBoxInt 1)

------------------------------------------------------------------------
-- CIGLER-HERBIG SCALED SPREAD POLYNUMBERS & GOH DIVISOR FACTORIZATION
------------------------------------------------------------------------

||| 3-term Cigler-Herbig scaled spread polynomial recurrence directly in `PolyNumber`:
|||   `Z_{n+3}(x) = (3 - x) * Z_{n+2}(x) + (x - 3) * Z_{n+1}(x) + Z_n(x)`
public export
spreadZ : Nat -> PolyNumber
spreadZ Z                 = BoxLeaf
spreadZ (S Z)             = polyX
spreadZ (S (S Z))         = 4 * polyX - polyX * polyX
spreadZ (S (S (S Z)))     = 9 * polyX - 6 * polyX * polyX + polyX * polyX * polyX
spreadZ (S (S (S (S k)))) =
  go k polyX (4 * polyX - polyX * polyX) (9 * polyX - 6 * polyX * polyX + polyX * polyX * polyX)
  where
    stepSpreadZ : PolyNumber -> PolyNumber -> PolyNumber -> PolyNumber
    stepSpreadZ zn zn1 zn2 = (3 - polyX) * zn2 + (polyX - 3) * zn1 + zn

    go : Nat -> PolyNumber -> PolyNumber -> PolyNumber -> PolyNumber
    go Z       zn zn1 zn2 = stepSpreadZ zn zn1 zn2
    go (S rem) zn zn1 zn2 = go rem zn1 zn2 (stepSpreadZ zn zn1 zn2)

||| Builds the divisor-factor `Box PolyNumber Nat` mapping each divisor `d | n` to `Psi_d(x)`
||| (`gohDivisorBox 0 = BoxLeaf`, `lookupBox n (gohDivisorBox n) = Psi_n(x)`).
public export
gohDivisorBox : Nat -> Box PolyNumber Nat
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

    lookupPsi : Nat -> Box PolyNumber Nat -> PolyNumber
    lookupPsi d t = let p = lookupBox d t in if isZero p then 1 else p

    stripDivs : Nat -> Nat -> Nat -> PolyNumber -> Box PolyNumber Nat -> PolyNumber
    stripDivs Z       _ _ cur _   = cur
    stripDivs (S rem) d k cur tbl =
      if d >= k then cur
      else let nxt = if dividesNatPos d k then divExactPoly cur (lookupPsi d tbl) else cur
           in stripDivs rem (S d) k nxt tbl

    go : Nat -> Nat -> Box PolyNumber Nat -> Box PolyNumber Nat
    go Z       _ acc = acc
    go (S rem) k acc =
      let psi = stripDivs k 1 k (spreadZ k) acc
      in go rem (S k) (setBox k psi acc)

||| Computes the `n`-th irreducible Cigler-Herbig spread polynomial factor `Psi_n(x)` for any `n >= 1`
||| (`gohPsiFactor 0 = 1`).
public export
gohPsiFactor : Nat -> PolyNumber
gohPsiFactor Z = 1
gohPsiFactor n =
  let p = lookupBox n (gohDivisorBox n)
  in if isZero p then 1 else p

||| Multiset `{ Psi_d(x) : 1 | d | n }` of irreducible Cigler-Herbig spread polynomial factors of `Z_n(x)`.
||| Collapsing with `productBox` (`*`) recovers `spreadZ n`; `+`, `subM`, `.*.` act directly on factors (zero `List`).
public export
gohDivisorFactors : Nat -> Box BoxInt PolyNumber
gohDivisorFactors n =
  foldBox (\_, psi, acc => addAtKeyBox psi (MkBoxInt 1) acc) BoxLeaf (gohDivisorBox n)

||| Compile-time `QTT 0` check verifying `spreadZ` and `gohPsiFactor` instances satisfy `isPolyNumber`.
public export
0 prfGohSpreadIsPolyNumber :
  (FinScBox.PolyNumber.isPolyNumber (FinScBox.PolyNumber.spreadZ 3) &&
   FinScBox.PolyNumber.isPolyNumber (FinScBox.PolyNumber.gohPsiFactor 2)) = True
prfGohSpreadIsPolyNumber = Refl

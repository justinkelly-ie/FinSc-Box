module FinScBox.PolyNumber

import Data.Nat
import Decidable.Equality
import FinScBox.BoxInt
import FinScBox.Interfaces
import FinScBox.Box
import FinScBox.RecBox

%default total

------------------------------------------------------------------------
-- INTEGER POLYNUMBERS (`PolyNumber = RecBox BoxInt`) & STERLING DEFINITION
------------------------------------------------------------------------

||| Univariate integer polynumber `sum_{d >= 0} c_d * alpha^d` represented directly in `RecBox BoxInt`.
public export
PolyNumber : Type
PolyNumber = RecBox BoxInt

||| True iff `k` is a non-negative monomial exponent key (`[]` for `alpha^0`, `{ [] : d }` with `d > 0` for `alpha^d`).
public export
isPolyMonomialKey : RecBox BoxInt -> Bool
isPolyMonomialKey k =
  isEmptyRecBox k ||
  case extractScalarKeyRecBox k of
    Just d  => d > 0
    Nothing => False

||| Sterling recognition predicate certifying canonical `RecBox BoxInt` form and non-negative monomial keys.
public export
isPolyNumber : PolyNumber -> Bool
isPolyNumber p = isCanonicalRecBox p && allRecBox (\k, _ => isPolyMonomialKey k) p

||| Total `Dec` recognizer certifying external or constructed `PolyNumber` candidates.
public export
recognizePolyNumber : (p : PolyNumber) -> Dec (isPolyNumber p = True)
recognizePolyNumber = recognizeBy isPolyNumber

||| Smart constructor packing a verified `PolyNumber` into a certified `Subset`.
public export
toPolyNumber : (p : PolyNumber) -> Maybe (Subset PolyNumber (\x => isPolyNumber x = True))
toPolyNumber = toSubsetBy isPolyNumber

||| Monomial indeterminate `x = { { [] : 1 } : 1 }` inside `PolyNumber`.
||| Because `Num (RecBox BoxInt)` defines `(+)` = `unionRecBox`, `(*)` = `mulRecBox` (Cauchy convolution),
||| and `fromInteger c` = `{ [] : c }` (degree-0 constant `c * x^0`), every polynomial in `Z[x]`
||| is natively a `PolyNumber` with zero extra wrapper types.
public export
polyX : PolyNumber
polyX = wrapRecBox (scalarKeyRecBox 1)

||| O(1) degree extractor for univariate polynomial keys `scalarKeyRecBox d` (`[]` -> `0`, `{[]:d}` -> `d`).
public export
polyMonomialDeg : RecBox BoxInt -> Nat
polyMonomialDeg m = maybe 0 boxToNat (extractScalarKeyRecBox m)

||| Algebraic derivative `d/dx` on univariate `PolyNumber`s in `Z[x]`:
||| `c * x^0 -> 0`, `c * x^(S d) -> (c * cast (S d)) * x^d`.
public export
derivePoly : PolyNumber -> PolyNumber
derivePoly =
  foldMapRecBox (\k, c =>
    case polyMonomialDeg k of
      Z     => emptyRecBox
      S deg => singletonRecBox (scalarKeyRecBox (cast deg)) (c * cast (S deg)))

||| Extracts `(leadDeg, leadCoeff)` of a non-zero `PolyNumber` in `Z[x]`.
public export
polyLeadTerm : PolyNumber -> Maybe (Nat, BoxInt)
polyLeadTerm =
  foldRecBox (\k, c, best =>
               if boxIsZero c then best
               else let d = polyMonomialDeg k
                    in case best of
                         Nothing      => Just (d, c)
                         Just (bd, _) => if d >= bd then Just (d, c) else best)
             Nothing

||| Highest degree `eMax` of a univariate `PolyNumber` (`0` when empty/constant).
public export
polyDegree : PolyNumber -> Nat
polyDegree = maybe 0 fst . polyLeadTerm

||| Exact Euclidean polynomial quotient in `Z[x]` over `PolyNumber` when leading terms divide cleanly.
public export
divExactPoly : PolyNumber -> PolyNumber -> PolyNumber
divExactPoly num den =
  case (polyLeadTerm num, polyLeadTerm den) of
    (Just (dNum, _), Just (dDen, cDen)) => go (S dNum) dDen cDen emptyRecBox num
    _ => emptyRecBox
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
                     let shift = minus dRem dDen
                         term  = singletonRecBox (scalarKeyRecBox (cast shift)) q
                     in go remF dDen cDen (qAcc + term) (rem - term * den)

||| Evaluates a `PolyNumber` at any `Num a` value `x`.
public export
evalPolyAt : Num a => PolyNumber -> a -> a
evalPolyAt =
  \p, x =>
    foldRecBox (\k, c, acc =>
                  let deg = polyMonomialDeg k
                  in acc + fromInteger (unwrapBox c) * powNatNum x deg)
               (fromInteger 0)
               p

||| Evaluates the degree-`deg` homogenization `den^deg * P(num / den)` of a `PolyNumber` `P`.
public export
evalHomogPoly : (deg : Nat) -> PolyNumber -> (num, den : BoxInt) -> BoxInt
evalHomogPoly deg p num den =
  foldRecBox (\k, c, acc =>
                let d = polyMonomialDeg k
                in acc + c * powNatNum num d * powNatNum den (minus deg d))
             0
             p

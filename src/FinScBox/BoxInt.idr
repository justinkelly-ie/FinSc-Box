module FinScBox.BoxInt

import Data.Nat

%default total

------------------------------------------------------------------------
-- BOXINT SCALAR TYPE & TOTAL INTEGER ARITHMETIC
------------------------------------------------------------------------

||| Signed integer multiplicity scalar in Wildberger's Box Arithmetic.
public export
record BoxInt where
  constructor MkBoxInt
  value : Integer

%inline public export
unwrapBox : BoxInt -> Integer
unwrapBox (MkBoxInt v) = v

public export
finishDivModBit : Integer -> (Integer, Integer) -> (Integer, Integer)
finishDivModBit den (q2, rem) =
  let qShift = if q2 == 0 then 0 else 2 * q2
  in if rem >= den
       then (qShift + 1, rem - den)
       else (qShift, rem)

||| First-order stack-unwinding binary division (`O(log N)` steps, zero `List` or closure allocation,
||| `O(1)` strict `QTT 0` NbE literals at every bit step). Covers quotients up to `2^512`.
public export
divModStepPos : Nat -> Integer -> Integer -> (Integer, Integer)
divModStepPos Z        num _   = (0, num)
divModStepPos (S fuel) num den =
  if num < den
    then (0, num)
    else finishDivModBit den (divModStepPos fuel num (2 * den))

||| Total O(log N) binary integer division and remainder on positive integers (`assert_total`-free, zero `List` allocation).
public export
divModIntegerPos : Integer -> Integer -> (Integer, Integer)
divModIntegerPos num den =
  if den <= 0 || num <= 0
    then (0, if num <= 0 then 0 else num)
    else divModStepPos 512 num den

||| Total O(log N) binary integer quotient on positive integers (`assert_total`-free).
public export
divIntegerPos : Integer -> Integer -> Integer
divIntegerPos num den = fst (divModIntegerPos num den)

public export
finishEuclidSign : Integer -> Integer -> Integer -> (Integer, Integer) -> (Integer, Integer)
finishEuclidSign a b absB (q0, r0) =
  if a >= 0
    then if b > 0 then (q0, r0) else (-q0, r0)
    else if r0 == 0
      then if b > 0 then (-q0, 0) else (q0, 0)
      else let qNeg = -(q0 + 1)
               rNeg = absB - r0
           in if b > 0 then (qNeg, rNeg) else (-qNeg, rNeg)

||| Total O(log N) Euclidean integer division and remainder (`a = q * b + r`, `0 <= r < |b|`,
||| returning `(0, 0)` when `b == 0`; `assert_total`-free).
public export
divModIntegerEuclid : Integer -> Integer -> (Integer, Integer)
divModIntegerEuclid a b =
  if b == 0
    then (0, 0)
    else
      let absA = if a < 0 then -a else a
          absB = if b < 0 then -b else b
      in finishEuclidSign a b absB (divModIntegerPos absA absB)

||| Symmetric truncating division by a strictly positive `BoxInt` denominator (`assert_total`-free).
public export
tdivPosBox : BoxInt -> BoxInt -> BoxInt
tdivPosBox (MkBoxInt v) (MkBoxInt den) =
  if den <= 0
    then MkBoxInt 0
    else if v >= 0
      then MkBoxInt (divIntegerPos v den)
      else MkBoxInt (-(divIntegerPos (-v) den))

||| Symmetric nearest-integer division (half toward zero for even denominators,
||| exact nearest integer for odd denominators) by a strictly positive `BoxInt` (`assert_total`-free).
public export
rdivPosBox : BoxInt -> BoxInt -> BoxInt
rdivPosBox (MkBoxInt v) (MkBoxInt den) =
  if den <= 0
    then MkBoxInt 0
    else let half = divIntegerPos (den - 1) 2
         in if v >= 0
              then MkBoxInt (divIntegerPos (v + half) den)
              else MkBoxInt (-(divIntegerPos ((-v) + half) den))

||| Symmetric truncating division by 2 directly on signed `BoxInt` (`assert_total`-free).
public export
tdiv2Box : BoxInt -> BoxInt
tdiv2Box b = tdivPosBox b (MkBoxInt 2)

||| Total O(log |v|) odd-parity predicate directly on signed `BoxInt` (`assert_total`-free).
public export
isOddBox : BoxInt -> Bool
isOddBox (MkBoxInt v) =
  let a = if v < 0 then -v else v
  in snd (divModIntegerPos a 2) == 1

%inline public export
addBox : BoxInt -> BoxInt -> BoxInt
addBox (MkBoxInt a) (MkBoxInt b) = MkBoxInt (a + b)

%inline public export
subBox : BoxInt -> BoxInt -> BoxInt
subBox (MkBoxInt a) (MkBoxInt b) = MkBoxInt (a - b)

%inline public export
mulBox : BoxInt -> BoxInt -> BoxInt
mulBox (MkBoxInt a) (MkBoxInt b) = MkBoxInt (a * b)

%inline public export
Num BoxInt where
  (+) (MkBoxInt a) (MkBoxInt b) = MkBoxInt (a + b)
  (*) (MkBoxInt a) (MkBoxInt b) = MkBoxInt (a * b)
  fromInteger n = MkBoxInt n

%inline public export
negBox : BoxInt -> BoxInt
negBox (MkBoxInt a) = MkBoxInt (-a)

%inline public export
Neg BoxInt where
  negate (MkBoxInt a) = MkBoxInt (-a)
  (-) (MkBoxInt a) (MkBoxInt b) = MkBoxInt (a - b)

%inline public export
divBox : BoxInt -> BoxInt -> BoxInt
divBox (MkBoxInt a) (MkBoxInt b) = MkBoxInt (fst (divModIntegerEuclid a b))

%inline public export
modBox : BoxInt -> BoxInt -> BoxInt
modBox (MkBoxInt a) (MkBoxInt b) = MkBoxInt (snd (divModIntegerEuclid a b))

public export
Integral BoxInt where
  div = divBox
  mod = modBox

||| Absolute value of a `BoxInt` as a `BoxInt`.
%inline public export
absBox : BoxInt -> BoxInt
absBox (MkBoxInt v) = MkBoxInt (if v < 0 then -v else v)

public export
Abs BoxInt where
  abs = absBox

public export
Cast Nat BoxInt where
  cast n = MkBoxInt (natToInteger n)

public export
Cast Integer BoxInt where
  cast = MkBoxInt

||| Returns True if the `BoxInt` value is zero.
%inline public export
boxIsZero : BoxInt -> Bool
boxIsZero (MkBoxInt v) = v == 0

||| Converts `BoxInt` to `Nat`, clamping negative values to `0`.
public export
boxToNat : BoxInt -> Nat
boxToNat (MkBoxInt v) = if v <= 0 then 0 else integerToNat v

public export
Cast BoxInt Nat where
  cast = boxToNat

%inline public export
Eq BoxInt where
  (MkBoxInt a) == (MkBoxInt b) = a == b

public export
Ord BoxInt where
  compare (MkBoxInt a) (MkBoxInt b) = compare a b

public export
Show BoxInt where
  show (MkBoxInt a) = "[" ++ show a ++ "]"

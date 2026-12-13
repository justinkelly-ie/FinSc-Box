module FinScBox.Interfaces

import public Data.Fin
import Data.Nat
import FinScBox.BoxInt

%default total

public export
eqBy : Eq b => (a -> b) -> a -> a -> Bool
eqBy proj x y = proj x == proj y

public export
compareBy : Ord b => (a -> b) -> a -> a -> Ordering
compareBy proj x y = compare (proj x) (proj y)

-----------------------------------------------------------------------
-- 1. COORDINATE ALGEBRA (`MonoidCoord` & `GroupCoord`)
-----------------------------------------------------------------------

||| Translation-invariant coordinate space supporting additive Cauchy convolution.
public export
interface Ord k => MonoidCoord k where
  combine : k -> k -> k
  origin  : k
  isOrderPreserving : Bool
  isOrderPreserving = False

||| Reversible coordinate space with exact additive inverses.
public export
interface MonoidCoord k => GroupCoord k where
  inverse : k -> k

||| Difference (`a - b = combine a (inverse b)`) over any `GroupCoord k`.
public export
coordSub : GroupCoord k => k -> k -> k
coordSub a b = combine a (inverse b)

-----------------------------------------------------------------------
-- 2. MULTIPLICITY WEIGHTS & CORE MULTISET ALGEBRA OPERATORS
-----------------------------------------------------------------------

||| Core additive zero-pruning group and pointwise Hadamard interface shared by
||| scalars, nested `Box`, and `RecBox c`.
public export
interface Ord v => ZeroGroup v where
  zeroWeight     : v
  isZero         : v -> Bool
  addWeight      : v -> v -> v
  negWeight      : v -> v
  hadamardWeight : v -> v -> v

||| Scalar multiplicity ring (`BoxInt`, `SignedBit`, `MultisetBit`) supporting
||| unit creation, scalar multiplication, magnitude bounds, and ordered groups.
public export
interface ZeroGroup c => MultisetWeight c where
  oneWeight  : c
  mulWeight  : c -> c -> c
  weightMagnitude : c -> Nat
  weightMagnitude w = if isZero w then 0 else 1
  isOrderedGroupWeight : Bool
  isOrderedGroupWeight = False

||| Unified linear multiset algebra shared by scalar weights, `Box v k` (at any nesting depth),
||| and `RecBox c`: scalar scaling (`scaleM`) and inner pairing (`dotM` / `<.>`).
public export
interface (ZeroGroup v, MultisetWeight c) => MultisetAlgebra c v | v where
  scaleM : c -> v -> v
  dotM   : v -> v -> c

||| Peels one positive (`Left`) or negative (`Right`) unit quantum from any `MultisetWeight c`.
public export
peelQuantum : MultisetWeight c => c -> Maybe (Either c c)
peelQuantum w =
  case compare w zeroWeight of
    EQ => Nothing
    GT => Just (Left  (addWeight w (negWeight oneWeight)))
    LT => Just (Right (addWeight w oneWeight))

public export
ZeroGroup BoxInt where
  zeroWeight     = MkBoxInt 0
  isZero         = boxIsZero
  addWeight      = (+)
  negWeight      = negBox
  hadamardWeight = mulBox

public export
MultisetWeight BoxInt where
  oneWeight  = MkBoxInt 1
  mulWeight  = mulBox
  weightMagnitude (MkBoxInt w) = integerToNat (abs w)
  isOrderedGroupWeight = True

public export
MultisetAlgebra BoxInt BoxInt where
  scaleM = mulBox
  dotM   = mulBox

||| Balanced ternary polarity multiplicity (`[] = [+1, -1]`, `PosBit + NegBit = ZeroBit`),
||| ordered `NegBit < ZeroBit < PosBit` to match signed `BoxInt` channel splitting.
public export
data SignedBit : Type where
  ZeroBit : SignedBit
  PosBit  : SignedBit
  NegBit  : SignedBit

public export
signedBitRank : SignedBit -> Nat
signedBitRank NegBit  = 0
signedBitRank ZeroBit = 1
signedBitRank PosBit  = 2

public export
Eq SignedBit where
  (==) = eqBy signedBitRank

public export
Ord SignedBit where
  compare = compareBy signedBitRank

public export
Show SignedBit where
  show ZeroBit = "[0]"
  show PosBit  = "[+1]"
  show NegBit  = "[-1]"

public export
ZeroGroup SignedBit where
  zeroWeight = ZeroBit
  isZero ZeroBit = True
  isZero _       = False
  addWeight ZeroBit b       = b
  addWeight a       ZeroBit = a
  addWeight PosBit  NegBit  = ZeroBit
  addWeight NegBit  PosBit  = ZeroBit
  addWeight PosBit  PosBit  = PosBit
  addWeight NegBit  NegBit  = NegBit
  negWeight ZeroBit = ZeroBit
  negWeight PosBit  = NegBit
  negWeight NegBit  = PosBit
  hadamardWeight ZeroBit _       = ZeroBit
  hadamardWeight _       ZeroBit = ZeroBit
  hadamardWeight PosBit  x       = x
  hadamardWeight x       PosBit  = x
  hadamardWeight NegBit  NegBit  = PosBit

public export
MultisetWeight SignedBit where
  oneWeight = PosBit
  mulWeight = hadamardWeight

public export
MultisetAlgebra SignedBit SignedBit where
  scaleM = hadamardWeight
  dotM   = hadamardWeight

||| Unsigned support / Z_2 parity multiplicity (`OneBit + OneBit = EmptyBit`).
public export
data MultisetBit : Type where
  EmptyBit : MultisetBit
  OneBit   : MultisetBit

public export
multisetBitRank : MultisetBit -> Nat
multisetBitRank EmptyBit = 0
multisetBitRank OneBit   = 1

public export
Eq MultisetBit where
  (==) = eqBy multisetBitRank

public export
Ord MultisetBit where
  compare = compareBy multisetBitRank

public export
Show MultisetBit where
  show EmptyBit = "[0]"
  show OneBit   = "[1]"

public export
ZeroGroup MultisetBit where
  zeroWeight = EmptyBit
  isZero EmptyBit = True
  isZero OneBit   = False
  addWeight EmptyBit b        = b
  addWeight a        EmptyBit = a
  addWeight OneBit   OneBit   = EmptyBit
  negWeight b = b
  hadamardWeight OneBit OneBit = OneBit
  hadamardWeight _      _      = EmptyBit

public export
MultisetWeight MultisetBit where
  oneWeight = OneBit
  mulWeight = hadamardWeight

public export
MultisetAlgebra MultisetBit MultisetBit where
  scaleM = hadamardWeight
  dotM   = hadamardWeight

public export
zeroM : ZeroGroup a => a
zeroM = zeroWeight

public export
addM : ZeroGroup a => a -> a -> a
addM = addWeight

public export
negM : ZeroGroup a => a -> a
negM = negWeight

public export
subM : ZeroGroup a => a -> a -> a
subM x y = addWeight x (negWeight y)

public export
infixl 7 <.>

||| Inner / Dot product: `<.>`.
public export
(<.>) : MultisetAlgebra c a => a -> a -> c
(<.>) = dotM

public export
infixl 8 .*.

||| Pointwise Hadamard product (`.*.`) over any `ZeroGroup` (scalars, nested `Box`, and `RecBox`).
public export
(.*.) : ZeroGroup a => a -> a -> a
(.*.) = hadamardWeight

public export
infixl 7 ><

||| Polymorphic outer product (`><`) via parent-child `Box` nesting (`Box c a -> Box v b -> Box (Box v b) a`)
||| and Kuratowski pairing (`RecBox c`).
public export
interface MultisetOuter a b out | a, b where
  (><) : a -> b -> out


public export
isEvenNat : Nat -> Bool
isEvenNat Z         = True
isEvenNat (S Z)     = False
isEvenNat (S (S k)) = isEvenNat k


||| Division by `2` via structural recursion.
public export
half : Nat -> Nat
half Z         = Z
half (S Z)     = Z
half (S (S k)) = S (half k)

||| Total O(log n) repeated-squaring power over an associative binary operation with identity `one`.
public export
powWith : (one : a) -> (mul : a -> a -> a) -> a -> Nat -> a
powWith one _   _ Z       = one
powWith one mul x n@(S k) = go k x n
  where
    go : Nat -> a -> Nat -> a
    go _        _    Z     = one
    go _        base (S Z) = base
    go Z        base _     = base
    go (S fuel) base expN  =
      let sqB  = mul base base
          rest = go fuel sqB (half expN)
      in if isEvenNat expN then rest else mul base rest

||| Total tail-recursive `n`-fold state iteration without intermediate closures.
public export
iterateN : Nat -> (a -> a) -> a -> a
iterateN Z     _    x = x
iterateN (S k) step x = iterateN k step (step x)

||| Total O(log n) repeated-squaring power in any `Monoid`.
public export
powMonoid : Monoid a => Nat -> a -> a
powMonoid n x = powWith neutral (<+>) x n


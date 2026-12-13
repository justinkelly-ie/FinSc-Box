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

-----------------------------------------------------------------------
-- 3. CONSTRUCTIVE SIGNED INTEGER COORDINATE (`SignedCoord`)
-----------------------------------------------------------------------

||| Canonical inductive signed integer coordinate with unique zero (`ZeroZ`).
||| Supports total constructive `Ord`, `MonoidCoord`, and `GroupCoord`.
public export
data SignedCoord : Type where
  ZeroZ : SignedCoord
  PosZ  : Nat -> SignedCoord
  NegZ  : Nat -> SignedCoord

public export
Eq SignedCoord where
  ZeroZ  == ZeroZ  = True
  PosZ a == PosZ b = a == b
  NegZ a == NegZ b = a == b
  _      == _      = False

public export
Ord SignedCoord where
  compare ZeroZ    ZeroZ    = EQ
  compare ZeroZ    (PosZ _) = LT
  compare ZeroZ    (NegZ _) = GT
  compare (PosZ _) ZeroZ    = GT
  compare (PosZ a) (PosZ b) = compare a b
  compare (PosZ _) (NegZ _) = GT
  compare (NegZ _) ZeroZ    = LT
  compare (NegZ _) (PosZ _) = LT
  compare (NegZ a) (NegZ b) = compare b a

public export
Show SignedCoord where
  show ZeroZ    = "0"
  show (PosZ k) = "+" ++ show (S k)
  show (NegZ k) = "-" ++ show (S k)

public export
succZ : SignedCoord -> SignedCoord
succZ ZeroZ        = PosZ Z
succZ (PosZ k)     = PosZ (S k)
succZ (NegZ Z)     = ZeroZ
succZ (NegZ (S k)) = NegZ k

public export
predZ : SignedCoord -> SignedCoord
predZ ZeroZ        = NegZ Z
predZ (PosZ Z)     = ZeroZ
predZ (PosZ (S k)) = PosZ k
predZ (NegZ k)     = NegZ (S k)

public export
0 succPredInv : (z : SignedCoord) -> succZ (predZ z) = z
succPredInv ZeroZ        = Refl
succPredInv (PosZ Z)     = Refl
succPredInv (PosZ (S _)) = Refl
succPredInv (NegZ _)     = Refl

public export
0 predSuccInv : (z : SignedCoord) -> predZ (succZ z) = z
predSuccInv ZeroZ        = Refl
predSuccInv (PosZ _)     = Refl
predSuccInv (NegZ Z)     = Refl
predSuccInv (NegZ (S _)) = Refl

||| Compute `(S a) - (S b)` canonically as a `SignedCoord`.
public export
subS : Nat -> Nat -> SignedCoord
subS Z     Z     = ZeroZ
subS (S a) Z     = PosZ a
subS Z     (S b) = NegZ b
subS (S a) (S b) = subS a b

public export
0 subSDiag : (k : Nat) -> subS k k = ZeroZ
subSDiag Z     = Refl
subSDiag (S k) = subSDiag k

public export
0 subSSuccL : (a, b : Nat) -> subS (S a) b = succZ (subS a b)
subSSuccL Z     Z         = Refl
subSSuccL (S _) Z         = Refl
subSSuccL Z     (S Z)     = Refl
subSSuccL Z     (S (S _)) = Refl
subSSuccL (S a) (S b)     = subSSuccL a b

public export
0 subSSuccR : (a, b : Nat) -> subS a (S b) = predZ (subS a b)
subSSuccR Z     Z         = Refl
subSSuccR Z     (S _)     = Refl
subSSuccR (S Z) Z         = Refl
subSSuccR (S (S _)) Z     = Refl
subSSuccR (S a) (S b)     = subSSuccR a b

public export
addSigned : SignedCoord -> SignedCoord -> SignedCoord
addSigned ZeroZ    y        = y
addSigned x        ZeroZ    = x
addSigned (PosZ a) (PosZ b) = PosZ (S (a + b))
addSigned (NegZ a) (NegZ b) = NegZ (S (a + b))
addSigned (PosZ a) (NegZ b) = subS a b
addSigned (NegZ a) (PosZ b) = subS b a

public export
negSigned : SignedCoord -> SignedCoord
negSigned ZeroZ    = ZeroZ
negSigned (PosZ k) = NegZ k
negSigned (NegZ k) = PosZ k

public export
0 negSubS : (a, b : Nat) -> negSigned (subS a b) = subS b a
negSubS Z     Z     = Refl
negSubS (S _) Z     = Refl
negSubS Z     (S _) = Refl
negSubS (S a) (S b) = negSubS a b

public export
0 negSignedInvol : (x : SignedCoord) -> negSigned (negSigned x) = x
negSignedInvol ZeroZ    = Refl
negSignedInvol (PosZ _) = Refl
negSignedInvol (NegZ _) = Refl

public export
0 negSignedDist : (x, y : SignedCoord) -> negSigned (addSigned x y) = addSigned (negSigned x) (negSigned y)
negSignedDist ZeroZ    ZeroZ    = Refl
negSignedDist ZeroZ    (PosZ _) = Refl
negSignedDist ZeroZ    (NegZ _) = Refl
negSignedDist (PosZ _) ZeroZ    = Refl
negSignedDist (NegZ _) ZeroZ    = Refl
negSignedDist (PosZ _) (PosZ _) = Refl
negSignedDist (NegZ _) (NegZ _) = Refl
negSignedDist (PosZ a) (NegZ b) = negSubS a b
negSignedDist (NegZ a) (PosZ b) = negSubS b a

public export
0 addSignedSuccL : (x, y : SignedCoord) -> addSigned (succZ x) y = succZ (addSigned x y)
addSignedSuccL ZeroZ ZeroZ        = Refl
addSignedSuccL ZeroZ (PosZ _)     = Refl
addSignedSuccL ZeroZ (NegZ Z)     = Refl
addSignedSuccL ZeroZ (NegZ (S _)) = Refl
addSignedSuccL (PosZ _) ZeroZ     = Refl
addSignedSuccL (PosZ _) (PosZ _)  = Refl
addSignedSuccL (PosZ a) (NegZ b)  = subSSuccL a b
addSignedSuccL (NegZ Z) ZeroZ     = Refl
addSignedSuccL (NegZ Z) (PosZ Z)  = Refl
addSignedSuccL (NegZ Z) (PosZ (S _)) = Refl
addSignedSuccL (NegZ Z) (NegZ _)  = Refl
addSignedSuccL (NegZ (S _)) ZeroZ = Refl
addSignedSuccL (NegZ (S a)) (PosZ b) =
  rewrite subSSuccR b a in sym (succPredInv (subS b a))
addSignedSuccL (NegZ (S _)) (NegZ _) = Refl

public export
0 assocPos : (k : Nat) -> (y, z : SignedCoord)
        -> addSigned (PosZ k) (addSigned y z) = addSigned (addSigned (PosZ k) y) z
assocPos Z y z =
  rewrite addSignedSuccL ZeroZ (addSigned y z) in
  rewrite addSignedSuccL ZeroZ y in
  rewrite addSignedSuccL y z in Refl
assocPos (S k) y z =
  rewrite addSignedSuccL (PosZ k) (addSigned y z) in
  rewrite addSignedSuccL (PosZ k) y in
  rewrite addSignedSuccL (addSigned (PosZ k) y) z in
  cong succZ (assocPos k y z)

public export
0 addSignedAssoc : (x, y, z : SignedCoord)
              -> addSigned x (addSigned y z) = addSigned (addSigned x y) z
addSignedAssoc ZeroZ    _ _ = Refl
addSignedAssoc (PosZ k) y z = assocPos k y z
addSignedAssoc (NegZ k) y z =
  let h : (negSigned (addSigned (negSigned (NegZ k)) (addSigned (negSigned y) (negSigned z)))
        = negSigned (addSigned (addSigned (negSigned (NegZ k)) (negSigned y)) (negSigned z)))
      h = cong negSigned (assocPos k (negSigned y) (negSigned z))
  in rewrite sym (negSignedInvol (addSigned (NegZ k) (addSigned y z))) in
     rewrite sym (negSignedInvol (addSigned (addSigned (NegZ k) y) z)) in
     rewrite negSignedDist (NegZ k) (addSigned y z) in
     rewrite negSignedDist y z in
     rewrite negSignedDist (addSigned (NegZ k) y) z in
     rewrite negSignedDist (NegZ k) y in h

public export
0 addSignedInvLaw : (x : SignedCoord) -> addSigned x (negSigned x) = ZeroZ
addSignedInvLaw ZeroZ    = Refl
addSignedInvLaw (PosZ k) = subSDiag k
addSignedInvLaw (NegZ k) = subSDiag k

public export
MonoidCoord SignedCoord where
  combine = addSigned
  origin  = ZeroZ
  isOrderPreserving = True

public export
GroupCoord SignedCoord where
  inverse = negSigned

public export
signedToBoxInt : SignedCoord -> BoxInt
signedToBoxInt ZeroZ    = MkBoxInt 0
signedToBoxInt (PosZ k) = MkBoxInt (natToInteger (S k))
signedToBoxInt (NegZ k) = MkBoxInt (negate (natToInteger (S k)))

public export
intToSigned : Integer -> SignedCoord
intToSigned v =
  if v == 0 then ZeroZ
  else if v > 0 then PosZ (integerToNat (v - 1))
  else NegZ (integerToNat ((-v) - 1))

public export
Num SignedCoord where
  (+) = addSigned
  x * y = intToSigned (case signedToBoxInt x * signedToBoxInt y of MkBoxInt v => v)
  fromInteger = intToSigned

public export
Neg SignedCoord where
  negate = negSigned
  (-) a b = addSigned a (negSigned b)

public export
Cast SignedCoord BoxInt where
  cast = signedToBoxInt

public export
Cast BoxInt SignedCoord where
  cast (MkBoxInt v) = intToSigned v

public export
isEvenNat : Nat -> Bool
isEvenNat Z         = True
isEvenNat (S Z)     = False
isEvenNat (S (S k)) = isEvenNat k

public export
isOddSigned : SignedCoord -> Bool
isOddSigned ZeroZ    = False
isOddSigned (PosZ k) = isEvenNat k
isOddSigned (NegZ k) = isEvenNat k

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

-----------------------------------------------------------------------
-- 4. FIXED-DIMENSION SIGNED SPACE (`Space : Nat -> Type`)
-----------------------------------------------------------------------

||| Fixed-dimension coordinate space indexed by dimension `n : Nat`.
public export
data Space : Nat -> Type where
  Nil  : Space Z
  (::) : SignedCoord -> Space n -> Space (S n)

public export
Eq (Space n) where
  []        == []        = True
  (x :: xs) == (y :: ys) = x == y && xs == ys

public export
Ord (Space n) where
  compare []        []        = EQ
  compare (x :: xs) (y :: ys) =
    case compare x y of
      EQ  => compare xs ys
      ord => ord

public export
Show (Space n) where
  show s = "Space(" ++ go s ++ ")"
    where
      go : {0 m : Nat} -> Space m -> String
      go []        = ""
      go (x :: []) = show x
      go (x :: xs) = show x ++ ", " ++ go xs

public export
zeroSpace : (n : Nat) -> Space n
zeroSpace Z     = []
zeroSpace (S k) = ZeroZ :: zeroSpace k

public export
addSpace : Space n -> Space n -> Space n
addSpace []        []        = []
addSpace (x :: xs) (y :: ys) = addSigned x y :: addSpace xs ys

public export
negSpace : Space n -> Space n
negSpace []        = []
negSpace (x :: xs) = negSigned x :: negSpace xs

public export
0 addSpaceAssoc : (a, b, c : Space n) -> addSpace a (addSpace b c) = addSpace (addSpace a b) c
addSpaceAssoc []        []        []        = Refl
addSpaceAssoc (x :: xs) (y :: ys) (z :: zs) =
  rewrite addSignedAssoc x y z in
  rewrite addSpaceAssoc xs ys zs in
  Refl

public export
0 addSpaceInvLaw : {n : Nat} -> (a : Space n) -> addSpace a (negSpace a) = zeroSpace n
addSpaceInvLaw {n = Z}   []        = Refl
addSpaceInvLaw {n = S k} (x :: xs) =
  rewrite addSignedInvLaw x in
  rewrite addSpaceInvLaw xs in
  Refl

public export
implementation {n : Nat} -> MonoidCoord (Space n) where
  combine = addSpace
  origin  = zeroSpace n
  isOrderPreserving = True

public export
implementation {n : Nat} -> GroupCoord (Space n) where
  inverse = negSpace

public export
Semigroup (Space n) where
  (<+>) = addSpace

public export
implementation {n : Nat} -> Monoid (Space n) where
  neutral = zeroSpace n

public export
indexSpace : Fin n -> Space n -> SignedCoord
indexSpace FZ     (x :: _)  = x
indexSpace (FS i) (_ :: xs) = indexSpace i xs

public export
replaceSpace : Fin n -> SignedCoord -> Space n -> Space n
replaceSpace FZ     v (_ :: xs) = v :: xs
replaceSpace (FS i) v (x :: xs) = x :: replaceSpace i v xs

public export
unitSpace : {n : Nat} -> Fin n -> Space n
unitSpace {n = S k} FZ     = PosZ Z :: zeroSpace k
unitSpace {n = S k} (FS i) = ZeroZ  :: unitSpace i

public export
tabulateSpace : {n : Nat} -> (Fin n -> SignedCoord) -> Space n
tabulateSpace {n = Z}   _ = []
tabulateSpace {n = S k} f = f FZ :: tabulateSpace (f . FS)

public export
foldSpaceWithFin : {n : Nat} -> (Fin n -> SignedCoord -> a -> a) -> a -> Space n -> a
foldSpaceWithFin {n = Z}   _ acc []        = acc
foldSpaceWithFin {n = S k} f acc (x :: xs) =
  foldSpaceWithFin (\i => f (FS i)) (f FZ x acc) xs

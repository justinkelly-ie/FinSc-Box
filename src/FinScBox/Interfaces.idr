module FinScBox.Interfaces

import public Data.Fin
import public Data.Linear
import Data.Nat
import FinScBox.BoxInt

%default total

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

public export
MonoidCoord Nat where
  combine = (+)
  origin  = 0
  isOrderPreserving = True

public export
MonoidCoord () where
  combine _ _ = ()
  origin = ()
  isOrderPreserving = True

public export
GroupCoord () where
  inverse _ = ()

public export
MonoidCoord a => MonoidCoord b => MonoidCoord (a, b) where
  combine (x1, y1) (x2, y2) = (combine x1 x2, combine y1 y2)
  origin = (origin, origin)
  isOrderPreserving = isOrderPreserving {k = a} && isOrderPreserving {k = b}

public export
GroupCoord a => GroupCoord b => GroupCoord (a, b) where
  inverse (x, y) = (inverse x, inverse y)

-----------------------------------------------------------------------
-- 2. MULTIPLICITY WEIGHTS & CORE MULTISET ALGEBRA OPERATORS
-----------------------------------------------------------------------

||| Core multiplicity weight ring interface shared by nested `Box` and `RecBox c`,
||| separating additive zero-group cancellation (`ZeroGroup`), scalar multiplication
||| (`MultisetWeight`), and recursive linear payloads (`MultisetLinear`).
public export
interface Ord v => ZeroGroup v where
  zeroWeight     : v
  isZero         : v -> Bool
  addWeight      : v -> v -> v
  negWeight      : v -> v
  hadamardWeight : v -> v -> v

public export
subWeight : ZeroGroup v => v -> v -> v
subWeight x y = addWeight x (negWeight y)

||| Linear scalar action and inner pairing over any
||| `ZeroGroup` payload `v` (scalars directly, or arbitrarily nested `Box v k`).
public export
interface (ZeroGroup v, ZeroGroup c) => MultisetLinear c v | v where
  isUnitScalar   : c -> Bool
  scaleWeight    : c -> v -> v
  dotWeight      : v -> v -> c

||| Scalar multiplicity ring (`BoxInt`, `SignedBit`, `MultisetBit`) supporting
||| unit creation, scalar multiplication, magnitude bounds, and ordered groups.
public export
interface (ZeroGroup c, MultisetLinear c c) => MultisetWeight c where
  oneWeight  : c
  mulWeight  : c -> c -> c
  weightMagnitude : c -> Nat
  weightMagnitude w = if isZero w then 0 else 1
  isOrderedGroupWeight : Bool
  isOrderedGroupWeight = False

public export
ZeroGroup BoxInt where
  zeroWeight     = MkBoxInt 0
  isZero         = boxIsZero
  addWeight      = (+)
  negWeight      = negBox
  hadamardWeight = mulBox

public export
MultisetLinear BoxInt BoxInt where
  isUnitScalar   = (== MkBoxInt 1)
  scaleWeight    = mulBox
  dotWeight      = mulBox

public export
MultisetWeight BoxInt where
  oneWeight  = MkBoxInt 1
  mulWeight  = mulBox
  weightMagnitude (MkBoxInt w) = integerToNat (abs w)
  isOrderedGroupWeight = True

||| Defines how a multiplicity `c` peels off one positive (`Left`)
||| or negative (`Right`) quantum at a time.
public export
interface MultisetWeight c => QuantumCarrier c where
  peelQuantum : c -> Maybe (Either c c)

public export
QuantumCarrier BoxInt where
  peelQuantum (MkBoxInt w) =
    if w > 0 then Just (Left (MkBoxInt (w - 1)))
    else if w < 0 then Just (Right (MkBoxInt (w + 1)))
    else Nothing

||| Balanced ternary polarity multiplicity (`[] = [+1, -1]`, `PosBit + NegBit = ZeroBit`),
||| ordered `NegBit < ZeroBit < PosBit` to match signed `BoxInt` channel splitting.
public export
data SignedBit : Type where
  ZeroBit : SignedBit
  PosBit  : SignedBit
  NegBit  : SignedBit

public export
Eq SignedBit where
  ZeroBit == ZeroBit = True
  PosBit  == PosBit  = True
  NegBit  == NegBit  = True
  _       == _       = False

public export
Ord SignedBit where
  compare NegBit  NegBit  = EQ
  compare NegBit  _       = LT
  compare _       NegBit  = GT
  compare ZeroBit ZeroBit = EQ
  compare ZeroBit PosBit  = LT
  compare PosBit  ZeroBit = GT
  compare PosBit  PosBit  = EQ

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
MultisetLinear SignedBit SignedBit where
  isUnitScalar = (== PosBit)
  scaleWeight  = hadamardWeight
  dotWeight    = hadamardWeight

public export
MultisetWeight SignedBit where
  oneWeight = PosBit
  mulWeight = hadamardWeight

public export
QuantumCarrier SignedBit where
  peelQuantum ZeroBit = Nothing
  peelQuantum PosBit  = Just (Left ZeroBit)
  peelQuantum NegBit  = Just (Right ZeroBit)

||| Unsigned support / Z_2 parity multiplicity (`OneBit + OneBit = EmptyBit`).
public export
data MultisetBit : Type where
  EmptyBit : MultisetBit
  OneBit   : MultisetBit

public export
Eq MultisetBit where
  EmptyBit == EmptyBit = True
  OneBit   == OneBit   = True
  _        == _        = False

public export
Ord MultisetBit where
  compare EmptyBit EmptyBit = EQ
  compare EmptyBit OneBit   = LT
  compare OneBit   EmptyBit = GT
  compare OneBit   OneBit   = EQ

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
MultisetLinear MultisetBit MultisetBit where
  isUnitScalar = (== OneBit)
  scaleWeight  = hadamardWeight
  dotWeight    = hadamardWeight

public export
MultisetWeight MultisetBit where
  oneWeight = OneBit
  mulWeight = hadamardWeight

public export
QuantumCarrier MultisetBit where
  peelQuantum EmptyBit = Nothing
  peelQuantum OneBit   = Just (Left EmptyBit)

||| Unified core multiset algebra shared by `Box v k` (at any nesting depth)
||| and `RecBox c`: scalar scaling (`scaleM`) and inner pairing (`<.>`)
||| extending the additive zero-pruning group (`zeroM`, `addM`, `negM`, `subM`).
public export
interface (ZeroGroup a, MultisetWeight c) => MultisetAlgebra c a | a where
  scaleM : c -> a -> a
  dotM   : a -> a -> c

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
subM = subWeight

public export
infixl 7 <.>

||| Inner / Dot product: `<.>`.
public export
(<.>) : MultisetAlgebra c a => a -> a -> c
(<.>) = dotM

public export
infixl 8 .*.

||| Pointwise Hadamard product (`.*.`) across arbitrary nested `Box`es and `RecBox c`.
public export
interface MultisetHadamard a b out | a, b where
  (.*.) : a -> b -> out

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
0 addSignedPredL : (x, y : SignedCoord) -> addSigned (predZ x) y = predZ (addSigned x y)
addSignedPredL x y =
  let h : (addSigned (succZ (predZ x)) y = succZ (addSigned (predZ x) y))
      h = addSignedSuccL (predZ x) y
      h' : (addSigned x y = succZ (addSigned (predZ x) y))
      h' = replace {p = \t => addSigned t y = succZ (addSigned (predZ x) y)} (succPredInv x) h
  in sym (trans (cong predZ h') (predSuccInv (addSigned (predZ x) y)))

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
0 assocNeg : (k : Nat) -> (y, z : SignedCoord)
        -> addSigned (NegZ k) (addSigned y z) = addSigned (addSigned (NegZ k) y) z
assocNeg Z y z =
  rewrite addSignedPredL ZeroZ (addSigned y z) in
  rewrite addSignedPredL ZeroZ y in
  rewrite addSignedPredL y z in Refl
assocNeg (S k) y z =
  rewrite addSignedPredL (NegZ k) (addSigned y z) in
  rewrite addSignedPredL (NegZ k) y in
  rewrite addSignedPredL (addSigned (NegZ k) y) z in
  cong predZ (assocNeg k y z)

public export
0 addSignedAssoc : (x, y, z : SignedCoord)
              -> addSigned x (addSigned y z) = addSigned (addSigned x y) z
addSignedAssoc ZeroZ    _ _ = Refl
addSignedAssoc (PosZ k) y z = assocPos k y z
addSignedAssoc (NegZ k) y z = assocNeg k y z

public export
0 addSignedInvLaw : (x : SignedCoord) -> addSigned x (negSigned x) = ZeroZ
addSignedInvLaw ZeroZ    = Refl
addSignedInvLaw (PosZ k) = subSDiag k
addSignedInvLaw (NegZ k) = subSDiag k

public export
mulSigned : SignedCoord -> SignedCoord -> SignedCoord
mulSigned ZeroZ    _        = ZeroZ
mulSigned _        ZeroZ    = ZeroZ
mulSigned (PosZ a) (PosZ b) = PosZ (a * S b + b)
mulSigned (NegZ a) (NegZ b) = PosZ (a * S b + b)
mulSigned (PosZ a) (NegZ b) = NegZ (a * S b + b)
mulSigned (NegZ a) (PosZ b) = NegZ (a * S b + b)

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
  (*) = mulSigned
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

-----------------------------------------------------------------------
-- 5. LINEAR READ-ONLY WITNESS (`PureObservation`)
-----------------------------------------------------------------------

||| Compile-time non-interference witness for read-only inspection of a linear state `1 uIn`:
||| returns `1 uOut`, unrestricted projection `val : out`, and erased `0 same : uOut = uIn`.
public export
data PureObservation : {0 a : Type} -> (0 uIn : a) -> (out : Type) -> Type where
  MkPureObs : (1 uOut : a) -> (val : out) -> (0 same : uOut = uIn) -> PureObservation uIn out

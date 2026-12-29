module FinScBox.RecBox

import Data.Nat
import public Decidable.Equality
import public FinScBox.Box

%default total

------------------------------------------------------------------------
-- 1. RECURSIVE HEREDITARY MULTISET (`RecBox c` & `(RecBox BoxInt)`)
------------------------------------------------------------------------

||| Unified recursive multiset container where every node is a height-cached AVL
||| `Box c (RecBox c)` of sub-multisets weighted by carrier `c`
||| (`BoxInt`, `SignedBit`, or `MultisetBit`), enforcing canonical zero-pruning (`[M, M^a] = []`).
public export
data RecBox : (c : Type) -> Type where
  MkRecBox : Box c (RecBox c) -> RecBox c

public export
emptyRecBox : RecBox c
emptyRecBox = MkRecBox BoxLeaf

public export
isEmptyRecBox : RecBox c -> Bool
isEmptyRecBox (MkRecBox BoxLeaf) = True
isEmptyRecBox _                 = False

||| O(1) extractor for a single-entry canonical `RecBox c`.
public export
extractRecBoxSingleton : RecBox c -> Maybe (RecBox c, c)
extractRecBoxSingleton (MkRecBox b) = extractBoxSingleton b

||| O(1) extractor for scalar keys `{ [] : w }`, returning `Just w` or `Nothing`.
public export
extractScalarKeyRecBox : RecBox c -> Maybe c
extractScalarKeyRecBox m =
  case extractRecBoxSingleton m of
    Just (MkRecBox BoxLeaf, w) => Just w
    _                         => Nothing

||| Constructs a zero-pruned singleton `RecBox c` (`{ k : w }`, or `[]` when `isZero w`).
public export
singletonRecBox : MultisetWeight c => RecBox c -> c -> RecBox c
singletonRecBox k w = MkRecBox (singletonBox k w)

||| Canonical signed scalar Laurent key `alpha^k` inside `(RecBox BoxInt)`:
||| - `0` -> `emptyRecBox` (`[]`)
||| - `k` -> `{ [] -> k }` (`singletonRecBox emptyRecBox k`)
public export
scalarKeyRecBox : BoxInt -> RecBox BoxInt
scalarKeyRecBox k = singletonRecBox emptyRecBox k

------------------------------------------------------------------------
-- 2. TOTAL STRUCTURAL EQUALITY, BOUNDED-ZIPPER ORDERING & SHOW
------------------------------------------------------------------------

public export
recBoxTreeHeight : RecBox c -> Nat
recBoxTreeHeight (MkRecBox b) = boxHeight b

-- Structural nesting-depth counter providing an exact upper bound for `Ord` and `Show` totality.
mutual
  public export
  recBoxDepth : RecBox c -> Nat
  recBoxDepth (MkRecBox b) = S (boxNestedDepth b)

  public export
  boxNestedDepth : Box c (RecBox c) -> Nat
  boxNestedDepth BoxLeaf             = 0
  boxNestedDepth (BoxNode _ l k _ r) =
    max (max (boxNestedDepth l) (boxNestedDepth r)) (recBoxDepth k)

||| Single-pass support invariants keyed over `Fin 3` (`0 = nnz`, `1 = mass`, `2 = maxDeg`).
public export
SupportStats : Type
SupportStats = Box BoxInt (Fin 3)

public export
suppNnz, suppMass, suppMaxDeg : SupportStats -> Nat
suppNnz    = boxToNat . lookupBox FZ
suppMass   = boxToNat . lookupBox (FS FZ)
suppMaxDeg = boxToNat . lookupBox (FS (FS FZ))

public export
mkSupportStats : (nnz, mass, maxDeg : Nat) -> SupportStats
mkSupportStats n m d = fromSeqBox {n = 3} [cast n, cast m, cast d]

mutual
  public export
  recBoxMaxWeight : MultisetWeight c => RecBox c -> Nat
  recBoxMaxWeight (MkRecBox b) = boxMaxWeight b

  public export
  boxMaxWeight : MultisetWeight c => Box c (RecBox c) -> Nat
  boxMaxWeight BoxLeaf             = 0
  boxMaxWeight (BoxNode _ l k w r) =
    max (weightMagnitude w) (max (recBoxMaxWeight k) (max (boxMaxWeight l) (boxMaxWeight r)))

||| Polymorphic single-pass `O(N)` AVL fold computing `nnz`, `mass`, and `maxDeg` across
||| any `MultisetWeight c` carrier (`BoxInt`, `SignedBit`, or `MultisetBit`) without rescanning subtrees.
public export
collectSupportStats : MultisetWeight c => RecBox c -> SupportStats
collectSupportStats (MkRecBox rootB) =
  let (nnz, mass, deg) = collectBox rootB
  in mkSupportStats nnz mass deg
  where
    collectBox : Box c (RecBox c) -> (Nat, Nat, Nat)
    collectBox BoxLeaf = (0, 0, 0)
    collectBox (BoxNode _ left (MkRecBox innerBox) w right) =
      let (lNnz, lMass, lDeg) = collectBox left
          (rNnz, rMass, rDeg) = collectBox right
          absW     = weightMagnitude w
          childDeg = case extractScalarKeyRecBox (MkRecBox innerBox) of
                       Just expW => weightMagnitude expW
                       Nothing   => case innerBox of
                                      BoxLeaf => 0
                                      _       => max (boxHeight innerBox) (boxMaxWeight innerBox)
          selfNnz  = the Nat (if isZero w then 0 else 1)
      in ( lNnz + selfNnz + rNnz
         , lMass + absW + rMass
         , max lDeg (max childDeg rDeg) )

mutual
  ||| Zero-allocation structural fast path when two `RecBox c` trees share identical AVL shape.
  public export
  sameShapeRecBoxEqual : MultisetWeight c => RecBox c -> RecBox c -> Bool
  sameShapeRecBoxEqual (MkRecBox b1) (MkRecBox b2) = sameShapeRecBoxTreeEqual b1 b2

  public export
  sameShapeRecBoxTreeEqual : MultisetWeight c => Box c (RecBox c) -> Box c (RecBox c) -> Bool
  sameShapeRecBoxTreeEqual BoxLeaf BoxLeaf = True
  sameShapeRecBoxTreeEqual (BoxNode h1 l1 k1 w1 r1) (BoxNode h2 l2 k2 w2 r2) =
    h1 == h2 && w1 == w2 &&
    sameShapeRecBoxEqual k1 k2 &&
    sameShapeRecBoxTreeEqual l1 l2 &&
    sameShapeRecBoxTreeEqual r1 r2
  sameShapeRecBoxTreeEqual _ _ = False

||| Outer AVL skeleton equality via cached heights only (keys and weights are not inspected).
public export
sameOuterShapeBox : Box v k -> Box v k -> Bool
sameOuterShapeBox BoxLeaf BoxLeaf = True
sameOuterShapeBox (BoxNode h1 l1 _ _ r1) (BoxNode h2 l2 _ _ r2) =
  h1 == h2 && sameOuterShapeBox l1 l2 && sameOuterShapeBox r1 r2
sameOuterShapeBox _ _ = False

-- Incremental left-spine comparison avoiding per-comparison `List` flattening.
-- Uses lexicographic function order defaulting missing keys to `zeroWeight`,
-- ensuring signed total order across Laurent keys (`... < -2 < -1 < 0 < +1 < +2 < ...`).
-- Same-skeleton operands are compared by one aligned in-order walk (no zipper, no restart).
mutual
  public export
  compareRecBoxGo : MultisetWeight c => Maybe Nat -> Nat -> RecBox c -> RecBox c -> Maybe Ordering
  compareRecBoxGo _ _ (MkRecBox BoxLeaf) (MkRecBox BoxLeaf) = Just EQ
  compareRecBoxGo probeCap depthFuel m1@(MkRecBox b1) m2@(MkRecBox b2) =
    case (extractScalarKeyRecBox m1, extractScalarKeyRecBox m2) of
      (Just w1, Just w2) => Just (compare w1 w2)
      _ =>
        case (if sameOuterShapeBox b1 b2 then compareSameShapeTree probeCap depthFuel b1 b2 else Nothing) of
          Just ord => Just ord
          Nothing  =>
            let stepFuel = case probeCap of
                             Just cap => cap
                             Nothing  => S (boxNodeCount b1 + boxNodeCount b2)
            in compareZipperRecBoxGo probeCap depthFuel stepFuel (pushLeftBox b1 BZNil) (pushLeftBox b2 BZNil)

  public export
  compareSameShapeTree : MultisetWeight c =>
                         Maybe Nat ->
                         Nat ->
                         Box c (RecBox c) ->
                         Box c (RecBox c) ->
                         Maybe Ordering
  compareSameShapeTree _ _ BoxLeaf BoxLeaf = Just EQ
  compareSameShapeTree probeCap (S rem) (BoxNode _ l1 k1 w1 r1) (BoxNode _ l2 k2 w2 r2) =
    case compareSameShapeTree probeCap (S rem) l1 l2 of
      Just EQ  =>
        case compareRecBoxGo probeCap rem k1 k2 of
          Just EQ  =>
            case compare w1 w2 of
              EQ  => compareSameShapeTree probeCap (S rem) r1 r2
              ord => Just ord
          Just LT  =>
            case compare w1 zeroWeight of
              EQ  => Nothing
              ord => Just ord
          Just GT  =>
            case compare zeroWeight w2 of
              EQ  => Nothing
              ord => Just ord
          Nothing  => Nothing
      other => other
  compareSameShapeTree _ _ _ _ = Nothing

  public export
  compareZipperRecBoxGo : MultisetWeight c =>
                      Maybe Nat ->
                      Nat ->
                      Nat ->
                      BoxZipper c (RecBox c) ->
                      BoxZipper c (RecBox c) ->
                      Maybe Ordering
  compareZipperRecBoxGo _ _ _ BZNil BZNil = Just EQ
  compareZipperRecBoxGo probeCap _ Z _ _ =
    case probeCap of
      Just _  => Nothing
      Nothing => Just EQ
  compareZipperRecBoxGo probeCap depthFuel (S stepRem) BZNil (BZCons _ w2 r2 ys) =
    case compare zeroWeight w2 of
      EQ  => compareZipperRecBoxGo probeCap depthFuel stepRem BZNil (pushLeftBox r2 ys)
      ord => Just ord
  compareZipperRecBoxGo probeCap depthFuel (S stepRem) (BZCons _ w1 r1 xs) BZNil =
    case compare w1 zeroWeight of
      EQ  => compareZipperRecBoxGo probeCap depthFuel stepRem (pushLeftBox r1 xs) BZNil
      ord => Just ord
  compareZipperRecBoxGo probeCap Z (S stepRem) (BZCons _ w1 r1 xs) (BZCons _ w2 r2 ys) =
    case probeCap of
      Just _  => Nothing
      Nothing =>
        case compare w1 w2 of
          EQ  => compareZipperRecBoxGo Nothing Z stepRem (pushLeftBox r1 xs) (pushLeftBox r2 ys)
          ord => Just ord
  compareZipperRecBoxGo probeCap (S rem) (S stepRem) (BZCons k1 w1 r1 xs) (BZCons k2 w2 r2 ys) =
    case compareRecBoxGo probeCap rem k1 k2 of
      Nothing => Nothing
      Just LT =>
        case compare w1 zeroWeight of
          EQ  => compareZipperRecBoxGo probeCap (S rem) stepRem (pushLeftBox r1 xs) (BZCons k2 w2 r2 ys)
          ord => Just ord
      Just GT =>
        case compare zeroWeight w2 of
          EQ  => compareZipperRecBoxGo probeCap (S rem) stepRem (BZCons k1 w1 r1 xs) (pushLeftBox r2 ys)
          ord => Just ord
      Just EQ =>
        case compare w1 w2 of
          EQ  => compareZipperRecBoxGo probeCap (S rem) stepRem (pushLeftBox r1 xs) (pushLeftBox r2 ys)
          ord => Just ord

public export
compareRecBox : MultisetWeight c => RecBox c -> RecBox c -> Ordering
compareRecBox m1 m2 =
  case compareRecBoxGo (Just 64) 32 m1 m2 of
    Just ord => ord
    Nothing  => fromMaybe EQ (compareRecBoxGo Nothing (max (recBoxDepth m1) (recBoxDepth m2)) m1 m2)

public export
MultisetWeight c => Eq (RecBox c) where
  a == b = sameShapeRecBoxEqual a b || compareRecBox a b == EQ

public export
MultisetWeight c => Ord (RecBox c) where
  compare = compareRecBox

||| Looks up the multiplicity of key `k` in an arbitrary `RecBox c`.
public export
lookupRecBox : MultisetWeight c => RecBox c -> RecBox c -> c
lookupRecBox k (MkRecBox b) = lookupBox k b

public export
foldRecBox : (RecBox c -> c -> acc -> acc) -> acc -> RecBox c -> acc
foldRecBox f acc (MkRecBox b) = foldBox f acc b

public export
showRecBoxFuel : Show c => Nat -> RecBox c -> String
showRecBoxFuel _ (MkRecBox BoxLeaf) = "[]"
showRecBoxFuel Z _                  = "[...]"
showRecBoxFuel (S rem) (MkRecBox b) = "{" ++ showBoxInOrder b ++ "}"
  where
    showBoxInOrder : Box c (RecBox c) -> String
    showBoxInOrder BoxLeaf             = ""
    showBoxInOrder (BoxNode _ l k w r) =
      let mid   = showRecBoxFuel rem k ++ ":" ++ show w
          withL = case l of BoxLeaf => mid; _ => showBoxInOrder l ++ ", " ++ mid
      in case r of BoxLeaf => withL; _ => withL ++ ", " ++ showBoxInOrder r

public export
Show c => Show (RecBox c) where
  show m = showRecBoxFuel (recBoxDepth m) m

------------------------------------------------------------------------
-- 3. CORE CALCULUS OPERATORS ON `RecBox c`
------------------------------------------------------------------------

||| Superposition (`+` / `<+>`): merges two `RecBox c` structures with automatic annihilation.
public export
unionRecBox : MultisetWeight c => RecBox c -> RecBox c -> RecBox c
unionRecBox (MkRecBox b1) (MkRecBox b2) = MkRecBox (unionBox b1 b2)

||| Reflection / Anti-Multiset (`-x`): negates every top-level weight quantum (`M^a`).
public export
negateRecBox : MultisetWeight c => RecBox c -> RecBox c
negateRecBox (MkRecBox b) = MkRecBox (negateBox b)

||| Difference / Interference (`subM` / `-`): `a + (-b)` with exact zero pruning.
public export
subRecBox : MultisetWeight c => RecBox c -> RecBox c -> RecBox c
subRecBox (MkRecBox b1) (MkRecBox b2) = MkRecBox (subBox b1 b2)

||| Filters top-level elements of a `RecBox c` by key predicate.
public export
filterRecBox : (RecBox c -> Bool) -> RecBox c -> RecBox c
filterRecBox p (MkRecBox b) = MkRecBox (filterBox p b)

||| Single-pass O(N) partition of `RecBox c` into `(matching, nonMatching)`.
public export
partitionRecBox : (RecBox c -> Bool) -> RecBox c -> (RecBox c, RecBox c)
partitionRecBox p (MkRecBox b) =
  let (yesB, noB) = partitionBox p b
  in (MkRecBox yesB, MkRecBox noB)

||| Zero-pruning overwrite updating `m[k] := w` inside `RecBox c`.
public export
setRecBox : MultisetWeight c => RecBox c -> c -> RecBox c -> RecBox c
setRecBox k w (MkRecBox b) = MkRecBox (setBox k w b)

||| O(log N) additive insertion accumulating `m[k] += w` with zero pruning.
public export
addAtKeyRecBox : MultisetWeight c => RecBox c -> c -> RecBox c -> RecBox c
addAtKeyRecBox k w (MkRecBox b) = MkRecBox (addAtKeyBox k w b)

public export
foldMapRecBox : Monoid m => (RecBox c -> c -> m) -> RecBox c -> m
foldMapRecBox f (MkRecBox b) = foldMapBox f b

public export
allRecBox : (RecBox c -> c -> Bool) -> RecBox c -> Bool
allRecBox p (MkRecBox b) = allBox p b

||| Total L1 magnitude sum (`sum |w|`) across top-level entries of `RecBox c`.
public export
totalL1RecBox : MultisetWeight c => RecBox c -> Nat
totalL1RecBox (MkRecBox b) = totalL1Box b

||| Top-level AVL node count of `RecBox c`.
public export
recBoxNodeCount : RecBox c -> Nat
recBoxNodeCount (MkRecBox b) = boxNodeCount b

||| Top-level non-zero entry count of `RecBox c`.
public export
recBoxNonZeroCount : ZeroGroup c => RecBox c -> Nat
recBoxNonZeroCount (MkRecBox b) = boxNonZeroCount b

||| Scalar scaling (`scaleM`): scales all top-level multiplicities by `s : c`.
public export
scaleRecBox : MultisetWeight c => c -> RecBox c -> RecBox c
scaleRecBox _ (MkRecBox BoxLeaf) = emptyRecBox
scaleRecBox s m@(MkRecBox b) =
  if isZero s then emptyRecBox
  else if s == oneWeight then m
  else MkRecBox (mapPruneBox (mulWeight s) b)

||| Total Weight / Cardinality (`totalMassRecBox`): sums all active weights in `c`.
public export
totalMassRecBox : MultisetWeight c => RecBox c -> c
totalMassRecBox (MkRecBox b) = totalMassBox b

||| Multiset linear combination (`flattenRecBoxWith`): sums `scaleRecBox w (proj k)` over all `(k, w)` in `b`.
public export
flattenRecBoxWith : MultisetWeight c => (k -> RecBox c) -> Box c k -> RecBox c
flattenRecBoxWith proj =
  foldBox (\k, w, acc => unionRecBox acc (scaleRecBox w (proj k))) emptyRecBox

||| Multiset linear combination (`flattenRecBox`): sums `scaleRecBox w k` over all `(k, w)` in `b`.
public export
flattenRecBox : MultisetWeight c => Box c (RecBox c) -> RecBox c
flattenRecBox = flattenRecBoxWith id

||| Wraps a `RecBox c` one hereditary bracket deeper: `M -> { M : oneWeight }`.
public export
wrapRecBox : MultisetWeight c => RecBox c -> RecBox c
wrapRecBox m = singletonRecBox m oneWeight

||| Constructs the balanced zero-sum dipole `wrapRecBox a - wrapRecBox b` (`[]` when `a == b`).
public export
balancedDipoleRecBox : MultisetWeight c => RecBox c -> RecBox c -> RecBox c
balancedDipoleRecBox a b = subRecBox (wrapRecBox a) (wrapRecBox b)

||| Contracts one hereditary bracket level: `{ k_i : w_i } -> \sum w_i * k_i`.
||| Exact left-inverse of `wrapRecBox`: `unwrapRecBox (wrapRecBox m) == m` for all `m`.
public export
unwrapRecBox : MultisetWeight c => RecBox c -> RecBox c
unwrapRecBox (MkRecBox b) = flattenRecBox b

||| Extracts the sole key of a singleton `RecBox c` iff its multiplicity equals `expectedW`.
public export
extractSignedWrap : MultisetWeight c => c -> RecBox c -> Maybe (RecBox c)
extractSignedWrap expectedW m =
  case extractRecBoxSingleton m of
    Just (inner, w) => if w == expectedW then Just inner else Nothing
    Nothing         => Nothing

||| Exact partial left-inverse of `wrapRecBox`: extracts `inner` from `wrapRecBox inner`.
public export
extractWrapRecBox : MultisetWeight c => RecBox c -> Maybe (RecBox c)
extractWrapRecBox = extractSignedWrap oneWeight

||| Exact partial left-inverse of `balancedDipoleRecBox`: extracts `(a, b)` from `{ a : +1, b : -1 }`.
public export
extractBalancedDipoleRecBox : MultisetWeight c => RecBox c -> Maybe (RecBox c, RecBox c)
extractBalancedDipoleRecBox (MkRecBox b) = do
  ((k1, c1), (k2, c2)) <- extractBoxPair b
  if c1 == oneWeight && c2 == negWeight oneWeight
    then Just (k1, k2)
    else if c2 == oneWeight && c1 == negWeight oneWeight
      then Just (k2, k1)
      else Nothing

||| Extracts a 2-entry `RecBox c` with outer weights `(outer1, outer2)` (in either key order)
||| whose inner entries are signed wraps with weights `(inner1, inner2)`.
public export
extractSignedPair : MultisetWeight c =>
                    (outer1, outer2, inner1, inner2 : c) ->
                    RecBox c ->
                    Maybe (RecBox c, RecBox c)
extractSignedPair outer1 outer2 inner1 inner2 (MkRecBox b) = do
  ((k1, c1), (k2, c2)) <- extractBoxPair b
  (leftK, rightK) <- if c1 == outer1 && c2 == outer2 then Just (k1, k2)
                     else if c1 == outer2 && c2 == outer1 then Just (k2, k1)
                     else Nothing
  a <- extractSignedWrap inner1 leftK
  b <- extractSignedWrap inner2 rightK
  Just (a, b)

||| Level-indexed hyper-operation tower (`0 = +`, `1 = *`, `2 = ^`, ...):
||| preserves vertical nesting depth while combining sub-multiset keys at `level`.
public export
hyperOp : MultisetWeight c =>
          (level : Nat) ->
          RecBox c ->
          RecBox c ->
          RecBox c
hyperOp Z         = unionRecBox
hyperOp (S level) = \(MkRecBox b1), (MkRecBox b2) => MkRecBox (pairBoxWith (hyperOp level) b1 b2)

||| Wildberger Structural Multiplication (`*`):
||| Bilinearly combines elements via Level-1 `hyperOp` (`unionRecBox` on keys),
||| weighted by `mulWeight w1 w2`.
public export
mulRecBox : MultisetWeight c => RecBox c -> RecBox c -> RecBox c
mulRecBox = hyperOp 1

||| Wildberger Caret Exponentiation (`^`):
||| Bilinearly combines elements via Level-2 `hyperOp` (`mulRecBox` on keys),
||| weighted by `mulWeight w1 w2`.
public export
caretRecBox : MultisetWeight c => RecBox c -> RecBox c -> RecBox c
caretRecBox = hyperOp 2

||| Self-Caret pairing `m ^ m` via Level-2 `hyperOp` (`caretRecBox`).
public export
selfCaretRecBox : MultisetWeight c => RecBox c -> RecBox c
selfCaretRecBox m = caretRecBox m m

||| Scales or negates every child exponent in `(RecBox BoxInt)` via `caretRecBox p (wrapRecBox (scalarKeyRecBox d))`.
||| Notice `-m` negates parent multiplicities, while `m ^ [[-1]]` (`scaleChildrenRecBox (-1) m`) negates child exponents.
public export
scaleChildrenRecBox : BoxInt -> (RecBox BoxInt) -> RecBox BoxInt
scaleChildrenRecBox d p = caretRecBox p (wrapRecBox (scalarKeyRecBox d))

||| Scales every monomial exponent `x^k -> x^(d * k)` in a `(RecBox BoxInt)` polynomial via `caretRecBox`.
public export
scaleExponentsRecBox : Nat -> (RecBox BoxInt) -> RecBox BoxInt
scaleExponentsRecBox d = scaleChildrenRecBox (cast d)

||| Partitions a `(RecBox BoxInt)` into null (`[]`, lightlike) vs. non-null (interior) support.
public export
partitionNullInteriorRecBox : (RecBox BoxInt) -> ((RecBox BoxInt), (RecBox BoxInt))
partitionNullInteriorRecBox = partitionRecBox (== emptyRecBox)

||| Bilinear Caret pairing (`a ^ b`) partitioned into diagonal null (`[]`, `M_diag`) vs. off-null interior (`M_off`) support.
public export
caretNestedRecBox : (RecBox BoxInt) -> (RecBox BoxInt) -> ((RecBox BoxInt), (RecBox BoxInt))
caretNestedRecBox a b = partitionNullInteriorRecBox (caretRecBox a b)

||| Kuratowski Cartesian Outer Product (`><`):
||| Forms pure multiset pairs `{{k1}, {k1, k2}} = [[k1], [k1, k2]]` internally,
||| weighted by `mulWeight w1 w2`.
public export
outerRecBox : MultisetWeight c => RecBox c -> RecBox c -> RecBox c
outerRecBox (MkRecBox b1) (MkRecBox b2) =
  let one : c
      one = oneWeight {c}
      pairKey : RecBox c -> RecBox c -> RecBox c
      pairKey a b =
        let sa  = wrapRecBox a
            sab = setRecBox b one sa
        in setRecBox sab one (wrapRecBox sa)
  in MkRecBox (pairBoxWith pairKey b1 b2)

------------------------------------------------------------------------
-- 4. CANONICAL SYMBOLIC ALGEBRA INSTANCES ON `RecBox c`
------------------------------------------------------------------------

public export
MultisetWeight c => ZeroGroup (RecBox c) where
  zeroWeight     = emptyRecBox
  isZero         = isEmptyRecBox
  addWeight      = unionRecBox
  negWeight      = negateRecBox
  hadamardWeight (MkRecBox b1) (MkRecBox b2) = MkRecBox (hadamardBox b1 b2)

public export
MultisetWeight c => MonoidCoord (RecBox c) where
  combine = unionRecBox
  origin  = emptyRecBox
  isOrderPreserving = isOrderedGroupWeight {c}

public export
MultisetWeight c => GroupCoord (RecBox c) where
  inverse = negateRecBox

public export
MultisetWeight c => Semigroup (RecBox c) where
  (<+>) = unionRecBox

public export
MultisetWeight c => Monoid (RecBox c) where
  neutral = emptyRecBox

public export
MultisetWeight c => MultisetAlgebra c (RecBox c) where
  scaleM = scaleRecBox
  dotM (MkRecBox b1) (MkRecBox b2) =
    if boxHeight b1 <= boxHeight b2
      then foldBox (\k, w1, acc => addWeight acc (mulWeight w1 (lookupBox k b2))) zeroWeight b1
      else foldBox (\k, w2, acc => addWeight acc (mulWeight (lookupBox k b1) w2)) zeroWeight b2

public export
MultisetWeight c => MultisetOuter (RecBox c) (RecBox c) (RecBox c) where
  (><) = outerRecBox

public export
MultisetWeight c => MultisetWeight (RecBox c) where
  oneWeight       = singletonRecBox emptyRecBox oneWeight
  mulWeight       = mulRecBox
  weightMagnitude = totalL1RecBox

public export
Num (RecBox BoxInt) where
  (+) = unionRecBox
  (*) = mulRecBox
  fromInteger n = singletonRecBox emptyRecBox (MkBoxInt n)

public export
Neg (RecBox BoxInt) where
  negate = negateRecBox
  (-) = subRecBox


public export
powNatNum : Num a => a -> Nat -> a
powNatNum = powWith (fromInteger 1) (*)

||| Level-1 multiplicative contraction of a `(RecBox BoxInt)` of factors `{ p_i : e_i } -> prod_i p_i^(e_i)`
||| via `*` (`hyperOp 1`), dual to `unwrapRecBox` (`{ k_i : w_i } -> sum_i w_i * k_i` via `+` / `hyperOp 0`).
public export
productRecBox : (RecBox BoxInt) -> RecBox BoxInt
productRecBox = foldRecBox (\p, e, acc => if e > 0 then acc * powNatNum p (boxToNat e) else acc) 1

public export
castSupportRecBox : (MultisetWeight c, MultisetWeight d) => RecBox c -> RecBox d
castSupportRecBox m = castSupportLoop (recBoxDepth m) m
  where
    castSupportLoop : (MultisetWeight u, MultisetWeight v) => Nat -> RecBox u -> RecBox v
    castSupportLoop Z _ = emptyRecBox
    castSupportLoop (S rem) (MkRecBox b) =
      MkRecBox (foldBox (\k, w, acc =>
                           if isZero w then acc else setBox (castSupportLoop rem k) oneWeight acc)
                       BoxLeaf b)

------------------------------------------------------------------------
-- CONSTRUCTIVIST HEREDITARY MULTISET RECOGNIZER (`recognition-rule.md`)
------------------------------------------------------------------------

||| Checks recursively (bounded by cached `recBoxDepth`) that every AVL node at every
||| hereditary level satisfies strict BST ordering, exact `boxHeight` caches,
||| AVL balance `<= 1`, and zero-pruned weights (`[M, M^a] = []`).
public export
isCanonicalRecBox : MultisetWeight c => RecBox c -> Bool
isCanonicalRecBox m = checkRecBoxFuel (recBoxDepth m) m
  where
    checkRecBoxFuel : Nat -> RecBox c -> Bool
    checkRecBoxFuel Z       (MkRecBox BoxLeaf) = True
    checkRecBoxFuel Z       _                  = False
    checkRecBoxFuel (S rem) (MkRecBox b)       = isCanonicalBoxBy (checkRecBoxFuel rem) b

||| Total `Dec` recognizer verifying external or deserialized `RecBox c` candidates.
public export
recognizeCanonicalRecBox : MultisetWeight c => (m : RecBox c) -> Dec (isCanonicalRecBox m = True)
recognizeCanonicalRecBox m = recognizeBy isCanonicalRecBox m

||| Smart constructor packing a verified `RecBox c` into a certified `Subset`.
public export
toCanonicalRecBox : MultisetWeight c => (m : RecBox c) -> Maybe (Subset (RecBox c) (\x => isCanonicalRecBox x = True))
toCanonicalRecBox m = toSubsetBy isCanonicalRecBox m

------------------------------------------------------------------------
-- 5. BLACK / RED STRUCTURAL SHIFTS (`shiftKeysRecBox` & `shiftDepthRecBox`)
------------------------------------------------------------------------

||| Constructs `n` Black (`+1`) scalar quanta `{ [] : +n }`.
public export
blackShift : Nat -> RecBox BoxInt
blackShift n = scalarKeyRecBox (cast n)

||| Constructs `n` Red (`-1`) scalar quanta `{ [] : -n }`.
public export
redShift : Nat -> RecBox BoxInt
redShift n = scalarKeyRecBox (- cast n)

||| Horizontal key translation via Cauchy multiplication (`alpha^shift * m`).
public export
shiftKeysRecBox : MultisetWeight c => (shift : RecBox c) -> RecBox c -> RecBox c
shiftKeysRecBox shift m = mulRecBox (wrapRecBox shift) m

||| Vertical hereditary bracket-depth shift (`+1 -> wrapRecBox`, `-1 -> unwrapRecBox`).
public export
shiftDepthRecBox : (MultisetWeight c, MultisetWeight d) => (shift : RecBox c) -> RecBox d -> RecBox d
shiftDepthRecBox shift m0 =
  foldRecBox (\_, w, acc =>
               case compare w zeroWeight of
                 GT => iterateN (weightMagnitude w) wrapRecBox acc
                 LT => iterateN (weightMagnitude w) unwrapRecBox acc
                 EQ => acc)
             m0 shift

||| Canonical balanced unit Laurent pair `alpha^{+1} - alpha^{-1}` inside `RecBox BoxInt`.
public export
sampleUnitPairRecBox : RecBox BoxInt
sampleUnitPairRecBox = wrapRecBox (scalarKeyRecBox 1) - wrapRecBox (scalarKeyRecBox (-1))

public export
0 prfBlackRedAnnihilates :
  unionRecBox (FinScBox.RecBox.blackShift 1) (FinScBox.RecBox.redShift 1) =
  FinScBox.RecBox.emptyRecBox
prfBlackRedAnnihilates = Refl

public export
0 prfShiftKeysRoundTrip :
  (shiftKeysRecBox (redShift 1) (shiftKeysRecBox (blackShift 1) FinScBox.RecBox.sampleUnitPairRecBox)
   == FinScBox.RecBox.sampleUnitPairRecBox) = True
prfShiftKeysRoundTrip = Refl

public export
0 prfShiftKeysAnnihilatedIsId :
  (shiftKeysRecBox (unionRecBox (blackShift 1) (redShift 1)) FinScBox.RecBox.sampleUnitPairRecBox
   == FinScBox.RecBox.sampleUnitPairRecBox) = True
prfShiftKeysAnnihilatedIsId = Refl

public export
0 prfShiftDepthRoundTrip :
  (shiftDepthRecBox (redShift 1) (shiftDepthRecBox (blackShift 1) FinScBox.RecBox.sampleUnitPairRecBox)
   == FinScBox.RecBox.sampleUnitPairRecBox) = True
prfShiftDepthRoundTrip = Refl

public export
0 prfShiftDepthAnnihilatedIsId :
  (shiftDepthRecBox (unionRecBox (blackShift 1) (redShift 1)) FinScBox.RecBox.sampleUnitPairRecBox
   == FinScBox.RecBox.sampleUnitPairRecBox) = True
prfShiftDepthAnnihilatedIsId = Refl


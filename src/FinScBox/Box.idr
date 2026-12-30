module FinScBox.Box

import public Data.DPair
import public Data.Maybe
import public FinScBox.BoxInt
import public FinScBox.Interfaces

%default total

------------------------------------------------------------------------
-- 1. CANONICAL HEIGHT-CACHED AVL BOX CONTAINER (`Box c k`)
------------------------------------------------------------------------

||| Canonical coordinate-indexed multiset carrier (`Box c k`) backed by an
||| O(log N) height-cached AVL binary search tree mapping keys `k` to
||| multiplicity weights `c` (typically `BoxInt`, `SignedBit`, or `MultisetBit`).
public export
data Box : (c : Type) -> (k : Type) -> Type where
  BoxLeaf : Box c k
  BoxNode : (height : Nat) -> (left : Box c k) -> (key : k) -> (weight : c) -> (right : Box c k) -> Box c k

||| O(1) cached AVL height accessor.
public export
boxHeight : Box c k -> Nat
boxHeight BoxLeaf              = Z
boxHeight (BoxNode h _ _ _ _)  = h

||| Exact structural node count (non-zero entry bound) for `GohBound` and zipper termination.
public export
boxNodeCount : Box c k -> Nat
boxNodeCount BoxLeaf             = Z
boxNodeCount (BoxNode _ l _ _ r) = S (boxNodeCount l + boxNodeCount r)

||| Construct an AVL node recomputing cached height in O(1).
public export
mkBoxNode : Box c k -> k -> c -> Box c k -> Box c k
mkBoxNode l k w r =
  let hl = boxHeight l
      hr = boxHeight r
  in BoxNode (S (if hl >= hr then hl else hr)) l k w r

------------------------------------------------------------------------
-- 2. AVL ROTATIONS, BALANCING & DELETION
------------------------------------------------------------------------

||| Single right rotation preserving in-order key ordering.
public export
rotateRightBox : Box c k -> k -> c -> Box c k -> Box c k
rotateRightBox (BoxNode _ ll lx lc lr) x c r = mkBoxNode ll lx lc (mkBoxNode lr x c r)
rotateRightBox l                       x c r = mkBoxNode l x c r

||| Single left rotation preserving in-order key ordering.
public export
rotateLeftBox : Box c k -> k -> c -> Box c k -> Box c k
rotateLeftBox l x c (BoxNode _ rl rx rc rr) = mkBoxNode (mkBoxNode l x c rl) rx rc rr
rotateLeftBox l x c r                       = mkBoxNode l x c r

||| AVL height-rebalancing constructor.
public export
balanceBoxNode : Box c k -> k -> c -> Box c k -> Box c k
balanceBoxNode l x c r =
  let hl = boxHeight l
      hr = boxHeight r
  in if hl > hr + 1 then
       case l of
         BoxLeaf => mkBoxNode l x c r
         BoxNode _ ll lx lc lr =>
           if boxHeight ll >= boxHeight lr
             then rotateRightBox l x c r
             else rotateRightBox (rotateLeftBox ll lx lc lr) x c r
     else if hr > hl + 1 then
       case r of
         BoxLeaf => mkBoxNode l x c r
         BoxNode _ rl rx rc rr =>
           if boxHeight rr >= boxHeight rl
             then rotateLeftBox l x c r
             else rotateLeftBox l x c (rotateRightBox rl rx rc rr)
     else
       mkBoxNode l x c r

||| Extracts and removes the minimum-key entry of a non-empty `Box c k`.
public export
extractMinBox : Box c k -> Maybe (k, c, Box c k)
extractMinBox BoxLeaf = Nothing
extractMinBox (BoxNode _ BoxLeaf x c r) = Just (x, c, r)
extractMinBox (BoxNode _ l x c r) =
  case extractMinBox l of
    Nothing => Just (x, c, r)
    Just (minK, minW, l') => Just (minK, minW, balanceBoxNode l' x c r)

||| Returns the maximum-key `(k, c)` entry of a non-empty `Box c k` in O(log N) right-spine steps.
public export
maxEntryBox : Box c k -> Maybe (k, c)
maxEntryBox BoxLeaf                   = Nothing
maxEntryBox (BoxNode _ _ x c BoxLeaf) = Just (x, c)
maxEntryBox (BoxNode _ _ _ _ r)       = maxEntryBox r

||| Deletes the root entry given left and right subtrees, rebalancing in O(log N).
public export
deleteRootBoxNode : Box c k -> k -> Box c k -> Box c k
deleteRootBoxNode BoxLeaf _ r = r
deleteRootBoxNode l       _ BoxLeaf = l
deleteRootBoxNode l       _ r =
  case extractMinBox r of
    Nothing => l
    Just (minK, minW, r') => balanceBoxNode l minK minW r'

||| Joins AVL trees `l` and `r` with root `(k, w)` when `boxHeight l > boxHeight r + 1`.
public export
joinRightBox : Box c k -> k -> c -> Box c k -> Box c k
joinRightBox BoxLeaf k w r = mkBoxNode BoxLeaf k w r
joinRightBox l@(BoxNode hl ll lx lw lr) k w r =
  if hl <= boxHeight r + 1
    then balanceBoxNode l k w r
    else balanceBoxNode ll lx lw (joinRightBox lr k w r)

||| Joins AVL trees `l` and `r` with root `(k, w)` when `boxHeight r > boxHeight l + 1`.
public export
joinLeftBox : Box c k -> k -> c -> Box c k -> Box c k
joinLeftBox l k w BoxLeaf = mkBoxNode l k w BoxLeaf
joinLeftBox l k w r@(BoxNode hr rl rx rw rr) =
  if hr <= boxHeight l + 1
    then balanceBoxNode l k w r
    else balanceBoxNode (joinLeftBox l k w rl) rx rw rr

||| General O(|hL - hR|) AVL join preserving strict BST ordering (`l < k < r`) with zero key comparisons.
public export
joinBox : Box c k -> k -> c -> Box c k -> Box c k
joinBox l k w r =
  let hl = boxHeight l
      hr = boxHeight r
  in if hl > hr + 1
       then joinRightBox l k w r
       else if hr > hl + 1
         then joinLeftBox l k w r
         else BoxNode (S (if hl >= hr then hl else hr)) l k w r

||| Joins two disjoint ordered AVL trees (`keys l < keys r`) with zero key comparisons.
public export
join2Box : Box c k -> Box c k -> Box c k
join2Box BoxLeaf r = r
join2Box l BoxLeaf = l
join2Box l r =
  case extractMinBox r of
    Nothing               => l
    Just (minK, minW, r') => joinBox l minK minW r'

||| Splits `Box c k` around key `x` into `(< x, lookup x, > x)` in O(log N).
public export
splitBox : Ord k => k -> Box c k -> (Box c k, Maybe c, Box c k)
splitBox _ BoxLeaf = (BoxLeaf, Nothing, BoxLeaf)
splitBox x (BoxNode _ l k w r) =
  case compare x k of
    EQ => (l, Just w, r)
    LT => let (ll, found, lr) = splitBox x l
          in (ll, found, joinBox lr k w r)
    GT => let (rl, found, rr) = splitBox x r
          in (joinBox l k w rl, found, rr)

||| Deletes a key from `Box c k` while preserving AVL balance.
public export
deleteBox : Ord k => k -> Box c k -> Box c k
deleteBox _ BoxLeaf = BoxLeaf
deleteBox target (BoxNode _ l k w r) =
  case compare target k of
    LT => balanceBoxNode (deleteBox target l) k w r
    GT => balanceBoxNode l k w (deleteBox target r)
    EQ => deleteRootBoxNode l k r

------------------------------------------------------------------------
-- 3. KEYED LOOKUPS, OVERWRITES & ACCUMULATING INSERTIONS
------------------------------------------------------------------------

||| Generic AVL key-comparator lookup on `Box d k`, returning `def` when absent (no `MultisetWeight` constraint).
public export
lookupWithDefault : d -> (k -> Ordering) -> Box d k -> d
lookupWithDefault def _   BoxLeaf = def
lookupWithDefault def cmp (BoxNode _ l x w r) =
  case cmp x of
    EQ => w
    LT => lookupWithDefault def cmp l
    GT => lookupWithDefault def cmp r

||| Generic AVL alter on `Box d k` (no `MultisetWeight` constraint).
public export
alterBoxWith : (k -> Ordering) -> (() -> k) -> (Maybe d -> Maybe d) -> Box d k -> Box d k
alterBoxWith _ mkK f BoxLeaf =
  case f Nothing of
    Nothing => BoxLeaf
    Just w  => BoxNode 1 BoxLeaf (mkK ()) w BoxLeaf
alterBoxWith cmp mkK f (BoxNode _ l x cur r) =
  case cmp x of
    EQ => case f (Just cur) of
            Nothing => deleteRootBoxNode l x r
            Just w  => mkBoxNode l x w r
    LT => balanceBoxNode (alterBoxWith cmp mkK f l) x cur r
    GT => balanceBoxNode l x cur (alterBoxWith cmp mkK f r)

||| Looks up a key in `Box v k`, returning `zeroWeight` when absent.
public export
lookupBox : Ord k => ZeroGroup v => k -> Box v k -> v
lookupBox val = lookupWithDefault zeroWeight (compare val)

||| Canonical zero-pruning overwrite: sets `val` to `w`, deleting the node
||| whenever `isZero w` holds so `BoxLeaf` remains the unique canonical zero.
public export
setBox : Ord k => ZeroGroup v => k -> v -> Box v k -> Box v k
setBox val w = alterBoxWith (compare val) (\() => val) (\_ => if isZero w then Nothing else Just w)

||| Accumulates `dw` onto `val` (`cur + dw`), pruning on annihilation.
public export
addAtKeyBox : Ord k => ZeroGroup v => k -> v -> Box v k -> Box v k
addAtKeyBox val dw m =
  if isZero dw then m
  else alterBoxWith (compare val) (\() => val)
         (\case
            Nothing  => Just dw
            Just cur => let newW = addWeight cur dw in if isZero newW then Nothing else Just newW)
         m

------------------------------------------------------------------------
-- 4. CONSTRUCTORS & IN-ORDER FOLDING
------------------------------------------------------------------------

||| Constructs a `Box v k` from a list of `(key, payload)` pairs, accumulating duplicates and pruning zeros.
public export
fromListBox : Ord k => ZeroGroup v => List (k, v) -> Box v k
fromListBox = foldl (\acc, (k, w) => addAtKeyBox k w acc) BoxLeaf

||| Constructs a canonical `Box v (Fin n)` by indexing list elements across `0 .. n - 1`.
public export
fromSeqBox : {n : Nat} -> ZeroGroup v => List v -> Box v (Fin n)
fromSeqBox {n} = go n id BoxLeaf
  where
    go : (m : Nat) -> (Fin m -> Fin n) -> Box v (Fin n) -> List v -> Box v (Fin n)
    go (S k) inj acc (x :: xs) = go k (\i => inj (FS i)) (setBox (inj FZ) x acc) xs
    go _     _   acc _         = acc

||| Constructs a canonical `Box v (Fin n)` by tabulating `f : Fin n -> v`.
public export
tabulateFinBox : {n : Nat} -> ZeroGroup v => (Fin n -> v) -> Box v (Fin n)
tabulateFinBox f = go n id BoxLeaf
  where
    go : (k : Nat) -> (Fin k -> Fin n) -> Box v (Fin n) -> Box v (Fin n)
    go Z     _   acc = acc
    go (S m) inj acc = go m (\x => inj (FS x)) (setBox (inj FZ) (f (inj FZ)) acc)

||| Full unsigned support `Box MultisetBit (Fin n)` over all `0 .. n - 1`.
public export
finSupportBox : (n : Nat) -> Box MultisetBit (Fin n)
finSupportBox n = tabulateFinBox {n} (\_ => OneBit)

||| Constructs a zero-pruned singleton `Box v k`.
public export
singletonBox : ZeroGroup v => k -> v -> Box v k
singletonBox k w = if isZero w then BoxLeaf else BoxNode 1 BoxLeaf k w BoxLeaf

||| In-order left fold `(k -> c -> acc -> acc)` over `Box c k`.
public export
foldBox : (k -> c -> acc -> acc) -> acc -> Box c k -> acc
foldBox _ acc BoxLeaf = acc
foldBox f acc (BoxNode _ l k w r) =
  let accL = foldBox f acc l
      accM = f k w accL
  in foldBox f accM r

||| Structurally recursive in-order right fold `(k -> c -> b -> b)` over `Box c k`.
public export
foldBoxTreeR : (f : k -> c -> b -> b) -> b -> Box c k -> b
foldBoxTreeR _ z BoxLeaf = z
foldBoxTreeR f z (BoxNode _ l k w r) =
  foldBoxTreeR f (f k w (foldBoxTreeR f z r)) l

||| Maps a function over weights in `Box c k`, preserving AVL structure.
public export
mapBoxWeight : (c -> d) -> Box c k -> Box d k
mapBoxWeight _ BoxLeaf = BoxLeaf
mapBoxWeight f (BoxNode h l k w r) = BoxNode h (mapBoxWeight f l) k (f w) (mapBoxWeight f r)

||| Evaluates the number of active non-zero weight nodes in a `Box v k` with zero heap allocation.
public export
boxNonZeroCount : ZeroGroup v => Box v k -> Nat
boxNonZeroCount = foldBox (\_, w, acc => if isZero w then acc else S acc) 0

||| Sum of unsigned `weightMagnitude`s across all top-level entries of `Box c k` in O(N).
public export
totalL1Box : MultisetWeight c => Box c k -> Nat
totalL1Box = foldBox (\_, w, acc => acc + weightMagnitude w) 0

||| O(1) extractor for a single-entry canonical AVL `Box c k`.
public export
extractBoxSingleton : Box c k -> Maybe (k, c)
extractBoxSingleton (BoxNode _ BoxLeaf k w BoxLeaf) = Just (k, w)
extractBoxSingleton _                               = Nothing

||| O(1) in-order extractor `((k1, w1), (k2, w2))` (`k1 < k2`) for any 2-entry AVL `Box c k`.
public export
extractBoxPair : Box c k -> Maybe ((k, c), (k, c))
extractBoxPair (BoxNode _ (BoxNode _ BoxLeaf k1 w1 BoxLeaf) k2 w2 BoxLeaf) = Just ((k1, w1), (k2, w2))
extractBoxPair (BoxNode _ BoxLeaf k1 w1 (BoxNode _ BoxLeaf k2 w2 BoxLeaf)) = Just ((k1, w1), (k2, w2))
extractBoxPair _                                                           = Nothing

||| Short-circuiting universal predicate over all stored `(key, weight)` entries in `Box c k`.
public export
allBox : (k -> c -> Bool) -> Box c k -> Bool
allBox _ BoxLeaf             = True
allBox p (BoxNode _ l k w r) = p k w && allBox p l && allBox p r

||| Short-circuiting in-order search returning the first `Just` result in `Box c k`.
public export
findBox : (k -> c -> Maybe r) -> Box c k -> Maybe r
findBox _ BoxLeaf = Nothing
findBox f (BoxNode _ l k w r) =
  case findBox f l of
    Just res => Just res
    Nothing  =>
      case f k w of
        Just res => Just res
        Nothing  => findBox f r

||| Maps a key-aware function over `Box c k` and prunes any resulting `zeroWeight` entries in O(N) with zero key comparisons.
public export
mapPruneWithKeyBox : ZeroGroup d => (k -> c -> d) -> Box c k -> Box d k
mapPruneWithKeyBox _ BoxLeaf = BoxLeaf
mapPruneWithKeyBox f (BoxNode _ l k w r) =
  let l' = mapPruneWithKeyBox f l
      r' = mapPruneWithKeyBox f r
      w' = f k w
  in if isZero w' then join2Box l' r' else joinBox l' k w' r'

||| Maps a weight function over `Box c k` and prunes any resulting `zeroWeight` entries in O(N) with zero key comparisons.
public export
mapPruneBox : ZeroGroup d => (c -> d) -> Box c k -> Box d k
mapPruneBox f = mapPruneWithKeyBox (\_, w => f w)

------------------------------------------------------------------------
-- 5. BOUNDED LEFT-SPINE ZIPPER, EQUALITY & ORDERING (ZERO LIST ALLOCATION)
------------------------------------------------------------------------

||| Incremental AVL left-spine traversal zipper avoiding full-tree `List` and tuple allocation.
public export
data BoxZipper : (c : Type) -> (k : Type) -> Type where
  BZNil  : BoxZipper c k
  BZCons : k -> c -> Box c k -> BoxZipper c k -> BoxZipper c k

||| Pushes the left spine of a `Box c k` onto an existing zipper stack.
public export
pushLeftBox : Box c k -> BoxZipper c k -> BoxZipper c k
pushLeftBox BoxLeaf             acc = acc
pushLeftBox (BoxNode _ l k w r) acc = pushLeftBox l (BZCons k w r acc)

||| Bounded probe pop distinguishing clean exhaustion (`Just Nothing`) from probe fuel exhaustion (`Nothing`).
public export
popNextNonZeroZipperTry : ZeroGroup v => Nat -> BoxZipper v k -> Maybe (Maybe (k, v, BoxZipper v k))
popNextNonZeroZipperTry _ BZNil = Just Nothing
popNextNonZeroZipperTry Z _     = Nothing
popNextNonZeroZipperTry (S fuel) (BZCons k w r rest) =
  let nextStk = pushLeftBox r rest
  in if isZero w then popNextNonZeroZipperTry fuel nextStk else Just (Just (k, w, nextStk))

||| Zero-pre-scan probe comparator returning `Just ord` when decided within `fuel` steps,
||| avoiding `boxNodeCount` scans on early mismatches and small trees.
public export
compareBoxZipperTry : Ord k => ZeroGroup v =>
                      Nat -> BoxZipper v k -> BoxZipper v k -> Maybe Ordering
compareBoxZipperTry Z _ _ = Nothing
compareBoxZipperTry (S fuel) z1 z2 =
  case (popNextNonZeroZipperTry (S fuel) z1, popNextNonZeroZipperTry (S fuel) z2) of
    (Just Nothing, Just Nothing)   => Just EQ
    (Just Nothing, Just (Just _))  => Just LT
    (Just (Just _), Just Nothing)  => Just GT
    (Just (Just (k1, w1, r1)), Just (Just (k2, w2, r2))) =>
      case compare k1 k2 of
        EQ => case compare w1 w2 of
                EQ  => compareBoxZipperTry fuel r1 r2
                ord => Just ord
        ord => Just ord
    _ => Nothing

||| Zero-allocation fast path checking equality when two `Box v k` trees share identical AVL shape.
public export
sameShapeBoxEqual : Eq k => ZeroGroup v => Box v k -> Box v k -> Bool
sameShapeBoxEqual BoxLeaf BoxLeaf = True
sameShapeBoxEqual (BoxNode h1 l1 k1 w1 r1) (BoxNode h2 l2 k2 w2 r2) =
  h1 == h2 && k1 == k2 && w1 == w2 && sameShapeBoxEqual l1 l2 && sameShapeBoxEqual r1 r2
sameShapeBoxEqual _ _ = False

public export
eqBoxZipperTry : Eq k => ZeroGroup v => Nat -> BoxZipper v k -> BoxZipper v k -> Maybe Bool
eqBoxZipperTry Z _ _ = Nothing
eqBoxZipperTry (S fuel) z1 z2 =
  case (popNextNonZeroZipperTry (S fuel) z1, popNextNonZeroZipperTry (S fuel) z2) of
    (Just Nothing, Just Nothing)  => Just True
    (Just Nothing, Just (Just _)) => Just False
    (Just (Just _), Just Nothing) => Just False
    (Just (Just (k1, w1, r1)), Just (Just (k2, w2, r2))) =>
      if k1 == k2 && w1 == w2 then eqBoxZipperTry fuel r1 r2 else Just False
    _ => Nothing

||| Structural equality test via zero-allocation same-shape check, bounded O(1) probe,
||| and full incremental non-zero zipper fallback.
public export
structuralBoxTreeEqual : Eq k => ZeroGroup v => Box v k -> Box v k -> Bool
structuralBoxTreeEqual t1 t2 =
  sameShapeBoxEqual t1 t2 ||
  let z1 = pushLeftBox t1 BZNil
      z2 = pushLeftBox t2 BZNil
  in case eqBoxZipperTry 16 z1 z2 of
       Just res => res
       Nothing  => fromMaybe True (eqBoxZipperTry (S (boxNodeCount t1 + boxNodeCount t2)) z1 z2)

public export
Eq k => ZeroGroup v => Eq (Box v k) where
  (==) = structuralBoxTreeEqual

public export
Eq k => ZeroGroup v => Eq (BoxZipper v k) where
  BZNil               == BZNil               = True
  (BZCons k1 w1 r1 x) == (BZCons k2 w2 r2 y) = k1 == k2 && w1 == w2 && r1 == r2 && x == y
  _                   == _                   = False

public export
Ord k => ZeroGroup v => Ord (Box v k) where
  compare t1 t2 =
    let z1 = pushLeftBox t1 BZNil
        z2 = pushLeftBox t2 BZNil
    in case compareBoxZipperTry 16 z1 z2 of
         Just ord => ord
         Nothing  => fromMaybe EQ (compareBoxZipperTry (S (boxNodeCount t1 + boxNodeCount t2)) z1 z2)

public export
Show k => Show c => Show (Box c k) where
  show t =
    "Box([" ++
    foldBoxTreeR (\k, w, acc =>
                    let entry = show (k, w)
                    in if acc == "" then entry else entry ++ ", " ++ acc)
                 "" t ++
    "])"

public export
Foldable (Box c) where
  foldr f z t = foldBoxTreeR (\x, _, acc => f x acc) z t

------------------------------------------------------------------------
-- 6. POINTWISE ALGEBRAIC, RELATIONAL & NESTED PRODUCT OPERATORS
------------------------------------------------------------------------

||| Pointwise negation of all payloads in a `Box v k`.
public export
negateBox : ZeroGroup v => Box v k -> Box v k
negateBox = mapBoxWeight negWeight

||| Tree-to-tree AVL split/join merge (`A + B` when `negRight = False`, `A - B` when `negRight = True`).
public export
mergeSplitBox : Ord k => ZeroGroup v => (negRight : Bool) -> Box v k -> Box v k -> Box v k
mergeSplitBox negRight BoxLeaf t2 = if negRight then negateBox t2 else t2
mergeSplitBox _        t1 BoxLeaf = t1
mergeSplitBox negRight (BoxNode _ l1 k w1 r1) t2 =
  let (l2, optW2, r2) = splitBox k t2
      l' = mergeSplitBox negRight l1 l2
      r' = mergeSplitBox negRight r1 r2
  in case optW2 of
       Nothing => joinBox l' k w1 r'
       Just w2 =>
         let w' = addWeight w1 (if negRight then negWeight w2 else w2)
         in if isZero w' then join2Box l' r' else joinBox l' k w' r'

||| Unified AVL superposition/difference (`A + B` or `A - B`), pruning zeros.
public export
mergeBox : Ord k => ZeroGroup v => (negRight : Bool) -> Box v k -> Box v k -> Box v k
mergeBox negRight BoxLeaf t2 = if negRight then negateBox t2 else t2
mergeBox _        t1 BoxLeaf = t1
mergeBox negRight t1@(BoxNode h1 _ _ _ _) t2@(BoxNode h2 _ _ _ _) =
  if h1 > h2 + 2
    then foldBox (\k, w, acc => addAtKeyBox k (if negRight then negWeight w else w) acc) t1 t2
    else if h2 > h1 + 2
      then let base = if negRight then negateBox t2 else t2
           in foldBox (\k, w, acc => addAtKeyBox k w acc) base t1
      else mergeSplitBox negRight t1 t2

||| Exact pointwise superposition/sum of two `Box v k` structures (`A + B`), pruning zeros.
public export
unionBox : Ord k => ZeroGroup v => Box v k -> Box v k -> Box v k
unionBox = mergeBox False

||| Pointwise difference of two `Box v k` structures (`A - B`), pruning zeros.
public export
subBox : Ord k => ZeroGroup v => Box v k -> Box v k -> Box v k
subBox = mergeBox True

||| Pointwise scalar multiplication by `s : c`, annihilating on `isZero s` and fast-pathing unit scalars.
public export
scaleBox : MultisetAlgebra c v => c -> Box v k -> Box v k
scaleBox _ BoxLeaf = BoxLeaf
scaleBox s t =
  if isZero s then BoxLeaf
  else if s == oneWeight then t
  else mapPruneBox (scaleM s) t

||| Total signed payload (`sum_k w_k`) across all active coordinates.
public export
totalMassBox : ZeroGroup v => Box v k -> v
totalMassBox = foldBox (\_, w, acc => addWeight acc w) zeroWeight

||| Checks whether two `Box` structures share zero active coordinates in O(min(|a|, |b|) log max(|a|, |b|)).
public export
disjointBox : Ord k => ZeroGroup v => ZeroGroup u => Box v k -> Box u k -> Bool
disjointBox a b =
  if boxHeight a <= boxHeight b
    then allBox (\k, w => isZero w || isZero (lookupBox k b)) a
    else allBox (\k, w => isZero w || isZero (lookupBox k a)) b

||| Filters entries of `Box c k` by a key predicate in O(N) with zero key comparisons.
public export
filterBox : (k -> Bool) -> Box c k -> Box c k
filterBox _ BoxLeaf = BoxLeaf
filterBox p (BoxNode _ l k w r) =
  let l' = filterBox p l
      r' = filterBox p r
  in if p k then joinBox l' k w r' else join2Box l' r'

||| Unsigned support indicator (`oneWeight {c=d}` on every non-zero key, `zeroWeight` pruned) in O(N).
public export
supportBox : ZeroGroup v => MultisetWeight d => Box v k -> Box d k
supportBox = mapPruneBox (\w => if isZero w then zeroWeight else oneWeight)

||| Single-pass O(N) partition of `Box c k` into `(matching, nonMatching)` with zero key comparisons.
public export
partitionBox : (k -> Bool) -> Box c k -> (Box c k, Box c k)
partitionBox _ BoxLeaf = (BoxLeaf, BoxLeaf)
partitionBox p (BoxNode _ l k w r) =
  let (ly, ln) = partitionBox p l
      (ry, rn) = partitionBox p r
  in if p k
       then (joinBox ly k w ry, join2Box ln rn)
       else (join2Box ly ry, joinBox ln k w rn)

||| Retains entries of `t` whose keys are non-zero in `mask`, folding over the smaller-height tree.
public export
maskByBox : Ord k => ZeroGroup v => ZeroGroup u => Box v k -> Box u k -> Box v k
maskByBox BoxLeaf _ = BoxLeaf
maskByBox _ BoxLeaf = BoxLeaf
maskByBox t@(BoxNode ht _ _ _ _) mask@(BoxNode hm _ _ _ _) =
  if ht <= hm
    then filterBox (\k => not (isZero (lookupBox k mask))) t
    else foldBox (\k, mw, acc => if isZero mw then acc else setBox k (lookupBox k t) acc) BoxLeaf mask

||| Retains entries of `t` whose keys are zero (absent) in `mask`.
public export
maskOutBox : Ord k => ZeroGroup v => ZeroGroup u => Box u k -> Box v k -> Box v k
maskOutBox BoxLeaf t = t
maskOutBox _ BoxLeaf = BoxLeaf
maskOutBox mask t = filterBox (\k => isZero (lookupBox k mask)) t

||| Tree-to-tree AVL split/join Hadamard product (`O(M log(N/M + 1))`, preserving operand order).
public export
hadamardSplitBox : Ord k => ZeroGroup v => Bool -> Box v k -> Box v k -> Box v k
hadamardSplitBox _ BoxLeaf _ = BoxLeaf
hadamardSplitBox _ _ BoxLeaf = BoxLeaf
hadamardSplitBox flipMul (BoxNode _ l1 k w1 r1) t2 =
  let (l2, optW2, r2) = splitBox k t2
      l' = hadamardSplitBox flipMul l1 l2
      r' = hadamardSplitBox flipMul r1 r2
  in case optW2 of
       Nothing => join2Box l' r'
       Just w2 =>
         let prod = if flipMul then hadamardWeight w2 w1 else hadamardWeight w1 w2
         in if isZero prod then join2Box l' r' else joinBox l' k prod r'

||| Pointwise Hadamard product (`A .*. B`) on `Box v k` at any nesting depth, using split/join for comparable trees
||| and smaller-tree lookup for tiny masks while preserving `hadamardWeight w1 w2` operand order.
public export
hadamardBox : Ord k => ZeroGroup v => Box v k -> Box v k -> Box v k
hadamardBox BoxLeaf _ = BoxLeaf
hadamardBox _ BoxLeaf = BoxLeaf
hadamardBox t1@(BoxNode h1 _ _ _ _) t2@(BoxNode h2 _ _ _ _) =
  if h1 <= h2
    then if h1 <= 2
           then foldBox (\k, w1, acc =>
                           let prod = hadamardWeight w1 (lookupBox k t2)
                           in if isZero prod then acc else setBox k prod acc)
                        BoxLeaf t1
           else hadamardSplitBox False t1 t2
    else if h2 <= 2
           then foldBox (\k, w2, acc =>
                           let prod = hadamardWeight (lookupBox k t1) w2
                           in if isZero prod then acc else setBox k prod acc)
                        BoxLeaf t2
           else hadamardSplitBox True t2 t1

||| Canonical inner product (`A <.> B`) returning scalar multiplicity weight `c`,
||| folding over the smaller-height tree while preserving `dotM w1 w2` operand order.
public export
dotBox : Ord k => MultisetAlgebra c v => Box v k -> Box v k -> c
dotBox BoxLeaf _ = zeroWeight
dotBox _ BoxLeaf = zeroWeight
dotBox t1@(BoxNode h1 _ _ _ _) t2@(BoxNode h2 _ _ _ _) =
  if h1 <= h2
    then foldBox (\k, w1, acc => addWeight acc (dotM w1 (lookupBox k t2))) zeroWeight t1
    else foldBox (\k, w2, acc => addWeight acc (dotM (lookupBox k t1) w2)) zeroWeight t2

||| 1-level ring/weight contraction `sum_k mulWeight u[k] v[k]` over any `(Ord k, MultisetWeight r)`
||| (including `BoxInt`, `SignedBit`, `MultisetBit`, `PolyNumber`, and multivariate `Box BoxInt (Space n)`).
public export
contractBox : Ord k => MultisetWeight r => Box r k -> Box r k -> r
contractBox BoxLeaf _ = zeroWeight
contractBox _ BoxLeaf = zeroWeight
contractBox t1@(BoxNode h1 _ _ _ _) t2@(BoxNode h2 _ _ _ _) =
  if h1 <= h2
    then foldBox (\k, w1, acc => addWeight acc (mulWeight w1 (lookupBox k t2))) zeroWeight t1
    else foldBox (\k, w2, acc => addWeight acc (mulWeight (lookupBox k t1) w2)) zeroWeight t2

||| Scales every entry of `Box r k` on the left by `w : r` via `mulWeight`,
||| short-circuiting `zeroWeight` and `oneWeight` in O(1).
public export
scaleWeightBox : MultisetWeight r => r -> Box r k -> Box r k
scaleWeightBox _ BoxLeaf = BoxLeaf
scaleWeightBox w b =
  if isZero w then BoxLeaf
  else if w == oneWeight then b
  else mapPruneBox (mulWeight w) b

||| Generalized all-pairs box multiplication (`pairBoxWith`):
||| Pairs every active `(k1, w1)` in `t1` with every active `(k2, w2)` in `t2`,
||| combines coordinates via `f k1 k2`, multiplies weights via `mulWeight w1 w2`,
||| and consolidates colliding output keys with automatic zero-pruning.
public export
pairBoxWith : Ord k3 => MultisetWeight c =>
              (f : k1 -> k2 -> k3) ->
              Box c k1 ->
              Box c k2 ->
              Box c k3
pairBoxWith _ BoxLeaf _ = BoxLeaf
pairBoxWith _ _ BoxLeaf = BoxLeaf
pairBoxWith f t1 t2 =
  foldBox (\k1, w1, treeAcc =>
             foldBox (\k2, w2, acc =>
                        let prod = mulWeight w1 w2
                        in if isZero prod then acc else addAtKeyBox (f k1 k2) prod acc)
                     treeAcc
                     t2)
          BoxLeaf
          t1

||| Coordinate pushforward re-indexing `k1 -> k2` and summing colliding payloads.
public export
mapBox : Ord k2 => ZeroGroup v => (k1 -> k2) -> Box v k1 -> Box v k2
mapBox _ BoxLeaf = BoxLeaf
mapBox f m = foldBox (\c1, w, acc => addAtKeyBox (f c1) w acc) BoxLeaf m

||| Monoidal convolution (`mulBoxWith`) over any `MonoidCoord k` and `MultisetWeight c`.
public export
mulBoxWith : MonoidCoord k => MultisetWeight c => Box c k -> Box c k -> Box c k
mulBoxWith = pairBoxWith combine


||| Scales all entries of a `Box BoxInt k` by `num`, divides symmetrically by `den`,
||| and prunes magnitudes below `minCut` in a single O(N) pass.
public export
mulDivPruneBox : (num, den, minCut : BoxInt) -> Box BoxInt k -> Box BoxInt k
mulDivPruneBox num den minCut b =
  if den <= 0 || boxIsZero num
    then BoxLeaf
    else if num == 1 && den == 1 && minCut <= 1
      then b
      else
        let pruneCut : BoxInt -> BoxInt
            pruneCut q = if abs q >= minCut then q else zeroWeight
        in if num == 1 && den == 1
             then mapPruneBox pruneCut b
             else if num == 1
               then mapPruneBox (\w => pruneCut (tdivPosBox w den)) b
               else mapPruneBox (\w => pruneCut (tdivPosBox (num * w) den)) b

||| Divides all entries of a `Box BoxInt k` symmetrically by `den` and prunes values below `minCut` in O(N).
public export
scaleDivPruneBox : (den, minCut : BoxInt) -> Box BoxInt k -> Box BoxInt k
scaleDivPruneBox = mulDivPruneBox 1

------------------------------------------------------------------------
-- 7. STANDARD ALGEBRAIC INSTANCES ON `Box v k` (ARBITRARY NESTING)
------------------------------------------------------------------------

public export
Ord k => ZeroGroup v => ZeroGroup (Box v k) where
  zeroWeight     = BoxLeaf
  isZero BoxLeaf = True
  isZero _       = False
  addWeight      = unionBox
  negWeight      = negateBox
  hadamardWeight = hadamardBox

public export
Ord k => ZeroGroup v => Semigroup (Box v k) where
  (<+>) = unionBox

public export
Ord k => ZeroGroup v => Monoid (Box v k) where
  neutral = BoxLeaf

public export
Ord k => MultisetAlgebra c v => MultisetAlgebra c (Box v k) where
  scaleM = scaleBox
  dotM   = dotBox

||| Monoid-ring closure: `Box c k` over any `(MonoidCoord k, MultisetWeight c)` is itself a `MultisetWeight`
||| (including multivariate polynomial rings `Box BoxInt (Space n)`).
public export
MonoidCoord k => MultisetWeight c => MultisetWeight (Box c k) where
  oneWeight       = singletonBox origin oneWeight
  mulWeight       = mulBoxWith
  weightMagnitude = foldBox (\_, w, acc => acc + weightMagnitude w) 0

||| Monoid ring `Z[k]` over `MonoidCoord k`: pointwise superposition (`+`),
||| Cauchy convolution (`*`), and scalar embedding at `origin` (`fromInteger`).
public export
MonoidCoord k => Num (Box BoxInt k) where
  (+) = unionBox
  (*) = mulBoxWith
  fromInteger n = singletonBox origin (MkBoxInt n)

public export
MonoidCoord k => Neg (Box BoxInt k) where
  negate = negateBox
  (-) = subBox

||| Universal monoidal fold over `Box v k`, lifting each active entry into any `Monoid m`.
public export
foldMapBox : Monoid m => (k -> v -> m) -> Box v k -> m
foldMapBox f = foldBox (\k, w, acc => acc <+> f k w) neutral

public export
powNatNum : Num a => a -> Nat -> a
powNatNum = powWith (fromInteger 1) (*)

||| Multiplicative contraction `{ p_i : e_i } -> prod_i p_i^(e_i)` over any `Num a` `Box BoxInt a`.
public export
productBox : Num a => Box BoxInt a -> a
productBox = foldBox (\p, e, acc => if e > 0 then acc * powNatNum p (boxToNat e) else acc) (fromInteger 1)

||| Symmetric unit-step stencil `sum_{a in axes} ([+stepFn a] + [-stepFn a])` over any `GroupCoord k`.
public export
unitStencilBox : GroupCoord k => MultisetWeight c => (a -> k) -> Box d a -> Box c k
unitStencilBox stepFn =
  supportBox . foldMapBox (\axKey, _ =>
    let d = stepFn axKey
    in singletonBox d (MkBoxInt 1) <+> singletonBox (coordSub origin d) (MkBoxInt 1))

------------------------------------------------------------------------
-- CONSTRUCTIVIST CANONICAL AVL/ZERO-PRUNING RECOGNIZER (`recognition-rule.md`)
------------------------------------------------------------------------

||| Single-pass canonical invariant checker over `Box v k`:
||| Validates zero-pruning, cached height, AVL balance, strict BST key order, and `entryOk k w`.
public export
checkBoxEntryBoundsBy : ZeroGroup v => Ord k => (k -> v -> Bool) -> Box v k -> Maybe (Maybe (k, k))
checkBoxEntryBoundsBy _ BoxLeaf = Just Nothing
checkBoxEntryBoundsBy entryOk (BoxNode h l k w r) =
  if isZero w || not (entryOk k w) then Nothing
  else
    let hl = boxHeight l
        hr = boxHeight r
        expectedH = S (if hl >= hr then hl else hr)
    in if h /= expectedH || hl > hr + 1 || hr > hl + 1 then Nothing
       else case (checkBoxEntryBoundsBy entryOk l, checkBoxEntryBoundsBy entryOk r) of
              (Just optL, Just optR) =>
                let leftOk  = case optL of Nothing => True; Just (_, lMax) => lMax < k
                    rightOk = case optR of Nothing => True; Just (rMin, _) => k < rMin
                in if leftOk && rightOk
                     then Just (Just (maybe k fst optL, maybe k snd optR))
                     else Nothing
              _ => Nothing

||| Total boolean-to-`Dec` witness lift with zero runtime overhead.
public export
decideBoolTrue : (cond : Bool) -> Dec (cond = True)
decideBoolTrue True  = Yes Refl
decideBoolTrue False = No (\case Refl impossible)

||| Polymorphic Sterling `Dec` recognizer lifting any total `Bool` predicate `pred`
||| into a runtime-decidable dependent witness `Dec (pred x = True)`.
public export
recognizeBy : {0 a : Type} -> (pred : a -> Bool) -> (x : a) -> Dec (pred x = True)
recognizeBy pred x = decideBoolTrue (pred x)

||| Polymorphic smart constructor packing a verified candidate `x` into `Subset`
||| with an erased `QTT 0` proof `0 snd : pred fst = True`.
public export
toSubsetBy : {0 a : Type} -> (pred : a -> Bool) -> (x : a) -> Maybe (Subset a (\v => pred v = True))
toSubsetBy pred x =
  case recognizeBy pred x of
    Yes prf => Just (Element x prf)
    No _    => Nothing

||| Sterling recognition predicate certifying canonical AVL height, balance,
||| strict BST key ordering, zero-pruning, and key predicate `keyOk` on `Box v k`.
public export
isCanonicalBoxBy : ZeroGroup v => Ord k => (k -> Bool) -> Box v k -> Bool
isCanonicalBoxBy keyOk m = isJust (checkBoxEntryBoundsBy (\k, _ => keyOk k) m)

||| Sterling recognition predicate certifying canonical AVL invariants and zero-pruning on `Box v k`.
public export
isCanonicalBox : ZeroGroup v => Ord k => Box v k -> Bool
isCanonicalBox = isCanonicalBoxBy (\_ => True)

||| Splits a signed `Box v k` into disjoint positive (`M_+`) and negative (`M_-`) channels
||| in O(N) time with zero key comparisons, preserving canonical AVL balance.
public export
splitBoxChannels : ZeroGroup v => Box v k -> (Box v k, Box v k)
splitBoxChannels BoxLeaf             = (BoxLeaf, BoxLeaf)
splitBoxChannels (BoxNode _ l key w r) = mergeSplitChannels key w (splitBoxChannels l) (splitBoxChannels r)
  where
    mergeSplitChannels : k -> v -> (Box v k, Box v k) -> (Box v k, Box v k) -> (Box v k, Box v k)
    mergeSplitChannels k1 w1 (lp, ln) (rp, rn) =
      case compare w1 zeroWeight of
        GT => (joinBox lp k1 w1 rp, join2Box ln rn)
        LT => (join2Box lp rp, joinBox ln k1 (negWeight w1) rn)
        EQ => (join2Box lp rp, join2Box ln rn)


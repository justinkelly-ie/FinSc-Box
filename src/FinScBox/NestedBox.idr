module FinScBox.NestedBox

import Data.Nat
import public FinScBox.Box

%default total

------------------------------------------------------------------------
-- PARENT-CHILD NESTED BOX ALGEBRA (`Box (Box v b) a`)
------------------------------------------------------------------------

||| to the inner box `scaleBox (u[a]) w` (pruning zero rows in O(|u| |w|)).
public export
tensorNested : Ord b => MultisetAlgebra c v => Box c a -> Box v b -> Box (Box v b) a
tensorNested BoxLeaf _ = BoxLeaf
tensorNested _ BoxLeaf = BoxLeaf
tensorNested u w       = mapPruneBox (\alpha => scaleBox alpha w) u

public export
Ord b => MultisetAlgebra c v => MultisetOuter (Box c a) (Box v b) (Box (Box v b) a) where
  (><) = tensorNested



||| Two-level lookup returning `zeroWeight` if either parent `r` or child `c` is absent.
public export
lookupNestedBox : Ord a => Ord b => ZeroGroup v => a -> b -> Box (Box v b) a -> v
lookupNestedBox r c m = lookupBox c (lookupBox r m)

||| Two-level zero-pruning overwrite updating `m[r][c] := w` and removing empty rows automatically.
public export
setNestedBox : Ord a => Ord b => ZeroGroup v => a -> b -> v -> Box (Box v b) a -> Box (Box v b) a
setNestedBox r c w m = setBox r (setBox c w (lookupBox r m)) m

||| Two-level zero-pruning accumulation adding `w` onto `m[r][c]`.
public export
addAtNestedBox : Ord a => Ord b => ZeroGroup v => a -> b -> v -> Box (Box v b) a -> Box (Box v b) a
addAtNestedBox r c w m = addAtKeyBox r (singletonBox c w) m

||| Zero-pruned single-entry nested `Box (Box v b) a`.
public export
singletonNestedBox : Ord a => Ord b => ZeroGroup v => a -> b -> v -> Box (Box v b) a
singletonNestedBox r c w = singletonBox r (singletonBox c w)

||| Builds a nested `Box (Box v b) a` from `(row, col, weight)` triples, accumulating duplicates.
public export
fromListNestedBox : Ord a => Ord b => ZeroGroup v => List (a, b, v) -> Box (Box v b) a
fromListNestedBox = foldl (\acc, (r, c, w) => addAtNestedBox r c w acc) BoxLeaf

||| Total count of active non-zero leaf entries in a nested `Box (Box v b) a`.
public export
nestedNodeCount : ZeroGroup v => Box (Box v b) a -> Nat
nestedNodeCount = foldBox (\_, row, acc => acc + boxNonZeroCount row) 0

||| In-order two-level fold over all active `(row, col, payload)` triples.
public export
foldNestedBox : (a -> b -> v -> acc -> acc) -> acc -> Box (Box v b) a -> acc
foldNestedBox f acc = foldBox (\r, row, a1 => foldBox (\c, w, a2 => f r c w a2) a1 row) acc

||| Monoidal fold over all active `(row, col, payload)` triples of a nested `Box`.
public export
foldMapNestedBox : Monoid m => (a -> b -> v -> m) -> Box (Box v b) a -> m
foldMapNestedBox f = foldMapBox (\r, row => foldMapBox (f r) row)

||| Universal predicate over all active `(row, col, payload)` entries.
public export
allNestedBox : (a -> b -> v -> Bool) -> Box (Box v b) a -> Bool
allNestedBox p = allBox (\r, row => allBox (p r) row)

||| Retains `(r, c)` entries of a nested `Box (Box v b) a` whose coordinates are active in `mask`.
public export
maskByNestedBox : Ord a => Ord b => ZeroGroup v => ZeroGroup u =>
                  Box (Box v b) a -> Box (Box u b) a -> Box (Box v b) a
maskByNestedBox BoxLeaf _ = BoxLeaf
maskByNestedBox _ BoxLeaf = BoxLeaf
maskByNestedBox t@(BoxNode ht _ _ _ _) mask@(BoxNode hm _ _ _ _) =
  if ht <= hm
    then mapPruneWithKeyBox (\r, row => maskByBox row (lookupBox r mask)) t
    else mapPruneWithKeyBox (\r, mRow => maskByBox (lookupBox r t) mRow) mask

||| Right linear action `(M v)_r = dotBox M[r] v` over any `MultisetAlgebra c u` column space.
public export
actNestedR : Ord b => MultisetAlgebra c u => Box (Box u b) a -> Box u b -> Box c a
actNestedR _ BoxLeaf = BoxLeaf
actNestedR m v       = mapPruneBox (\row => dotBox row v) m

||| Right ring-matrix action `(M v)_r = sum_b M[r][b] * v[b]` over any `(ZeroGroup r, Num r)`.
public export
actRingNestedR : Ord b => ZeroGroup r => Num r => Box (Box r b) a -> Box r b -> Box r a
actRingNestedR _ BoxLeaf = BoxLeaf
actRingNestedR m v       = mapPruneBox (\row => dotRingBox row v) m

||| Right scalar-matrix action `(M v)_r = sum_b scaleM (M[r][b]) v[b]` on any `MultisetAlgebra c v` module vector.
public export
actModuleNestedR : Ord b => MultisetAlgebra c v => Box (Box c b) a -> Box v b -> Box v a
actModuleNestedR _ BoxLeaf = BoxLeaf
actModuleNestedR m v =
  mapPruneBox (\rowM =>
    foldBox (\k, cW, acc => addWeight acc (scaleM cW (lookupBox k v))) zeroWeight rowM)
    m

||| Right index contraction summing out child keys `b` (`Box (Box v b) a -> Box v a`).
public export
contractRNested : ZeroGroup v => Box (Box v b) a -> Box v a
contractRNested = mapPruneBox totalMassBox

||| Left index contraction summing out parent keys `a` (`Box (Box v b) a -> Box v b`).
public export
contractLNested : Ord b => ZeroGroup v => Box (Box v b) a -> Box v b
contractLNested = foldBox (\_, row, acc => unionBox acc row) BoxLeaf

||| Swaps parent `a` and child `b` indices (`Box (Box v b) a -> Box (Box v a) b`).
public export
transposeNested : Ord a => Ord b => ZeroGroup v => Box (Box v b) a -> Box (Box v a) b
transposeNested = foldNestedBox (\r, c, w, acc => addAtNestedBox c r w acc) BoxLeaf

||| Non-commutative matrix composition via parent-child nesting (`[a][b] * [b][d] -> [a][d]`).
public export
composeNested : Ord b => Ord d => MultisetAlgebra c v =>
                Box (Box c b) a -> Box (Box v d) b -> Box (Box v d) a
composeNested BoxLeaf _ = BoxLeaf
composeNested _ BoxLeaf = BoxLeaf
composeNested m n =
  mapPruneBox (\rowM =>
    foldBox (\k, w, acc =>
               case lookupBox k n of
                 BoxLeaf => acc
                 rowN@(BoxNode hr _ _ _ _) =>
                   case acc of
                     BoxLeaf => scaleBox w rowN
                     _       => if hr <= 3
                                  then foldBox (\c, w2, rowAcc => addAtKeyBox c (scaleM w w2) rowAcc) acc rowN
                                  else unionBox acc (scaleBox w rowN))
            BoxLeaf rowM)
    m

||| Matrix composition over any ring `r` (`Num r`, `ZeroGroup r`), including multivariate polynomial rings `Box BoxInt (Space n)`.
public export
composeRingNested : Ord b => Ord d => ZeroGroup r => Num r =>
                    Box (Box r b) a -> Box (Box r d) b -> Box (Box r d) a
composeRingNested BoxLeaf _ = BoxLeaf
composeRingNested _ BoxLeaf = BoxLeaf
composeRingNested m n =
  mapPruneBox (\rowM =>
    foldBox (\k, w, acc => unionBox acc (mapPruneBox (w *) (lookupBox k n)))
            BoxLeaf rowM)
    m

||| Extracts the coincidence diagonal `m[k][k]` into `Box v k` in a single pass.
public export
diagNested : Ord k => ZeroGroup v => Box (Box v k) k -> Box v k
diagNested = mapPruneWithKeyBox (\k, row => lookupBox k row)

||| Embeds a 1D `Box v k` onto the coincidence diagonal of `Box (Box v k) k`.
public export
diagEmbedNested : Ord k => ZeroGroup v => Box v k -> Box (Box v k) k
diagEmbedNested = mapPruneWithKeyBox (\k, w => singletonBox k w)

||| Strips the coincidence diagonal `(k, k)` from `Box (Box v k) k` in a single pass.
public export
offDiagNested : Ord k => ZeroGroup v => Box (Box v k) k -> Box (Box v k) k
offDiagNested = mapPruneWithKeyBox (\k, row => deleteBox k row)

||| Single-pass AVL-split partition of `Box (Box v k) k` into `(M_diag, M_off)`.
public export
partitionDiagOffNested : Ord k => ZeroGroup v => Box (Box v k) k -> (Box (Box v k) k, Box (Box v k) k)
partitionDiagOffNested BoxLeaf = (BoxLeaf, BoxLeaf)
partitionDiagOffNested (BoxNode _ l k row r) =
  let (ld, lo)       = partitionDiagOffNested l
      (rd, ro)       = partitionDiagOffNested r
      (rl, optW, rr) = splitBox k row
      offRow         = join2Box rl rr
      diagTree       = case optW of
                         Nothing => join2Box ld rd
                         Just w  => if isZero w then join2Box ld rd else joinBox ld k (singletonBox k w) rd
      offTree        = if isZero offRow then join2Box lo ro else joinBox lo k offRow ro
  in (diagTree, offTree)

||| Identity nested box supported on the non-zero keys of `dom` in O(N).
public export
idNestedOn : {0 u : Type} -> Ord k => ZeroGroup u => MultisetWeight c => Box u k -> Box (Box c k) k
idNestedOn = diagEmbedNested . supportBox

||| Ring-valued identity nested box supported on the non-zero keys of `dom` over any `(ZeroGroup r, Num r)`.
public export
ringIdNestedOn : {0 u : Type} -> Ord k => ZeroGroup u => ZeroGroup r => Num r => Box u k -> Box (Box r k) k
ringIdNestedOn = mapPruneWithKeyBox (\k, _ => singletonBox k (fromInteger 1))

||| Trace of a square nested `Box (Box v k) k`: sums diagonal payloads `m[k][k]`.
public export
traceNested : Ord k => ZeroGroup v => Box (Box v k) k -> v
traceNested = foldBox (\k, row, acc => addWeight acc (lookupBox k row)) zeroWeight

||| Generalized parent-child Kronecker pairing combining outer and inner coordinates.
public export
pairNestedWith : Ord a3 => Ord b3 => MultisetWeight c =>
                 (a1 -> a2 -> a3) -> (b1 -> b2 -> b3) ->
                 Box (Box c b1) a1 -> Box (Box c b2) a2 -> Box (Box c b3) a3
pairNestedWith _ _ BoxLeaf _ = BoxLeaf
pairNestedWith _ _ _ BoxLeaf = BoxLeaf
pairNestedWith fa fb m1 m2 =
  foldBox (\r1, row1, acc =>
             foldBox (\r2, row2, acc2 =>
                        let blk = pairBoxWith fb row1 row2
                        in if isZero blk then acc2 else addAtKeyBox (fa r1 r2) blk acc2)
                     acc m2)
          BoxLeaf m1

||| Kronecker tensor product `[a1][b1] (x) [a2][b2] -> [(a1, a2)][(b1, b2)]`.
public export
kroneckerNested : Ord a1 => Ord a2 => Ord b1 => Ord b2 => MultisetWeight c =>
                  Box (Box c b1) a1 -> Box (Box c b2) a2 -> Box (Box c (b1, b2)) (a1, a2)
kroneckerNested = pairNestedWith (,) (,)

||| Nested matrix commutator `[A, B] = A * B - B * A`.
public export
commutatorNested : Ord k => MultisetAlgebra c c => Box (Box c k) k -> Box (Box c k) k -> Box (Box c k) k
commutatorNested a b = subBox (composeNested a b) (composeNested b a)

||| Ring-valued nested matrix commutator `[A, B] = A * B - B * A` over any `(ZeroGroup r, Num r)`.
public export
commutatorRingNested : Ord k => ZeroGroup r => Num r => Box (Box r k) k -> Box (Box r k) k -> Box (Box r k) k
commutatorRingNested a b = subBox (composeRingNested a b) (composeRingNested b a)

||| Nested matrix anticommutator `{A, B} = A * B + B * A`.
public export
anticommuteNested : Ord k => MultisetAlgebra c c => Box (Box c k) k -> Box (Box c k) k -> Box (Box c k) k
anticommuteNested a b = unionBox (composeNested a b) (composeNested b a)

||| Ordered `composeNested` product `linkAt (path 0) (path 1) * ... * linkAt (path m) (path (S m))`
||| along a `(S m)`-step discrete path `path : Fin (S (S m)) -> k`.
public export
composePathNested : {m : Nat} -> Ord a => MultisetAlgebra c c =>
                    (k -> k -> Box (Box c a) a) ->
                    (Fin (S (S m)) -> k) ->
                    Box (Box c a) a
composePathNested {m = Z}   linkAt path = linkAt (path FZ) (path (FS FZ))
composePathNested {m = S r} linkAt path =
  composeNested (linkAt (path FZ) (path (FS FZ)))
                (composePathNested {m = r} linkAt (\i => path (FS i)))

||| Translates both parent and child keys by every `(d, w)` offset in `stencil` (`O(N)` when order-preserving).
public export
shiftConvolveNested : Ord k => MonoidCoord k => MultisetAlgebra c v =>
                      Box (Box v k) k -> Box c k -> Box (Box v k) k
shiftConvolveNested BoxLeaf _ = BoxLeaf
shiftConvolveNested _ BoxLeaf = BoxLeaf
shiftConvolveNested m stencil =
  foldBox (\d, w, acc =>
             if isZero w then acc
             else unionBox acc (shiftKeys d (mapPruneBox (\row => shiftKeys d (scaleBox w row)) m)))
          BoxLeaf stencil
  where
    mapKeyMono : {0 u : Type} -> (k -> k) -> Box u k -> Box u k
    mapKeyMono _ BoxLeaf = BoxLeaf
    mapKeyMono f (BoxNode h l k1 x r) = BoxNode h (mapKeyMono f l) (f k1) x (mapKeyMono f r)

    shiftKeys : {0 u : Type} -> ZeroGroup u => k -> Box u k -> Box u k
    shiftKeys _ BoxLeaf = BoxLeaf
    shiftKeys d b =
      if d == origin then b
      else if isOrderPreserving {k}
        then mapKeyMono (\k1 => combine k1 d) b
        else mapBox (\k1 => combine k1 d) b

||| Filters a nested `Box (Box v b) a` by `(rowKey, colKey)` predicate in O(N).
public export
filterNestedBox : Ord b => ZeroGroup v => (a -> b -> Bool) -> Box (Box v b) a -> Box (Box v b) a
filterNestedBox pred = mapPruneWithKeyBox (\r, row => filterBox (pred r) row)

||| Applies `f` pointwise to every inner leaf of a nested `Box (Box v b) a` with zero pruning.
public export
mapPruneNestedBox : Ord b => ZeroGroup v => (v -> v) -> Box (Box v b) a -> Box (Box v b) a
mapPruneNestedBox f = mapPruneBox (mapPruneBox f)

||| Applies `mulDivPruneBox` pointwise to every inner row of a nested `Box (Box BoxInt b) a`.
public export
mulDivPruneNested : Ord b => (num, den, minCut : BoxInt) -> Box (Box BoxInt b) a -> Box (Box BoxInt b) a
mulDivPruneNested num den minCut = mapPruneBox (mulDivPruneBox num den minCut)

||| Divides and prunes magnitudes below `minCut` across a nested `Box (Box BoxInt b) a`.
public export
scaleDivPruneNested : Ord b => (den, minCut : BoxInt) -> Box (Box BoxInt b) a -> Box (Box BoxInt b) a
scaleDivPruneNested = mulDivPruneNested 1

public export
detRowsCols : Ord k => ZeroGroup v => Num v => Neg v =>
              Nat -> Box MultisetBit k -> Box MultisetBit k -> Box (Box v k) k -> v
detRowsCols Z _ _ _ = fromInteger 0
detRowsCols (S rem) rows cols mat =
  case extractMinBox rows of
    Nothing         => fromInteger 1
    Just (r, _, rs) =>
      case lookupBox r mat of
        BoxLeaf => fromInteger 0
        rowR    =>
          snd $ foldBox
            (\c, cw, (neg, acc) =>
               if isZero cw then (neg, acc)
               else
                 let nextNeg = not neg
                     w       = lookupBox c rowR
                 in if isZero w
                      then (nextNeg, acc)
                      else
                        let subCols = setBox c EmptyBit cols
                            term    = w * detRowsCols rem rs subCols mat
                        in (nextNeg, if neg then acc - term else acc + term))
            (False, fromInteger 0)
            cols

||| Determinant of a finite square submatrix nested `Box (Box v k) k` over support `keys : Box MultisetBit k`
||| (zero-skipping Laplace minor peeling across arbitrary ring payloads `v`).
public export
detOn : Ord k => ZeroGroup v => Num v => Neg v => Box MultisetBit k -> Box (Box v k) k -> v
detOn keys = detRowsCols (S (boxNonZeroCount keys)) keys keys

||| Determinant of an `n x n` nested `Box (Box v (Fin n)) (Fin n)`.
public export
det : {n : Nat} -> ZeroGroup v => Num v => Neg v => Box (Box v (Fin n)) (Fin n) -> v
det {n} = detOn (finSupportBox n)

||| Sets edge `(u, v) := w` and mirrored `(v, u) := mirror w` (diagonal `(u, u)` set once).
public export
setMirroredEdge : Ord k => ZeroGroup v => (v -> v) -> k -> k -> v -> Box (Box v k) k -> Box (Box v k) k
setMirroredEdge mirror u v w m =
  if u == v then setNestedBox u u w m else setNestedBox v u (mirror w) (setNestedBox u v w m)

||| Accumulates edge `(u, v) += w` and mirrored `(v, u) += mirror w` (diagonal `(u, u)` accumulated once).
public export
addAtMirroredEdge : Ord k => ZeroGroup v => (v -> v) -> k -> k -> v -> Box (Box v k) k -> Box (Box v k) k
addAtMirroredEdge mirror u v w m =
  if u == v then addAtNestedBox u u w m else addAtNestedBox v u (mirror w) (addAtNestedBox u v w m)

||| Builds a mirrored nested `Box (Box v k) k` from `(u, v, w)` entries using `mirror` on `(v, u)`.
public export
fromListMirroredNested : Ord k => ZeroGroup v => (v -> v) -> List (k, k, v) -> Box (Box v k) k
fromListMirroredNested mirror = foldl (\acc, (u, v, w) => addAtMirroredEdge mirror u v w acc) BoxLeaf

||| Coordinate-free 2-key planar nested-`Box` basis `{I_2, D_2, S_2, J_2}` over any `Ord k`.
public export
twoKeyId, twoKeyDiag, twoKeySwap, twoKeySkew : Ord k => k -> k -> Box (Box BoxInt k) k
twoKeyId   k0 k1 = singletonNestedBox k0 k0 (MkBoxInt 1) <+> singletonNestedBox k1 k1 (MkBoxInt 1)
twoKeyDiag k0 k1 = singletonNestedBox k0 k0 (MkBoxInt 1) <+> singletonNestedBox k1 k1 (MkBoxInt (-1))
twoKeySwap k0 k1 = setMirroredEdge id        k0 k1 (MkBoxInt 1)    BoxLeaf
twoKeySkew k0 k1 = setMirroredEdge negWeight k0 k1 (MkBoxInt (-1)) BoxLeaf

||| Exact half-commutator `tdiv2Box ([A, B])` over any nested `Box (Box BoxInt k) k`.
public export
halfCommutatorNested : Ord k => Box (Box BoxInt k) k -> Box (Box BoxInt k) k -> Box (Box BoxInt k) k
halfCommutatorNested a b = mapPruneNestedBox tdiv2Box (commutatorNested a b)

||| Coupled 2-key Kronecker identity `(I_2 (x) I_2)` over any key pairing `pairK : k1 -> k1 -> k2`.
public export
coupledTwoKeyId : Ord k1 => Ord k2 => (k1 -> k1 -> k2) -> k1 -> k1 -> Box (Box BoxInt k2) k2
coupledTwoKeyId pairK k0 k1 =
  let i2 = twoKeyId k0 k1
  in pairNestedWith pairK pairK i2 i2

||| Primary dipole-coupled antisymmetric generator `(-J_2) (x) dLink` over `pairK`.
public export
coupledDipoleGen :
  Ord k1 => Ord k2 =>
  (k1 -> k1 -> k2) -> k1 -> k1 ->
  Box (Box BoxInt k1) k1 ->
  Box (Box BoxInt k2) k2
coupledDipoleGen pairK k0 k1 dLink =
  pairNestedWith pairK pairK (negM (twoKeySkew k0 k1)) dLink

||| Dual dipole-flux coupled antisymmetric generator `(dLink * dLink) (x) jLink` over `pairK`.
public export
coupledFluxGen :
  Ord k1 => Ord k2 =>
  (k1 -> k1 -> k2) ->
  Box (Box BoxInt k1) k1 ->
  Box (Box BoxInt k1) k1 ->
  Box (Box BoxInt k2) k2
coupledFluxGen pairK dLink jLink =
  pairNestedWith pairK pairK (composeNested dLink dLink) jLink

||| Decides whether `m == transposeNested m`.
public export
isSymNested : Ord k => ZeroGroup v => Box (Box v k) k -> Bool
isSymNested m = m == transposeNested m

||| Decides whether `m == negateBox (transposeNested m)`.
public export
isAntisymNested : Ord k => ZeroGroup v => Box (Box v k) k -> Bool
isAntisymNested m = m == negateBox (transposeNested m)

||| Recursive canonical AVL + zero-pruning recognizer for nested `Box (Box v b) a`.
public export
isCanonicalNestedBox : Ord a => Ord b => ZeroGroup v => Box (Box v b) a -> Bool
isCanonicalNestedBox = isJust . checkBoxEntryBoundsBy (\_, row => isCanonicalBox row)


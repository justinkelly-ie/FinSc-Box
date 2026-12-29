module FinScBox.Views

import Data.Nat
import FinScBox.BoxInt
import FinScBox.Interfaces
import FinScBox.Box
import FinScBox.RecBox

%default total

------------------------------------------------------------------------
-- 1. ANTI-BOX VIEW (BLACK +1 / RED -1 QUANTUM STEPPING)
------------------------------------------------------------------------

||| View exposing Wildberger's Black (`+1`) and Red (`-1`) box quanta
||| one single unit at a time directly over `RecBox c`.
public export
data AntiBoxView : (c : Type) -> Type where
  EmptyVacuum : AntiBoxView c
  PopBlackBox : (term : RecBox c) -> (rest : RecBox c) -> AntiBoxView c
  PopRedBox   : (term : RecBox c) -> (rest : RecBox c) -> AntiBoxView c

public export
MultisetWeight c => Eq (AntiBoxView c) where
  EmptyVacuum        == EmptyVacuum        = True
  (PopBlackBox t1 r1) == (PopBlackBox t2 r2) = t1 == t2 && r1 == r2
  (PopRedBox   t1 r1) == (PopRedBox   t2 r2) = t1 == t2 && r1 == r2
  _                  == _                  = False

public export
Show c => Show (AntiBoxView c) where
  show EmptyVacuum       = "EmptyVacuum"
  show (PopBlackBox t r) = "PopBlackBox(" ++ show t ++ ", " ++ show r ++ ")"
  show (PopRedBox   t r) = "PopRedBox(" ++ show t ++ ", " ++ show r ++ ")"

public export
antiBoxLoop : MultisetWeight c => Nat -> RecBox c -> AntiBoxView c
antiBoxLoop Z _ = EmptyVacuum
antiBoxLoop (S rem) (MkRecBox BoxLeaf) = EmptyVacuum
antiBoxLoop (S rem) (MkRecBox tree@(BoxNode _ _ _ _ _)) =
  case extractMinBox tree of
    Nothing => EmptyVacuum
    Just (term, weight, tailTree) =>
      case peelQuantum weight of
        Nothing => antiBoxLoop rem (MkRecBox tailTree)
        Just (Left remW) =>
          let restBox = if isZero remW then tailTree else setBox term remW tailTree
          in PopBlackBox term (MkRecBox restBox)
        Just (Right remW) =>
          let restBox = if isZero remW then tailTree else setBox term remW tailTree
          in PopRedBox term (MkRecBox restBox)

||| Total covering function peeling one `+1` Black or `-1` Red quantum from the minimum key.
public export
viewAsAntiBox : MultisetWeight c => RecBox c -> AntiBoxView c
viewAsAntiBox m@(MkRecBox tree) = antiBoxLoop (S (boxNodeCount tree)) m

------------------------------------------------------------------------
-- 2. DUAL-CHANNEL VIEW (DISJOINT POSITIVE & NEGATIVE CHANNELS)
------------------------------------------------------------------------

||| Splits a signed `RecBox c` into two disjoint positive-magnitude channels (`PosBit`, `NegBit`).
||| Inherits `Eq`, `Ord`, `Show`, `Semigroup`, `Monoid`, `ZeroGroup`, and `MultisetAlgebra c`.
public export
DualChannelView : (c : Type) -> Type
DualChannelView c = Box (RecBox c) SignedBit

public export
posChannel, negChannel : MultisetWeight c => DualChannelView c -> RecBox c
posChannel = lookupBox PosBit
negChannel = lookupBox NegBit

public export
disjointDualSupports : MultisetWeight c => DualChannelView c -> Bool
disjointDualSupports d =
  let MkRecBox p = posChannel d
      MkRecBox n = negChannel d
  in disjointBox p n

||| Sterling recognition predicate verifying canonical AVL trees, absent `ZeroBit`, and disjoint `(+/-)` supports.
public export
isCanonicalDualChannels : MultisetWeight c => DualChannelView c -> Bool
isCanonicalDualChannels d =
  isJust (checkBoxEntryBoundsBy (\_, v => isCanonicalRecBox v) d) &&
  isEmptyRecBox (lookupBox ZeroBit d) &&
  disjointDualSupports d

||| Projects a signed multiset into `(PosBit -> M_+, NegBit -> M_-)` using `splitBoxChannels`.
public export
splitChannels : MultisetWeight c => RecBox c -> DualChannelView c
splitChannels (MkRecBox box) =
  let (pBox, nBox) = splitBoxChannels box
  in setBox PosBit (MkRecBox pBox) (singletonBox NegBit (MkRecBox nBox))

||| Recombines `(M_+, M_-)` via `subM`, annihilating any overlapping keys.
public export
interactChannels : MultisetWeight c => DualChannelView c -> RecBox c
interactChannels d = subM (posChannel d) (negChannel d)

------------------------------------------------------------------------
-- 3. STREAMING QUANTUM-PEELING WORK REDUCTIONS
------------------------------------------------------------------------

||| Streaming quantum-peeling work summary keyed over `Fin 3` (`0 = steps`, `1 = annih`, `2 = resL1`).
public export
StreamWorkReport : Type
StreamWorkReport = Box BoxInt (Fin 3)

public export
swWorkSteps, swAnnihilations, swResidualL1 : StreamWorkReport -> Nat
swWorkSteps     = boxToNat . lookupBox FZ
swAnnihilations = boxToNat . lookupBox (FS FZ)
swResidualL1    = boxToNat . lookupBox (FS (FS FZ))

public export
mkStreamWorkReport : (steps, annih, resL1 : Nat) -> StreamWorkReport
mkStreamWorkReport s a l = fromSeqBox {n = 3} [cast s, cast a, cast l]

||| Exact `O(tree-size)` structural peel-step counter over `RecBox c`.
public export
fastPeelWorkLoop : MultisetWeight c => Nat -> RecBox c -> Nat
fastPeelWorkLoop Z _ = 0
fastPeelWorkLoop _ (MkRecBox BoxLeaf) = 0
fastPeelWorkLoop (S dFuel) (MkRecBox b) =
  foldBox (\k, w, acc => acc + weightMagnitude w * S (fastPeelWorkLoop dFuel k)) 0 b

||| Computes the exact nested peel-work step count of any `RecBox c` in `O(nodes)`.
public export
fastPeelWorkRecBox : MultisetWeight c => RecBox c -> Nat
fastPeelWorkRecBox m = fastPeelWorkLoop (recBoxDepth m) m

||| Evaluates streaming quantum-peeling work on any `MultisetWeight c => RecBox c` in `O(nodes)`.
||| Empty vacuum `[]` requires strictly `0` work steps.
public export
streamPeelWorkRecBox : MultisetWeight c => RecBox c -> StreamWorkReport
streamPeelWorkRecBox (MkRecBox BoxLeaf) = BoxLeaf
streamPeelWorkRecBox m                  = mkStreamWorkReport (fastPeelWorkRecBox m) 0 (totalL1RecBox m)

||| Merges two `RecBox c` operands via `unionRecBox`, recording
||| total peeling work steps and annihilated Black/Red pairs (`[+1, -1] = []`).
public export
streamMergeWorkRecBox : MultisetWeight c =>
                       RecBox c ->
                       RecBox c ->
                       (RecBox c, StreamWorkReport)
streamMergeWorkRecBox a b =
  let rSum   = streamPeelWorkRecBox a <+> streamPeelWorkRecBox b
      merged = unionRecBox a b
      resM   = totalL1RecBox merged
      rawL1  = swResidualL1 rSum
      annih  = half (minus rawL1 resM)
  in (merged, setBox (FS FZ) (cast annih) (setBox (FS (FS FZ)) (cast resM) rSum))

------------------------------------------------------------------------
-- 4. LINEAR NON-PERTURBING OBSERVATION VIEW (`PureObservation`)
------------------------------------------------------------------------

||| Compile-time non-interference witness for read-only inspection of a linear value `1 uIn`:
||| returns `1 uOut`, unrestricted projection `val : out`, and erased `0 same : uOut = uIn`.
public export
data PureObservation : {0 a : Type} -> (0 uIn : a) -> (out : Type) -> Type where
  MkPureObs : (1 uOut : a) -> (val : out) -> (0 same : uOut = uIn) -> PureObservation uIn out

||| Evaluates a pure read-only projection `proj` on `uIn : a`, returning a linear `1 uOut` handle
||| alongside `0 same : uOut = uIn`.
public export
observePure : {0 a : Type} -> (a -> out) -> (uIn : a) -> PureObservation uIn out
observePure proj uIn = MkPureObs uIn (proj uIn) Refl

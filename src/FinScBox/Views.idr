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
antiBoxLoop : QuantumCarrier c => Nat -> RecBox c -> AntiBoxView c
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
viewAsAntiBox : QuantumCarrier c => RecBox c -> AntiBoxView c
viewAsAntiBox m@(MkRecBox tree) = antiBoxLoop (S (boxNodeCount tree)) m

------------------------------------------------------------------------
-- 2. DUAL-CHANNEL VIEW (DISJOINT POSITIVE & NEGATIVE CHANNELS)
------------------------------------------------------------------------

||| Splits a signed `RecBox c` into two disjoint positive-magnitude channels.
public export
record DualChannelView (c : Type) where
  constructor MkDualChannels
  posChannel : RecBox c
  negChannel : RecBox c

public export
MultisetWeight c => Eq (DualChannelView c) where
  a == b = a.posChannel == b.posChannel && a.negChannel == b.negChannel

public export
Show c => Show (DualChannelView c) where
  show d = "DualChannels(+=" ++ show d.posChannel ++ ", -=" ++ show d.negChannel ++ ")"

public export
disjointDualSupports : MultisetWeight c => DualChannelView c -> Bool
disjointDualSupports (MkDualChannels (MkRecBox p) (MkRecBox n)) = disjointBox p n

||| Sterling recognition predicate verifying canonical AVL trees and disjoint `(+/-)` supports.
public export
isCanonicalDualChannels : MultisetWeight c => DualChannelView c -> Bool
isCanonicalDualChannels d =
  isCanonicalRecBox d.posChannel && isCanonicalRecBox d.negChannel && disjointDualSupports d

||| Projects a signed multiset into `(M_+, M_-)` using `compare weight zeroWeight`.
public export
splitChannels : MultisetWeight c => RecBox c -> DualChannelView c
splitChannels (MkRecBox box) =
  let (pBox, nBox) = splitBoxChannels box
  in MkDualChannels (MkRecBox pBox) (MkRecBox nBox)

||| Recombines `(M_+, M_-)` via `subRecBox`, annihilating any overlapping keys.
public export
interactChannels : MultisetWeight c => DualChannelView c -> RecBox c
interactChannels (MkDualChannels posM negM) = subRecBox posM negM

------------------------------------------------------------------------
-- 3. STREAMING PEEL-WORK REDUCTIONS (`Time = Peeling Work`)
------------------------------------------------------------------------

||| Work executed by streaming quantum-by-quantum reduction over a multiset:
||| - `workSteps`     : Quantum-peeling steps (`PopBlackBox`/`PopRedBox` across nesting levels)
||| - `annihilations` : Paired opposite quanta cancelled (`[+1, -1] = []`)
||| - `residualL1`    : Remaining L1 magnitude after zero-pruning
public export
record StreamWorkReport where
  constructor MkStreamWorkReport
  workSteps     : Nat
  annihilations : Nat
  residualL1    : Nat

public export
Eq StreamWorkReport where
  a == b = a.workSteps == b.workSteps && a.annihilations == b.annihilations && a.residualL1 == b.residualL1

public export
Show StreamWorkReport where
  show w =
    "StreamWork(steps=" ++ show w.workSteps ++
    ", annih=" ++ show w.annihilations ++
    ", L1=" ++ show w.residualL1 ++ ")"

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
streamPeelWorkRecBox (MkRecBox BoxLeaf) = MkStreamWorkReport 0 0 0
streamPeelWorkRecBox m                 = MkStreamWorkReport (fastPeelWorkRecBox m) 0 (totalL1RecBox m)

||| Merges two `RecBox c` operands via `unionRecBox`, recording
||| total peeling work steps and annihilated Black/Red pairs (`[+1, -1] = []`).
public export
streamMergeWorkRecBox : MultisetWeight c =>
                       RecBox c ->
                       RecBox c ->
                       (RecBox c, StreamWorkReport)
streamMergeWorkRecBox a b =
  let rA     = streamPeelWorkRecBox a
      rB     = streamPeelWorkRecBox b
      merged = unionRecBox a b
      rM     = streamPeelWorkRecBox merged
      rawL1  = rA.residualL1 + rB.residualL1
      diff   = if rawL1 >= rM.residualL1 then minus rawL1 rM.residualL1 else 0
  in (merged, MkStreamWorkReport (rA.workSteps + rB.workSteps) (half diff) rM.residualL1)

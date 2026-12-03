module FinScBox.Lenses

import FinScBox.BoxInt
import FinScBox.Box
import FinScBox.HereditaryMSet
import FinScBox.BlackRedZoom

%default total

------------------------------------------------------------------------
-- EXTERNAL NON-PERTURBING OBSERVATION (`PureObservation` & `ExternalLens`)
------------------------------------------------------------------------

||| Compile-time non-interference witness for external observation of a linear state `1 uIn`:
||| returns the linear handle `1 uOut`, an unrestricted external projection `val : out`,
||| and an erased `QTT 0` identity proof `0 same : uOut = uIn` forbidding mutation.
public export
data PureObservation : {0 a : Type} -> (0 uIn : a) -> (out : Type) -> Type where
  MkPureObs : (1 uOut : a) -> (val : out) -> (0 same : uOut = uIn) -> PureObservation uIn out

||| Passive external lens supporting Space zoom (`zoomSpace`) and Time zoom (`zoomTime`)
||| without ever modifying the observed state.
public export
record ExternalLens (src : Type) (out : Type) where
  constructor MkExternalLens
  focus      : src -> PureMultiset
  spaceShift : PureMultiset
  timeShift  : PureMultiset
  project    : PureMultiset -> out

||| Evaluates an `ExternalLens` strictly on a passive focus projection (`src` untouched).
||| Short-circuits `zoomTime` and `zoomSpace` when shifts equal `emptyHMSet`.
public export
applyExternalLens : ExternalLens src out -> src -> out
applyExternalLens lens s =
  let focused  = lens.focus s
      tShifted = if isEmptyHMSet lens.timeShift then focused else zoomTime lens.timeShift focused
      sShifted = if isEmptyHMSet lens.spaceShift then tShifted else zoomSpace lens.spaceShift tShifted
  in lens.project sShifted

||| Identity-focus `PureMultiset` lens at `(spaceShift, timeShift)` with readout `proj`.
public export
zoomedPureLens : (spaceShift, timeShift : PureMultiset) -> (PureMultiset -> out) -> ExternalLens PureMultiset out
zoomedPureLens sShift tShift proj = MkExternalLens (\m => m) sShift tShift proj

||| Evaluates a passive `ExternalLens` on `uIn : a`, packaging the untouched value as a
||| linear `1 uOut : a` handle alongside a compile-time `QTT 0` non-perturbation witness `0 same : uOut = uIn`.
public export
observeLinearWith : {0 a : Type} -> ExternalLens a out -> (uIn : a) -> PureObservation uIn out
observeLinearWith lens uIn = MkPureObs uIn (applyExternalLens lens uIn) Refl

||| Translates an `ExternalLens` in observer `(spaceShift, timeShift)` coordinates via `addHMSet` (`[+1, -1] = []`).
public export
shiftExternalLens : (dSpace, dTime : PureMultiset) -> ExternalLens src out -> ExternalLens src out
shiftExternalLens dSpace dTime lens =
  MkExternalLens lens.focus (addHMSet lens.spaceShift dSpace) (addHMSet lens.timeShift dTime) lens.project

||| Composes two pure focus/readout `ExternalLens` stages additively on observer `(spaceShift, timeShift)`
||| coordinates via `addHMSet` (`[+1, -1] = []`), keeping `focus = inner.focus` and `project = outer.project`.
public export
composeExternalLens : ExternalLens PureMultiset out -> ExternalLens src PureMultiset -> ExternalLens src out
composeExternalLens outer inner =
  MkExternalLens
    inner.focus
    (addHMSet inner.spaceShift outer.spaceShift)
    (addHMSet inner.timeShift outer.timeShift)
    outer.project

public export
0 prfExternalLensZeroShiftIsId :
  FinScBox.Lenses.applyExternalLens
    (FinScBox.Lenses.zoomedPureLens FinScBox.HereditaryMSet.emptyHMSet FinScBox.HereditaryMSet.emptyHMSet (\m => m))
    FinScBox.BlackRedZoom.sampleUnitPairMSet
  = FinScBox.BlackRedZoom.sampleUnitPairMSet
prfExternalLensZeroShiftIsId = Refl

public export
0 prfExternalLensSpaceZoomMatches :
  FinScBox.Lenses.applyExternalLens
    (FinScBox.Lenses.zoomedPureLens (blackShift 1) FinScBox.HereditaryMSet.emptyHMSet (\m => m))
    FinScBox.BlackRedZoom.sampleUnitPairMSet
  = zoomSpace (blackShift 1) FinScBox.BlackRedZoom.sampleUnitPairMSet
prfExternalLensSpaceZoomMatches = Refl

public export
0 prfExternalLensTimeZoomMatches :
  FinScBox.Lenses.applyExternalLens
    (FinScBox.Lenses.zoomedPureLens FinScBox.HereditaryMSet.emptyHMSet (blackShift 1) (\m => m))
    FinScBox.BlackRedZoom.sampleUnitPairMSet
  = zoomTime (blackShift 1) FinScBox.BlackRedZoom.sampleUnitPairMSet
prfExternalLensTimeZoomMatches = Refl

public export
0 prfComposeExternalLensCancels :
  FinScBox.Lenses.applyExternalLens
    (FinScBox.Lenses.composeExternalLens
      (FinScBox.Lenses.zoomedPureLens (redShift 1) (redShift 2) (\m => m))
      (FinScBox.Lenses.zoomedPureLens (blackShift 1) (blackShift 2) (\m => m)))
    FinScBox.BlackRedZoom.sampleUnitPairMSet
  = FinScBox.BlackRedZoom.sampleUnitPairMSet
prfComposeExternalLensCancels = Refl

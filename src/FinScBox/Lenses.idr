module FinScBox.Lenses

import FinScBox.BoxInt
import FinScBox.Box
import FinScBox.RecBox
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
  focus      : src -> RecBox BoxInt
  spaceShift : RecBox BoxInt
  timeShift  : RecBox BoxInt
  project    : (RecBox BoxInt) -> out

||| Evaluates an `ExternalLens` strictly on a passive focus projection (`src` untouched).
||| Short-circuits `zoomTime` and `zoomSpace` when shifts equal `emptyRecBox`.
public export
applyExternalLens : ExternalLens src out -> src -> out
applyExternalLens lens s =
  let focused  = lens.focus s
      tShifted = if isEmptyRecBox lens.timeShift then focused else zoomTime lens.timeShift focused
      sShifted = if isEmptyRecBox lens.spaceShift then tShifted else zoomSpace lens.spaceShift tShifted
  in lens.project sShifted

||| Identity-focus `(RecBox BoxInt)` lens at `(spaceShift, timeShift)` with readout `proj`.
public export
zoomedRecBoxLens : (spaceShift, timeShift : (RecBox BoxInt)) -> ((RecBox BoxInt) -> out) -> ExternalLens (RecBox BoxInt) out
zoomedRecBoxLens sShift tShift proj = MkExternalLens (\m => m) sShift tShift proj

||| Evaluates a passive `ExternalLens` on `uIn : a`, packaging the untouched value as a
||| linear `1 uOut : a` handle alongside a compile-time `QTT 0` non-perturbation witness `0 same : uOut = uIn`.
public export
observeLinearWith : {0 a : Type} -> ExternalLens a out -> (uIn : a) -> PureObservation uIn out
observeLinearWith lens uIn = MkPureObs uIn (applyExternalLens lens uIn) Refl

||| Composes two pure focus/readout `ExternalLens` stages additively on observer `(spaceShift, timeShift)`
||| coordinates via `unionRecBox` (`[+1, -1] = []`), keeping `focus = inner.focus` and `project = outer.project`.
public export
composeExternalLens : ExternalLens (RecBox BoxInt) out -> ExternalLens src (RecBox BoxInt) -> ExternalLens src out
composeExternalLens outer inner =
  MkExternalLens
    inner.focus
    (unionRecBox inner.spaceShift outer.spaceShift)
    (unionRecBox inner.timeShift outer.timeShift)
    outer.project

public export
0 prfExternalLensZeroShiftIsId :
  FinScBox.Lenses.applyExternalLens
    (FinScBox.Lenses.zoomedRecBoxLens FinScBox.RecBox.emptyRecBox FinScBox.RecBox.emptyRecBox (\m => m))
    FinScBox.BlackRedZoom.sampleUnitPairRecBox
  = FinScBox.BlackRedZoom.sampleUnitPairRecBox
prfExternalLensZeroShiftIsId = Refl

public export
0 prfExternalLensSpaceZoomMatches :
  FinScBox.Lenses.applyExternalLens
    (FinScBox.Lenses.zoomedRecBoxLens (blackShift 1) FinScBox.RecBox.emptyRecBox (\m => m))
    FinScBox.BlackRedZoom.sampleUnitPairRecBox
  = zoomSpace (blackShift 1) FinScBox.BlackRedZoom.sampleUnitPairRecBox
prfExternalLensSpaceZoomMatches = Refl

public export
0 prfExternalLensTimeZoomMatches :
  FinScBox.Lenses.applyExternalLens
    (FinScBox.Lenses.zoomedRecBoxLens FinScBox.RecBox.emptyRecBox (blackShift 1) (\m => m))
    FinScBox.BlackRedZoom.sampleUnitPairRecBox
  = zoomTime (blackShift 1) FinScBox.BlackRedZoom.sampleUnitPairRecBox
prfExternalLensTimeZoomMatches = Refl

public export
0 prfComposeExternalLensCancels :
  FinScBox.Lenses.applyExternalLens
    (FinScBox.Lenses.composeExternalLens
      (FinScBox.Lenses.zoomedRecBoxLens (redShift 1) (redShift 2) (\m => m))
      (FinScBox.Lenses.zoomedRecBoxLens (blackShift 1) (blackShift 2) (\m => m)))
    FinScBox.BlackRedZoom.sampleUnitPairRecBox
  = FinScBox.BlackRedZoom.sampleUnitPairRecBox
prfComposeExternalLensCancels = Refl

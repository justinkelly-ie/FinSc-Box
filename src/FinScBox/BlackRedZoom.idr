module FinScBox.BlackRedZoom

import Data.Nat
import FinScBox.BoxInt
import FinScBox.Interfaces
import FinScBox.Box
import public FinScBox.RecBox
import FinScBox.Views

%default total

--------------------------------------------------------------------------------
-- 1. BLACK / RED SHIFT MULTISETS (`[+1, -1] = []`)
--------------------------------------------------------------------------------

||| Constructs `n` Black (`+1`) shift quanta at the origin `[]`.
public export
blackShift : Nat -> RecBox BoxInt
blackShift n = scalarKeyRecBox (cast n)

||| Constructs `n` Red (`-1`) shift quanta at the origin `[]`.
public export
redShift : Nat -> RecBox BoxInt
redShift n = scalarKeyRecBox (- cast n)

--------------------------------------------------------------------------------
-- 2. MULTISET-NATIVE `zoomTime` (HORIZONTAL LAURENT SHIFT VIA `mulRecBox`)
--------------------------------------------------------------------------------

||| Horizontal scale/time shift via Laurent Cauchy multiplication (`alpha^shift * m`).
||| Adding `blackShift 1` and `redShift 1` yields `emptyRecBox = []`, so
||| `zoomTime (blackShift 1 + redShift 1) m == m` holds identically!
public export
zoomTime : MultisetWeight c => (shift : RecBox c) -> RecBox c -> RecBox c
zoomTime shift m = mulRecBox (wrapRecBox shift) m

--------------------------------------------------------------------------------
-- 3. MULTISET-NATIVE `zoomSpace` (VERTICAL NESTING / CONTRACTION VIA `foldBox`)
--------------------------------------------------------------------------------

||| Vertical hereditary space shift driven strictly by a Black/Red multiset `shift`:
||| Each `+1` Black quantum in `shift` wraps `m` one structural level deeper (`wrapRecBox`);
||| each `-1` Red quantum unwraps `m` one structural level coarser (`unwrapRecBox`).
public export
zoomSpace : (MultisetWeight c, MultisetWeight d) => (shift : RecBox c) -> RecBox d -> RecBox d
zoomSpace shift m0 =
  foldRecBox (\_, w, acc =>
               case compare w zeroWeight of
                 GT => iterateN (weightMagnitude w) wrapRecBox acc
                 LT => iterateN (weightMagnitude w) unwrapRecBox acc
                 EQ => acc)
            m0 shift

--------------------------------------------------------------------------------
-- 4. COMPILE-TIME QTT 0 ALGEBRAIC LAWS ON `zoomTime` & `zoomSpace`
--------------------------------------------------------------------------------

||| Canonical balanced unit pair `alpha^{+1} - alpha^{-1}` inside `(RecBox BoxInt)`.
public export
sampleUnitPairRecBox : RecBox BoxInt
sampleUnitPairRecBox = wrapRecBox (scalarKeyRecBox 1) - wrapRecBox (scalarKeyRecBox (-1))

public export
0 prfBlackRedAnnihilates :
  unionRecBox (FinScBox.BlackRedZoom.blackShift 1) (FinScBox.BlackRedZoom.redShift 1) =
  FinScBox.RecBox.emptyRecBox
prfBlackRedAnnihilates = Refl

public export
0 prfZoomTimeRoundTrip :
  (zoomTime (redShift 1) (zoomTime (blackShift 1) FinScBox.BlackRedZoom.sampleUnitPairRecBox)
   == FinScBox.BlackRedZoom.sampleUnitPairRecBox) = True
prfZoomTimeRoundTrip = Refl

public export
0 prfZoomTimeAnnihilatedShiftIsId :
  (zoomTime (unionRecBox (blackShift 1) (redShift 1)) FinScBox.BlackRedZoom.sampleUnitPairRecBox
   == FinScBox.BlackRedZoom.sampleUnitPairRecBox) = True
prfZoomTimeAnnihilatedShiftIsId = Refl

public export
0 prfZoomSpaceRoundTrip :
  (zoomSpace (redShift 1) (zoomSpace (blackShift 1) FinScBox.BlackRedZoom.sampleUnitPairRecBox)
   == FinScBox.BlackRedZoom.sampleUnitPairRecBox) = True
prfZoomSpaceRoundTrip = Refl

public export
0 prfZoomSpaceAnnihilatedShiftIsId :
  (zoomSpace (unionRecBox (blackShift 1) (redShift 1)) FinScBox.BlackRedZoom.sampleUnitPairRecBox
   == FinScBox.BlackRedZoom.sampleUnitPairRecBox) = True
prfZoomSpaceAnnihilatedShiftIsId = Refl

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Barrier
import LSV.Calibration.CIR.Supply
import LSV.Interval.FactorScore

/-!
# Classical derivatives of the normalized entropy test on the open half-plane
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

open V5 (dy)
open LSV.Interval (testDx_spec testDy_spec)

theorem jet_dx (φ : ι → smoothCompactTests) (w : Inputs ι) (y : ℝ) :
    HasDerivAt (fun x => jet φ (w.1,w.2.1,x) y) (jet (V5.dx ∘ φ) w y) w.2.2 :=
  HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (testDx_spec (φ i) w.2.2 y).const_mul (w.2.1 i))

theorem jet_dy (φ : ι → smoothCompactTests) (w : Inputs ι) (y : ℝ) :
    HasDerivAt (jet φ w) (jet (dy ∘ φ) w y) y :=
  HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (testDy_spec (φ i) w.2.2 y).const_mul (w.2.1 i))

def testEntropy (w : Inputs ι) (y : ℝ) := A.U.mode.w y * A.logRatio w y

variable (w : Inputs ι) {y : ℝ}

theorem test_formula (hy : 0 < y) : A.testEntropy w y =
    (jet A.test w y - A.U.U y - (A.slice w).psi)/w.1.val := by
  rw [testEntropy,A.logRatio_eq w hy]
  have hw := (A.U.mode.bounds hy).1
  have ht := w.1.property
  change A.U.mode.w y * ((jet A.test w y - A.U.U y - (A.slice w).psi) /
    (w.1.val * A.U.mode.w y)) = _
  field_simp

def testX (y : ℝ) := (jet (V5.dx ∘ A.test) w y - A.slopeX w)/w.1.val
def testXX (y : ℝ) := (jet (V5.dx ∘ V5.dx ∘ A.test) w y - A.slopeXX w)/w.1.val
def testXY (y : ℝ) := jet (dy ∘ V5.dx ∘ A.test) w y / w.1.val

theorem test_dx (hy : 0 < y) :
    HasDerivAt (fun x => A.testEntropy (w.1,w.2.1,x) y) (A.testX w y) w.2.2 := by
  simp_rw [fun z => A.test_formula z hy]
  exact (((jet_dx A.test w y).sub_const _).sub (A.psi_dx w.1 w.2.1 w.2.2)).div_const w.1.val

theorem test_dxx (y : ℝ) :
    HasDerivAt (fun x => A.testX (w.1,w.2.1,x) y) (A.testXX w y) w.2.2 :=
  ((jet_dx (V5.dx ∘ A.test) w y).sub (A.slopeX_diff w.1 w.2.1 w.2.2)).div_const w.1.val

theorem test_dxy (y : ℝ) : HasDerivAt (A.testX w) (A.testXY w y) y :=
  ((jet_dy (V5.dx ∘ A.test) w y).sub_const (A.slopeX w)).div_const w.1.val

variable (B : Barrier A.P A.U)

def testY (y : ℝ) := (jet (dy ∘ A.test) w y - B.slope y)/w.1.val
def testYY (y : ℝ) := (jet (dy ∘ dy ∘ A.test) w y - B.curvature y)/w.1.val

theorem test_dy (hy : 0 < y) : HasDerivAt (A.testEntropy w) (A.testY w B y) y := by
  have he := (((jet_dy A.test w y).sub (B.first y hy)).sub_const
    (A.slice w).psi).div_const w.1.val
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hy] with z hz
  exact A.test_formula w hz

theorem test_dyy (hy : 0 < y) : HasDerivAt (A.testY w B) (A.testYY w B y) y :=
  ((jet_dy (dy ∘ A.test) w y).sub (B.second y hy)).div_const w.1.val

end Stage

end
end LSV.Calibration.CIR

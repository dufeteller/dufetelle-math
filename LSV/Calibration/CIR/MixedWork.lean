/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorWork
import LSV.Calibration.CIR.PlainCurrent

/-!
# Mixed generator at fixed price without differentiating the correlation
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

variable (w : Inputs ι) (B : Barrier A.P A.U)

open Mode.Growth (const weight)

def xScore := (A.horizontal w.1 w.2.1).H w.2.2
def bias := (A.horizontal w.1 w.2.1).bias w.2.2
def X := A.avg w (fun y => y*A.U.mode.w y*A.xScore w y^2) / A.M w

theorem xScore_growth : A.U.mode.Growth (A.xScore w) := by
  let C := A.horizontal w.1 w.2.1
  obtain ⟨K,hK,h⟩ := C.H_bound w.2.2
  have hh : A.U.mode.Growth (fun y => K/(w.1.val*A.U.mode.w y)) := by
    simp_rw [← div_div,div_eq_mul_inv _ (A.U.mode.w _)]
    exact (const _).mul Mode.Growth.inv_weight
  obtain ⟨n,D,hD,hd⟩ := hh.bound
  exact ⟨C.H_measurable _,n,D,hD,fun y hy =>
    (h y hy).trans ((le_abs_self _).trans (hd y hy))⟩

theorem testX_eq {y : ℝ} (hy : 0 < y) :
    A.testX w y = A.U.mode.w y*(A.xScore w y - A.bias w) := by
  have he := A.testX_slope w.1 w.2.1 w.2.2 hy
  rw [xScore,Curve.H_eq,bias,add_sub_cancel_right]
  exact he

theorem avg_testX : A.avg w (A.testX w) = 0 := by
  have he : A.avg w (A.testX w) =
      A.avg w (fun y => jet (V5.dx ∘ A.test) w y - A.slopeX w)/w.1.val := by
    rw [avg,avg,← integral_div]
    exact integral_congr_ae (ae_of_all _ fun _ => (mul_div_assoc ..).symm)
  rw [he,A.avg_sub w (A.jet_growth w _) (const _),avg_const,A.slopeX_eq]
  change (_ - _)/_ = _
  exact div_eq_zero_iff.mpr (Or.inl (sub_eq_zero.mpr rfl))

theorem X_nonneg : 0 ≤ A.X w :=
  div_nonneg (A.avg_nonneg w fun _ hy =>
    mul_nonneg (mul_pos hy (A.U.mode.bounds hy).1).le (sq_nonneg _)) (A.M_pos _).le

theorem X_weighted (hw : A.U.mode = .weighted) :
    A.X w = (A.center w.1 w.2.1 hw w.2.2).X := by
  unfold X avg Center.X
  simp only [← mul_assoc]
  rfl

theorem X_plain (hw : A.U.mode = .plain) :
    A.X w = (A.horizontal w.1 w.2.1).X w.2.2 := by
  unfold X avg Curve.X
  simp only [hw,Mode.w,mul_one,← mul_assoc]
  rfl

theorem bias_plain (hw : A.U.mode = .plain) :
    A.bias w = -(A.horizontal w.1 w.2.1).logM w.2.2 := by
  rw [bias,Curve.bias,(A.horizontal w.1 w.2.1).shift_zero w.2.2 hw,neg_zero,zero_sub]

def cross := A.avg w (fun y => y*A.U.mode.w y*A.g w B y*A.xScore w y)

def edgeMass := A.P.ν*(A.slice w).L + A.avg w (fun y => y*A.U.mode.first y)

def mixed := A.avg w (fun y => y*A.testXY w y)

variable (hp : B.Polynomial)
include hp

theorem mixed_formula : A.mixed w = -(A.cross w B + A.bias w*A.edgeMass w) := by
  have hx := A.testX_growth w
  have hxy := Mode.Growth.id.mul (A.testXY_growth w)
  have hg := (Mode.Growth.id.mul weight).mul (A.g_growth w B hp)
  have hc := hg.mul (A.xScore_growth w)
  have hd := (const (A.bias w)).mul hg
  have hv := (const A.P.ν).mul hx
  have he : A.avg w (fun y => A.P.ν*A.testX w y +
      (y*A.U.mode.w y*A.g w B y*A.xScore w y - A.bias w*(y*A.U.mode.w y*A.g w B y)) +
      y*A.testXY w y) = 0 := by
    refine Eq.trans (A.avg_congr w ?_) (A.vertical_parts w B hp hx (A.testXY_growth w)
      (fun z _ => A.test_dxy w z))
    intro y hy
    rw [A.testX_eq w hy]
    ring
  rw [A.avg_add w (hv.add (hc.sub hd)) hxy,A.avg_add w hv (hc.sub hd),A.avg_sub w hc hd,
    avg_const_mul,avg_const_mul,avg_testX,A.weight_score w B hp] at he
  unfold mixed cross edgeMass
  linarith

end Stage

end
end LSV.Calibration.CIR

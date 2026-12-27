/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MixedWork

/-!
# Cauchy–Schwarz bounds on the mixed term, the inverse mean and the entropy cost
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

theorem avg_square {f g h : ℝ → ℝ} (hf : A.U.mode.Growth f) (hg : A.U.mode.Growth g)
    (hh : A.U.mode.Growth h)
    (he : ∀ y > 0, 0 ≤ f y ∧ 0 ≤ g y ∧ h y^2 ≤ f y*g y) :
    A.avg w h ^ 2 ≤ A.avg w f * A.avg w g := by
  refine (integral_product_bound (hf.integrable w) (hg.integrable w)
    (hh.integrable w).aestronglyMeasurable ?_).2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  obtain ⟨hl,hr,hb⟩ := he y hy
  have hp := ((A.slice w).u_pos hy).le
  refine ⟨mul_nonneg hp hl,mul_nonneg hp hr,?_⟩
  rw [mul_pow,mul_mul_mul_comm ((A.slice w).u y) (f y),← sq]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem edgeMass_bound : A.edgeMass w ∈ Icc 0 ((A.P.ν+1)*(A.slice w).L) := by
  have hv : A.avg w A.U.mode.w = (A.slice w).L := by
    refine Eq.trans ?_ (A.slice w).mean_weight
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have he := A.avg_mono w (Mode.Growth.id.mul A.U.mode.first_growth)
    weight (fun _ hy => (A.U.mode.first_bounds hy).2.2)
  have hh : 0 ≤ A.avg w (fun y => y*A.U.mode.first y) :=
    A.avg_nonneg w fun _ hy => mul_nonneg hy.le (A.U.mode.first_bounds hy).1
  unfold edgeMass
  rw [hv] at he
  exact ⟨add_nonneg (mul_pos A.P.positive (A.slice w).L_pos).le hh,by linarith⟩

theorem edgeMass_plain (hw : A.U.mode = .plain) : A.edgeMass w = A.P.ν := by
  have hl := (A.slice w).mean_weight
  have hmm : (A.slice w).mode = .plain := hw
  simp only [Slice.weight,hmm,Mode.w,one_mul,Slice.probability] at hl
  simp only [edgeMass,hw,Mode.first,mul_zero,avg_const,← hl,mul_one,add_zero]

variable (hp : B.Polynomial)
include hp

theorem cross_bound : A.cross w B ^ 2 ≤ A.M w*A.X w*A.I w B := by
  rw [X,mul_div_cancel₀ _ (A.M_pos _).ne']
  refine A.avg_square w ((Mode.Growth.id.mul weight).mul (A.xScore_growth w).sq)
    (A.fisher_growth w B hp) (((Mode.Growth.id.mul weight).mul (A.g_growth w B hp)).mul
      (A.xScore_growth w)) (fun y hy => ?_)
  have hw := (A.U.mode.bounds hy).1
  unfold fisher
  exact ⟨by positivity,by positivity,le_of_eq (by ring)⟩

theorem inverse_mean_bound (hw : A.U.mode = .plain) :
    A.P.ν^2 ≤ A.M w*A.I w B := by
  have he := A.avg_square w Mode.Growth.id (A.fisher_growth w B hp)
    (Mode.Growth.id.mul (A.g_growth w B hp)) (fun y hy => by
      rw [fisher,hw,Mode.w]
      exact ⟨hy.le,by positivity,le_of_eq (by ring)⟩)
  rw [A.score_mean w B hp,neg_sq] at he
  exact he

theorem flux_score_bound : A.avg w (fun y => |y*A.g w B y|)^2 ≤ (1+A.M w)*A.I w B := by
  have hg := Mode.Growth.id.mul (A.g_growth w B hp)
  have hh : A.U.mode.Growth (fun y => |y*A.g w B y|) := by
    obtain ⟨n,C,hC,h⟩ := hg.bound
    exact ⟨continuous_abs.measurable.comp hg.measurable,n,C,hC,fun y hy => by rw [abs_abs]; exact h y hy⟩
  have he := A.avg_square w ((const (1:ℝ)).add Mode.Growth.id)
    (A.fisher_growth w B hp) hh (fun y hy => by
      have hw := (A.U.mode.bounds hy).1
      refine ⟨by positivity,by unfold fisher; positivity,?_⟩
      rw [sq_abs,fisher]
      cases A.U.mode with
      | weighted =>
        rw [Mode.w]
        field_simp
        exact le_of_eq (by ring)
      | plain =>
        rw [Mode.w]
        nlinarith only [mul_nonneg hy.le (sq_nonneg (A.g w B y))])
  rw [A.avg_add w (const _) Mode.Growth.id,avg_const] at he
  exact he

end Stage

end
end LSV.Calibration.CIR

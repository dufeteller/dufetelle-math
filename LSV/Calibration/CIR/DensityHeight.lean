/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossBound

/-!
# An upper bound for yu that remains uniform in the rank and the dual variables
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

theorem _root_.LSV.Calibration.CIR.Mode.Growth.abs {m : Mode} {f : ℝ → ℝ}
    (h : m.Growth f) : m.Growth (fun y => |f y|) := by
  obtain ⟨n,C,hC,hb⟩ := h.bound
  exact ⟨continuous_abs.measurable.comp h.measurable,n,C,hC,
    fun y hy => by rw [abs_abs]; exact hb _ hy⟩

def dissipationScale := √((1+A.M w)*A.I w B)

theorem scale_nonneg : 0 ≤ A.dissipationScale w B := sqrt_nonneg _

theorem scale_sq : A.dissipationScale w B ^ 2 = (1+A.M w)*A.I w B :=
  sq_sqrt (mul_nonneg (add_nonneg zero_le_one (A.M_pos _).le) (A.I_nonneg _ _))

theorem density_height (hp : B.Polynomial) {y : ℝ} (hy : 0 < y) :
    y*(A.slice w).u y ≤ A.P.ν+A.dissipationScale w B := by
  let S := A.slice w
  let F (z : ℝ) := z*S.u z
  let G (z : ℝ) := (A.P.ν+z*A.g w B z)*S.u z
  let H (z : ℝ) := S.u z*(A.P.ν+|z*A.g w B z|)
  have hg := Mode.Growth.id.mul (A.g_growth w B hp)
  have hi : Integrable G ray := by
    refine (((Mode.Growth.const A.P.ν).add hg).integrable w).congr ?_
    exact ae_of_all _ fun _ => mul_comm _ _
  have hj : Integrable H ray := ((Mode.Growth.const A.P.ν).add hg.abs).integrable w
  have hn : ∀ᵐ z ∂ray, 0 ≤ H z :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hz =>
      mul_nonneg (S.u_pos hz).le (add_nonneg A.P.positive.le (abs_nonneg _))
  have hl : (∫ z, H z ∂ray) ≤ A.P.ν + A.dissipationScale w B := by
    change A.avg w (fun z => A.P.ν+|z*A.g w B z|) ≤ _
    rw [A.avg_add w (Mode.Growth.const _) hg.abs,avg_const]
    apply add_le_add le_rfl
    apply le_of_sq_le_sq _ (A.scale_nonneg w B)
    rw [scale_sq]
    exact A.flux_score_bound w B hp
  by_contra! h
  obtain ⟨a,ha,hh⟩ := near_zero S.integrable hy (sub_pos.mpr h)
  have hs : Ioc a y ⊆ Ioi 0 := fun _ hz => ha.1.trans hz.1
  have hc : ContinuousOn F (Icc a y) := fun z hz =>
    (A.flux_dy w B (ha.1.trans_le hz.1)).continuousAt.continuousWithinAt
  have ht := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le).mpr
    (IntegrableOn.mono_set hi hs)
  have he : (∫ z in Ioc a y, G z) = F y - F a := by
    rw [← intervalIntegral.integral_of_le ha.2.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2.le hc
      (fun z hz => A.flux_dy w B (ha.1.trans hz.1)) ht
  have h₁ : (∫ z in Ioc a y, G z) ≤ ∫ z in Ioc a y, H z := by
    refine integral_mono_ae (IntegrableOn.mono_set hi hs) (IntegrableOn.mono_set hj hs) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    unfold G H
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_abs_self _)) (S.u_pos (hs hz)).le
  have h₂ : (∫ z in Ioc a y, H z) ≤ ∫ z, H z ∂ray :=
    setIntegral_mono_set hj hn (ae_of_all _ fun _ h => hs h)
  have h₃ := (le_abs_self _).trans_lt hh
  change F a < F y - _ at h₃
  linarith only [he,h₁,h₂,hl,h₃]

end Stage

end
end LSV.Calibration.CIR

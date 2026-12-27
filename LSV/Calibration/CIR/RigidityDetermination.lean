/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityTests

/-!
# Recovering a finite measure on the open quadrant by smooth products
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Rigidity
variable {α : Type*} [MeasurableSpace α] {A B : Measure α} {p : α → ℝ}

variable {K S : Measure ℝ} {Γ : Measure (ℝ × ℝ)}

open scoped ContDiff
variable {a b c d : ℚ} {n : ℕ} {x : ℝ}

variable {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]


omit [IsFiniteMeasure ν] in
theorem rectangle_ext
    (h : ∀ a b c d : ℚ, μ (Ioo (a:ℝ) b ×ˢ Ioo (c:ℝ) d) =
      ν (Ioo (a:ℝ) b ×ˢ Ioo (c:ℝ) d)) : μ = ν := by
  have he (m : Measure (ℝ × ℝ)) (E F : Set ℝ) (hf : MeasurableSet F) :
      (m.restrict (Prod.fst ⁻¹' E)).snd F = m (E ×ˢ F) := by
    rw [Measure.snd_apply hf,Measure.restrict_apply (measurable_snd hf),inter_comm]
    rfl
  have ha (a b : ℚ) :
      (μ.restrict (Prod.fst ⁻¹' Ioo (a:ℝ) b)).snd =
      (ν.restrict (Prod.fst ⁻¹' Ioo (a:ℝ) b)).snd := by
    apply Real.measure_ext_Ioo_rat
    intro c d
    rw [he _ _ _ measurableSet_Ioo,he _ _ _ measurableSet_Ioo,h]
  apply Measure.ext_prod
  intro E F hE hF
  have hb (m : Measure (ℝ × ℝ)) (G : Set ℝ) (hg : MeasurableSet G) :
      (m.restrict (Prod.snd ⁻¹' F)).fst G = m (G ×ˢ F) := by
    rw [Measure.fst_apply hg,Measure.restrict_apply (measurable_fst hg)]
    rfl
  have hc : (μ.restrict (Prod.snd ⁻¹' F)).fst = (ν.restrict (Prod.snd ⁻¹' F)).fst := by
    apply Real.measure_ext_Ioo_rat
    intro a b
    rw [hb _ _ measurableSet_Ioo,hb _ _ measurableSet_Ioo,← he _ _ _ hF,← he ν _ _ hF,ha]
  rw [← hb μ _ hE,← hb ν _ hE,hc]

def tensor (a b c d : ℚ) (n : ℕ) (z : ℝ × ℝ) := probe a b n z.1 * probe c d n z.2

def Interior (μ : Measure (ℝ × ℝ)) := ∀ᵐ z ∂μ, 0 < z.1 ∧ 0 < z.2

theorem tensor_limit (h : Interior μ) (a b c d : ℚ) :
    Tendsto (fun n => ∫ z, tensor a b c d n z ∂μ) atTop
      (𝓝 (μ.real (Ioo (a:ℝ) b ×ˢ Ioo (c:ℝ) d))) := by
  rw [← integral_indicator_one (measurableSet_Ioo.prod measurableSet_Ioo)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n =>
    (((probe_smooth a b n).continuous.measurable.comp measurable_fst).mul
      ((probe_smooth c d n).continuous.measurable.comp measurable_snd)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    refine ae_of_all _ fun z => ?_
    have h₁ := probe_range a b n z.1
    have h₂ := probe_range c d n z.2
    rw [tensor,Real.norm_of_nonneg (mul_nonneg h₁.1 h₂.1)]
    exact (mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2
  filter_upwards [h] with z hz
  have hp := (probe_limit a b hz.1).mul (probe_limit c d hz.2)
  have he : (Ioo (a:ℝ) b ×ˢ Ioo (c:ℝ) d).indicator (1 : ℝ × ℝ → ℝ) z =
      (Ioo (a:ℝ) b).indicator (1 : ℝ → ℝ) z.1 * (Ioo (c:ℝ) d).indicator (1 : ℝ → ℝ) z.2 := by
    by_cases hx : z.1 ∈ Ioo (a:ℝ) b <;> by_cases hy : z.2 ∈ Ioo (c:ℝ) d <;>
      simp [indicator,Set.mem_prod,hx,hy]
  rw [he]
  exact hp

theorem tensor_ext (hμ : Interior μ) (hν : Interior ν)
    (h : ∀ (a b c d : ℚ) (n : ℕ), (∫ z, tensor a b c d n z ∂μ) =
      ∫ z, tensor a b c d n z ∂ν) : μ = ν := by
  apply rectangle_ext
  intro a b c d
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
    (tendsto_nhds_unique ((tensor_limit hμ a b c d).congr' (Eventually.of_forall (h a b c d)))
      (tensor_limit hν a b c d))


end Rigidity

end
end LSV.Calibration.CIR

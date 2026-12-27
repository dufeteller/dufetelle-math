/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Temporal

/-!
# Spatial continuity on positive time intervals
-/

open MeasureTheory Set Real Filter
open scoped Topology
open LSV.Interval (Parameter)
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

namespace Band
variable (W : Band P ι)

def spatial (w : Parameter ι) :=
  deriv (deriv ((W.family w.1).deviation w.2.1)) w.2.2 -
    deriv ((W.family w.1).deviation w.2.1) w.2.2

def law (w : Parameter ι) :=
  (W.family w.1).law ((W.family w.1).input w.2.1 w.2.2)

def scaled (φ : ι → smoothCompactTests) (w : Parameter ι) (y : ℝ) :=
  V5.spatial φ w.2.1 ((W.time w.1)^2) (w.2.2,y)

theorem scaled_continuous (φ : ι → smoothCompactTests) (y : ℝ) :
    Continuous (fun w => W.scaled φ w y) := by
  simp only [scaled,V5.spatial_apply]
  have ht := W.time_continuous
  have hn (s : ℝ) : W.time s ≠ 0 := (W.time_pos s).ne'
  have hc (i : ι) := (φ i).property.1.continuous
  fun_prop (disch := simp [hn])

theorem scaled_measurable (φ : ι → smoothCompactTests) (w : Parameter ι) :
    Measurable (W.scaled φ w) :=
  (V5.spatial φ w.2.1 ((W.time w.1)^2)).property.1.continuous.measurable.comp
    (measurable_const.prodMk measurable_id)

theorem scaled_bounded (φ : ι → smoothCompactTests) (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : Parameter ι, ‖w.2.1‖ ≤ M → ∀ y, ‖W.scaled φ w y‖ ≤ B := by

  let V : Band P ι := {W with A := {W.A with test := fun i => boundedTest (φ i)}}
  have hp := W.hτ.1
  have hb : 0 ≤ V.radius M := by unfold radius; positivity
  refine ⟨V.radius M / W.τ^2,by positivity,fun w hw y => ?_⟩
  rw [Real.norm_eq_abs,scaled,V5.spatial_apply,abs_div,abs_of_pos (sq_pos_of_pos (W.time_pos _))]
  exact div_le_div₀ hb (V.numerator_bound w hw y) (by positivity)
    (pow_le_pow_left₀ hp.le (W.time_mem w.1).1 2)

theorem average_continuous (g : Parameter ι → ℝ → ℝ)
    (hm : ∀ w, Measurable (g w)) (hc : ∀ y, Continuous (fun w => g w y))
    (hb : ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Parameter ι, ‖w.2.1‖ ≤ M →
      ∀ y, ‖g w y‖ ≤ C) :
    Continuous (fun w => ∫ y, g w y ∂W.law w) := by
  have h := W.continuous_integral g hm (fun y _ => hc y) (by
    intro M hM
    obtain ⟨C,hC,h⟩ := hb M hM
    exact ⟨C,hC,fun w hw y hy => (h w hw y).trans
      (le_mul_of_one_le_right hC (W.growth_lower w.1 hy))⟩)
  have he (w : Parameter ι) :
      (∫ y, g w y ∂W.law w) =
      (∫ y, exp (W.E w y) * g w y ∂(volume.restrict d.I)) / W.Z w := by
    rw [law,Stage.law_average,← integral_div]
    simp only [Stage.density,Stage.u,div_mul_eq_mul_div]
    rfl
  simp_rw [he]
  exact h.div W.partition_continuous fun w => (W.Z_pos w).ne'

theorem spatial_continuous (φ : ι → smoothCompactTests)
    (hφ : W.A.test = fun i => boundedTest (φ i)) : Continuous W.spatial := by
  let g := W.scaled (dx ∘ φ)
  let h := W.scaled (dx ∘ dx ∘ φ)
  have hg (y : ℝ) : Continuous (fun w => g w y) := W.scaled_continuous _ _
  have hh (y : ℝ) : Continuous (fun w => h w y) := W.scaled_continuous _ _
  have hc₁ := W.average_continuous g (W.scaled_measurable _) hg (W.scaled_bounded _)
  have hc₂ := W.average_continuous (fun w y => h w y + (g w y)^2)
    (fun w => (W.scaled_measurable _ w).add ((W.scaled_measurable _ w).pow_const 2))
    (fun y => (hh y).add ((hg y).pow 2)) (by
      intro M hM
      obtain ⟨C,hC,hg'⟩ := W.scaled_bounded (dx ∘ φ) M hM
      obtain ⟨B,hB,hh'⟩ := W.scaled_bounded (dx ∘ dx ∘ φ) M hM
      refine ⟨B+C^2,by positivity,fun w hw y => ?_⟩
      refine (norm_add_le _ _).trans (add_le_add (hh' w hw y) ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg' w hw y) _)
  have ht := (W.time_continuous.comp (continuous_fst (Y := (ι → ℝ) × ℝ))).pow 2
  have he (w : Parameter ι) : W.spatial w =
      (W.time w.1)^2 * ((∫ y, h w y + (g w y)^2 ∂W.law w) -
        (∫ y, g w y ∂W.law w)^2) -
      (W.time w.1)^2 * (∫ y, g w y ∂W.law w) := by

    rw [spatial,(W.family w.1).spatial_dx φ hφ,(W.family w.1).spatial_dxx φ hφ]
    simp only [Stage.firstMean,Stage.secondMean,(W.family w.1).price_second φ,
      (W.family w.1).price_first φ,g,h,scaled,V5.spatial_apply]
    rfl
  rw [show W.spatial = _ from funext he]
  exact (ht.mul (hc₂.sub (hc₁.pow 2))).sub (ht.mul hc₁)

end Band
end
end LSV.Calibration.V5

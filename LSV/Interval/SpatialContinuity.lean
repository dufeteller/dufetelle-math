/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ScalarPairing
import LSV.Interval.TimePotential

/-!
# Continuity of the spatial term in the scalar equation

All factors involving spatial derivatives are finite linear combinations
of bounded tests, or their products. Their conditional means vary
continuously with time, parameter and price.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]

namespace Window
variable (W : Window P ι)

def spatial (w : Parameter ι) := (W.family w.1).spatial w.2.1 w.2.2

def scaled (φ : ι → InteriorTest d) (w : Parameter ι) (y : ℝ) :=
  potentialTest φ w.2.1 ((W.time w.1)^2) (w.2.2,y)

theorem scaled_continuous (φ : ι → InteriorTest d) (y : ℝ) :
    Continuous (fun w => W.scaled φ w y) := by
  simp only [scaled,potentialTest_apply]
  have ht := W.time_continuous
  have hn (s : ℝ) : W.time s ≠ 0 := (W.time_pos s).ne'
  have hc (i : ι) := (φ i).φ.property.1.continuous
  fun_prop (disch := simp [hn])

theorem scaled_measurable (φ : ι → InteriorTest d) (w : Parameter ι) :
    Measurable (W.scaled φ w) :=
  (potentialTest φ w.2.1 ((W.time w.1)^2)).property.1.continuous.measurable.comp
    (measurable_const.prodMk measurable_id)

theorem scaled_bounded (φ : ι → InteriorTest d) (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : Parameter ι, ‖w.2.1‖ ≤ M → ∀ y, ‖W.scaled φ w y‖ ≤ B := by
  let V : Window P ι := {W with test := fun i => (φ i).bounded}
  refine ⟨V.radius M,V.radius_nonneg hM,fun w hw y => ?_⟩
  rw [Real.norm_eq_abs,scaled,potentialTest_apply]
  exact ((V.family w.1).z_bound hw w.2.2 y).trans (V.bound_le w.1 hM)

theorem average_continuous (g : Parameter ι → ℝ → ℝ)
    (hm : ∀ w, Measurable (g w)) (hc : ∀ y, Continuous (fun w => g w y))
    (hb : ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Parameter ι, ‖w.2.1‖ ≤ M →
      ∀ y, ‖g w y‖ ≤ C) :
    Continuous (fun w => ∫ y, g w y ∂(W.atParam w).law) := by
  have h := W.continuous_integral g hm (fun y _ => hc y) (by
    intro M hM
    obtain ⟨C,hC,h⟩ := hb M hM
    exact ⟨C,hC,fun w hw y hy => (h w hw y).trans
      (le_mul_of_one_le_right hC (W.growth_lower w.1 hy))⟩)
  have he (w : Parameter ι) :
      (∫ y, g w y ∂(W.atParam w).law) =
      (∫ y, exp ((W.atParam w).exponent y) * g w y ∂d.factor) / (W.atParam w).Z := by
    rw [Fibre.average,← integral_div]
    simp only [Fibre.u,div_mul_eq_mul_div]
  simp_rw [he]
  exact h.div W.partition_continuous fun w => (W.atParam w).Z_pos.ne'

theorem spatial_continuous (φ : ι → InteriorTest d)
    (hφ : W.test = fun i => (φ i).bounded) : Continuous W.spatial := by
  let g := W.scaled (fun i => (φ i).dx)
  let h := W.scaled (fun i => (φ i).dx.dx)
  have hg (y : ℝ) : Continuous (fun w => g w y) := W.scaled_continuous _ _
  have hh (y : ℝ) : Continuous (fun w => h w y) := W.scaled_continuous _ _
  have hc₁ := W.average_continuous g (W.scaled_measurable _) hg (W.scaled_bounded _)
  have hc₂ := W.average_continuous (fun w y => h w y + (g w y)^2)
    (fun w => (W.scaled_measurable _ w).add ((W.scaled_measurable _ w).pow_const 2))
    (fun y => (hh y).add ((hg y).pow 2)) (by
      intro M hM
      obtain ⟨C,hC,hg'⟩ := W.scaled_bounded (fun i => (φ i).dx) M hM
      obtain ⟨B,hB,hh'⟩ := W.scaled_bounded (fun i => (φ i).dx.dx) M hM
      refine ⟨B+C^2,by positivity,fun w hw y => ?_⟩
      refine (norm_add_le _ _).trans (add_le_add (hh' w hw y) ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg' w hw y) _)
  have ht := (W.time_continuous.comp (continuous_fst (Y := (ι → ℝ) × ℝ))).pow 2
  have he (w : Parameter ι) : W.spatial w =
      (W.time w.1)^2 * ((∫ y, h w y + (g w y)^2 ∂(W.atParam w).law) -
        (∫ y, g w y ∂(W.atParam w).law)^2) -
      (W.time w.1)^2 * (∫ y, g w y ∂(W.atParam w).law) := by
    rw [spatial,(W.family w.1).spatial_formula φ hφ]
    have hdx : testDx (potentialTest φ w.2.1 (W.family w.1).scale) =
        potentialTest (fun i => (φ i).dx) w.2.1 (W.family w.1).scale :=
      Subtype.ext (funext (testDx_potential φ _ _))
    simp only [Family.firstMean,Family.secondMean,hdx,testDx_potential]
    rfl
  rw [show W.spatial = _ from funext he]
  exact (ht.mul (hc₂.sub (hc₁.pow 2))).sub (ht.mul hc₁)

end Window
end
end LSV.Interval

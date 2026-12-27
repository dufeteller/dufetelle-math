/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PlaneSections
import LSV.Interval.SmoothingBudget
import LSV.Interval.ScoreBudget

/-!
# Spatial variation from the integrated scores

Only one admissible exponent is needed here. All other exponents
remain available for the Sobolev conclusion. We first prove the
integrability of the two proposed derivatives on almost every slice
and only then use their weak identities.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → InteriorTest d} {L : ℝ} {H : Target d} {r : ℝ}

private theorem first_power (hr : 1 < r) (u : ℝ) : |u| ≤ 1 + |u|^r := by
  rcases le_total |u| 1 with h | h
  · exact h.trans (le_add_of_nonneg_right (rpow_nonneg (abs_nonneg _) _))
  exact (self_le_rpow_of_one_le h hr.le).trans (le_add_of_nonneg_left zero_le_one)

private theorem variation_point {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) (hr : 1 < r)
    (u v : ℝ) :
    t*(|p*u| + |p*v|) ≤ 2*p + p*(|t*u|^r + |t*v|^r) := by
  calc
    _ = p * (|t*u| + |t*v|) := by
      simp only [abs_mul,abs_of_nonneg hp,abs_of_pos ht]
      ring
    _ ≤ p * ((1+|t*u|^r) + (1+|t*v|^r)) :=
      mul_le_mul_of_nonneg_left (add_le_add (first_power hr _) (first_power hr _)) hp
    _ = _ := by ring

theorem score_variation {p u v : ℝ × ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hr : 1 < r)
    (hp : ∀ z, 0 ≤ p z) (hi : Integrable p d.plane) (hm : (∫ z, p z ∂d.plane) = 1)
    (hu : Measurable u) (hv : Measurable v)
    (hs : Integrable (fun z => p z * (|t*u z|^r + |t*v z|^r)) d.plane) :
    Integrable (fun z => p z * u z) d.plane ∧ Integrable (fun z => p z * v z) d.plane ∧
    t*((∫ z, |p z * u z| ∂d.plane) + (∫ z, |p z * v z| ∂d.plane)) ≤
      2 + ∫ z, p z * (|t*u z|^r + |t*v z|^r) ∂d.plane := by
  have hh := (hi.const_mul 2).fun_add hs
  have he (z : ℝ × ℝ) := (le_div_iff₀' ht).mpr (variation_point ht (hp z) hr (u z) (v z))
  have h₁ : Integrable (fun z => p z * u z) d.plane :=
    (hh.div_const t).mono' (hi.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (ae_of_all _ fun z => (le_add_of_nonneg_right (abs_nonneg _)).trans (he z))
  have h₂ : Integrable (fun z => p z * v z) d.plane :=
    (hh.div_const t).mono' (hi.aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (ae_of_all _ fun z => (le_add_of_nonneg_left (abs_nonneg _)).trans (he z))
  refine ⟨h₁,h₂,?_⟩
  have hb := integral_mono ((h₁.abs.fun_add h₂.abs).const_mul t) hh
    (fun z => variation_point ht (hp z) hr (u z) (v z))
  rw [integral_const_mul,integral_add h₁.abs h₂.abs,integral_add (hi.const_mul _) hs,
    integral_const_mul,hm,mul_one] at hb
  exact hb

namespace Approximation
variable (Z : ScalarRealization H μ) (S : Approximation P μ Z.Q φ L)

theorem slice_variation (hr : 1 < r) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T)
    (hs : Integrable (Model.slice (S.scoreDensity Z.density r n) t) d.plane) :
    SpatialVariation (fun z => d.extended (S.density Z.density n) (t,z)) t
      (2 + d.spatialMass (S.scoreDensity Z.density r n) t) := by
  let q := Z.density
  let p := S.density q n
  let X := fun z => p z * S.X q n z
  let Y := fun z => p z * S.Y n z
  obtain ⟨hi,hm,_⟩ := (S.W n).joint_slice q (S.θ n) (S.continuous n) ht
  obtain ⟨hx,hy,hb⟩ := score_variation ((S.W n).live ht).1 hr
    (p := Model.slice p t) (fun _ => S.nonnegative q _ _) hi hm
    (Model.slice_measurable (S.measurable_X q n) t)
    (Model.slice_measurable (S.measurable_Y n) t) hs
  have hx' : Integrable (Model.slice X t) d.plane := hx
  have hy' : Integrable (Model.slice Y t) d.plane := hy
  refine ⟨fun z => d.extended X (t,z),fun z => d.extended Y (t,z),
    (Model.extended_slice hi).1,(Model.extended_slice hx').1,(Model.extended_slice hy').1,
    S.weak_price Z n ht hx',S.weak_factor Z n ht hy',?_⟩
  rw [(Model.extended_slice hx').2,(Model.extended_slice hy').2]
  exact hb

theorem variation_of_scores (hr : 1 < r) (h : S.ScoreBudget Z.density r) :
    S.variationBound Z.density := by
  obtain ⟨C,hC⟩ := h
  refine ⟨(∫ _ : ℝ, (2:ℝ) ∂d.clock) + C,fun n => ?_⟩
  let q := Z.density
  let G := fun t => 2 + d.spatialMass (S.scoreDensity q r n) t
  obtain ⟨hi,he⟩ := Model.spatial_mass_integral (hC n).1
  refine ⟨G,(integrable_const _).fun_add hi,?_,?_⟩
  · unfold G q
    rw [integral_add (integrable_const _) hi,he]
    exact add_le_add_right (hC n).2 _
  filter_upwards [d.slice_integrable (hC n).1] with t ht
  by_cases hw : t ∈ Icc (S.W n).τ d.T
  · exact S.slice_variation Z hr n hw ht
  have hz : (fun z => d.extended (S.density Z.density n) (t,z)) = 0 := by
    funext z
    by_cases h' : z ∈ d.band <;>
      simp [Model.extended,h',Model.slice,density,Window.joint,hw]
  rw [hz]
  have hn : 0 ≤ d.spatialMass (S.scoreDensity q r n) t :=
    integral_nonneg fun _ => S.scoreDensity_nonneg q r n _
  refine ⟨0,0,integrable_zero _ _ _,integrable_zero _ _ _,integrable_zero _ _ _,?_,?_,?_⟩
  · simp
  · simp
  simpa only [Pi.zero_apply,abs_zero,integral_zero,add_zero,mul_zero] using
    (show 0 ≤ G t from add_nonneg (by norm_num) hn)

end Approximation
end
end LSV.Interval

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.ColumnEstimate

/-!
# A measurable, locally Lipschitz finite field on positive time slabs

Variation of log densities controls variation of a weighted integral by
the sum of two absolute moments. The absolute bound extends down to zero.
Only the Lipschitz bound depends on the left endpoint.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {ι : Type*} [Fintype ι]

namespace Fibre
variable (f : Fibre P)

theorem plane_average (φ : PlaneTest d) (B : Bounds P D) (A : Target d) (x : ℝ) :
    Integrable (f.planeAction φ x) f.law ∧
    (∫ y, f.planeAction φ x y ∂f.law) =
      (∫ y, f.productCol φ x .physical y ∂d.factor) +
      (∫ y, f.productCol φ x .calibrated y ∂d.factor) +
       ∫ y, f.productCol φ x .mixed y ∂d.factor := by
  let G (j : FluxKind) := f.productCol φ x j
  have hi (j : FluxKind) : Integrable (G j) d.factor := (f.column_control B A φ x j).1
  have hij : Integrable (fun y => G .physical y + G .calibrated y) d.factor :=
    (hi .physical).add (hi .calibrated)
  have he (y : ℝ) : f.u y * f.planeAction φ x y = G .physical y + G .calibrated y + G .mixed y :=
    f.plane_identity φ A x y
  constructor
  · apply f.integrable_of_mul
    simp_rw [he]
    exact hij.add (hi .mixed)
  · rw [f.average]
    simp_rw [he]
    rw [integral_add hij (hi .mixed),integral_add (hi .physical) (hi .calibrated)]

theorem weighted_difference (B : Bounds P D) (A : Target d) (g : Fibre P)
    (k : PlaneTest d) (x : ℝ) (j : FluxKind) (ht : f.t = g.t)
    {M K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ᵐ y ∂d.factor, |log (f.flux x j y) - log (g.flux x j y)| ≤ K)
    (hf : (∫ y, P.R (f.t,y) ∂f.law) ≤ M) (hg : (∫ y, P.R (g.t,y) ∂g.law) ≤ M) :
    ‖(∫ y, f.productCol k x j y ∂d.factor) - ∫ y, g.productCol k x j y ∂d.factor‖ ≤
      K * (2 * (k.size B A * (M+1))) := by
  obtain ⟨hi,h₁⟩ := f.column_control B A k x j
  obtain ⟨hj,h₂⟩ := g.column_control B A k x j
  rw [← integral_sub hi hj]
  apply (norm_integral_le_integral_norm _).trans
  have he : ∀ᵐ y ∂d.factor, ‖f.productCol k x j y - g.productCol k x j y‖ ≤
      K * (‖f.productCol k x j y‖ + ‖g.productCol k x j y‖) := by
    filter_upwards [hd,(f.subdensity B x j).positive,(g.subdensity B x j).positive] with y hy hy₁ hy₂
    simp only [productCol,ht,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos hy₁,abs_of_pos hy₂]
    apply (mul_le_mul_of_nonneg_left (abs_sub_le_log_error hy₁ hy₂ hy) (abs_nonneg _)).trans_eq
    ring
  apply (integral_mono_ae (hi.sub hj).norm ((hi.norm.fun_add hj.norm).const_mul _) he).trans
  rw [integral_const_mul,integral_add hi.norm hj.norm,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_left (by gcongr) (k.size_nonneg B A)))
    (h₂.trans (mul_le_mul_of_nonneg_left (by gcongr) (k.size_nonneg B A)))) hK

end Fibre

namespace Window
variable (W : Window P ι)

def pairCol (j : FluxKind) (k : PlaneTest d) (s : ℝ) (θ : ι → ℝ) (x : ℝ) :=
  ∫ y, k.col j (W.time s,x,y) * ((W.family s).fibre θ x).flux x j y ∂d.factor

theorem pairCol_measurable (j : FluxKind) (k : PlaneTest d)
    {θ : ℝ → ι → ℝ} (hθ : Continuous θ) :
    Measurable (fun w : ℝ × ℝ => W.pairCol j k w.1 (θ w.1) w.2) :=
  ((((k.col_measurable j).comp W.current_measurable).mul
    (W.flux_measurable hθ j)).stronglyMeasurable.integral_prod_right' (ν := d.factor)).measurable

theorem pairCol_section (j : FluxKind) (k : PlaneTest d) (s : ℝ) (θ : ι → ℝ) :
    Measurable (W.pairCol j k s θ) := by
  have hm := W.pairCol_measurable j k (θ := fun _ => θ) continuous_const
  simpa only [Function.comp_def] using hm.comp
    (show Measurable (fun x : ℝ => (s,x)) from measurable_const.prodMk measurable_id)

variable (Q : ℝ → ProbabilityMeasure ℝ)

def fieldCol (j : FluxKind) (k : PlaneTest d) (s : ℝ) (θ : ι → ℝ) :=
  ∫ x, W.pairCol j k s θ x ∂(Q s : Measure ℝ)

theorem fieldCol_measurable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (Z : ℝ → Ω → ℝ)
    (hZ : Measurable (Function.uncurry Z))
    (hQ : ∀ s, ν.map (Z s) = (Q s : Measure ℝ))
    (j : FluxKind) (k : PlaneTest d) {θ : ℝ → ι → ℝ} (hθ : Continuous θ) :
    Measurable (fun s => W.fieldCol Q j k s (θ s)) := by
  have he (s : ℝ) : W.fieldCol Q j k s (θ s) =
      ∫ ω, W.pairCol j k s (θ s) (Z s ω) ∂ν := by
    have hz : Measurable (Z s) := hZ.comp (measurable_const.prodMk measurable_id)
    rw [fieldCol,← hQ, integral_map hz.aemeasurable (W.pairCol_section _ _ _ _).aestronglyMeasurable]
  have hm := (W.pairCol_measurable j k hθ).comp (measurable_fst.prodMk hZ)
  simp_rw [he]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

variable (B : Bounds P D) (A : Target d) (k : PlaneTest d)

include B A in
theorem col_local (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j t v, ‖v‖ ≤ M → ∀ x, ‖W.pairCol j k t v x‖ ≤ C := by
  obtain ⟨N,hN,h⟩ := (Direct.Basis.mk (P := P) W.test W.L W.hL).bounded_R M
  refine ⟨k.size B A * (N+1),mul_nonneg (k.size_nonneg B A) (by positivity),?_⟩
  intro j t v hv x
  let f := (W.family t).fibre v x
  exact (norm_integral_le_integral_norm _).trans (((f.column_control B A k x j).2).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (h W ⟨rfl,rfl⟩ t v hv x) _) (k.size_nonneg B A)))

include B A in
theorem col_integrable (j : FluxKind) (t : ℝ) (v : ι → ℝ) :
    Integrable (W.pairCol j k t v) (Q t : Measure ℝ) := by
  obtain ⟨C,_,h⟩ := W.col_local B A k ‖v‖
  exact Integrable.of_bound (W.pairCol_section _ _ _ _).aestronglyMeasurable C
    (ae_of_all _ (h j t v le_rfl))

include B A in
theorem plane_generator (φ : ι → PlaneTest d) (t : ℝ) (v : ι → ℝ) (i : ι) :
    let F (x : ℝ) := (W.family t).fibre v x
    let H (x : ℝ) := ∫ y, (F x).planeAction (φ i) x y ∂(F x).law
    Integrable H (Q t : Measure ℝ) ∧
      W.planeRhs Q φ t v i = W.fieldCol Q .physical (φ i) t v +
        W.fieldCol Q .calibrated (φ i) t v + W.fieldCol Q .mixed (φ i) t v := by
  intro F H
  let G (j : FluxKind) := W.pairCol j (φ i) t v
  have he (x : ℝ) : H x = G .physical x + G .calibrated x + G .mixed x :=
    ((F x).plane_average (φ i) B A x).2
  have hi (j : FluxKind) : Integrable (G j) (Q t : Measure ℝ) :=
    W.col_integrable Q B A _ _ _ _
  have hij := (hi .physical).fun_add (hi .calibrated)
  constructor
  · rw [show H = fun x => _ from funext he]
    exact hij.add (hi .mixed)
  · change (∫ x, H x ∂(Q t : Measure ℝ)) = _
    simp_rw [he]
    rw [integral_add hij (hi .mixed),integral_add (hi .physical) (hi .calibrated)]
    rfl

include B A in
theorem fieldCol_lip (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j t v w, ‖v‖ ≤ M → ‖w‖ ≤ M →
      ‖W.fieldCol Q j k t v - W.fieldCol Q j k t w‖ ≤ C * ‖v-w‖ := by
  obtain ⟨N,hN,h⟩ := (Direct.Basis.mk (P := P) W.test W.L W.hL).bounded_R M
  have hr := W.radius_nonneg zero_le_one
  have hk := k.size_nonneg B A
  refine ⟨2*W.radius 1*(2*(k.size B A * (N+1))), by positivity,?_⟩
  intro j t v w hv hw
  let F := W.family t
  have hh (x : ℝ) : ‖W.pairCol j k t v x - W.pairCol j k t w x‖ ≤
      2*W.radius 1*(2*(k.size B A * (N+1))) * ‖v-w‖ := by
    have hd := (F.fibre v x).flux_displacement B (F.fibre w x) x rfl rfl
      (K := W.radius 1 * ‖v-w‖) (fun y _ => (F.z_displacement v w x y).trans
        (mul_le_mul_of_nonneg_right (W.bound_le t zero_le_one) (norm_nonneg _))) j
    exact ((F.fibre v x).weighted_difference B A (F.fibre w x) k x j rfl (by positivity) hd
      (h W ⟨rfl,rfl⟩ t v hv x) (h W ⟨rfl,rfl⟩ t w hw x)).trans_eq (by ring)
  rw [fieldCol,fieldCol,← integral_sub (W.col_integrable Q B A _ _ _ _)
    (W.col_integrable Q B A _ _ _ _)]
  have he := norm_integral_le_of_norm_le_const (μ := (Q t : Measure ℝ))
    (f := fun x => W.pairCol j k t v x - W.pairCol j k t w x) (ae_of_all _ hh)
  simpa only [probReal_univ,mul_one] using he

end Window

end
end LSV.Interval

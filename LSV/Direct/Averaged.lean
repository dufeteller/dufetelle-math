/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Work
import LSV.Direct.Envelope
import LSV.Interval.WindowEstimate

/-!
# Averaging at a regular time

The tests in this calculation are defined on the entire plane.
-/

/-! ## Cancellation of the scalar correction -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D} {H : Target d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ}

namespace Window
variable (W : Window P ι) (φ : ι → PlaneTest d) (hφ : W.test = fun i => (φ i).bounded)
  (v : ι → ℝ) {t : ℝ} (ht : t ∈ Icc W.τ d.T)

include ht hφ in
theorem plane_rate_average (B : Bounds P D) (H : Target d) (Q : ℝ → ProbabilityMeasure ℝ) :
    Integrable ((W.family t).plane_fibreRate φ v) (Q t : Measure ℝ) ∧
    (∫ x, (W.family t).plane_fibreRate φ v x ∂(Q t : Measure ℝ)) =
      W.planePower Q φ (W.frozenRate Q) t v := by
  let A := W.family t
  have he : A.t = t := W.time_eq ht
  obtain ⟨hc,hg⟩ := W.plane_control φ hφ
  have hj : Integrable (fun x => d.a (A.t,x)/2*A.spatial v x) (Q t : Measure ℝ) := by
    refine (hg.integrable (Q t) t v).bdd_mul
      ((d.ma.comp (measurable_const.prodMk measurable_id)).div_const _).aestronglyMeasurable
      (c := H.amax/2) (ae_of_all _ fun x => ?_)
    rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (H.abs_le _ A.ht x) (by norm_num)
  have he' : A.timePart v = fun x => W.temporal (t,v,x) :=
    funext fun x => (W.temporal_formula (t,v,x)).symm
  have hk : Integrable (A.timePart v) (Q t : Measure ℝ) := he'.symm ▸ hc.integrable (Q t) t v
  have hi (i : ι) := ((W.plane_generator Q B H φ t v i).1).const_mul (v i)
  have hs : Integrable (A.plane_actionMean φ v) (Q t : Measure ℝ) :=
    integrable_finsetSum _ fun i _ => hi i
  refine ⟨hs.sub (hj.fun_add hk),?_⟩
  change (∫ x, A.plane_actionMean φ v x - (d.a (A.t,x)/2*A.spatial v x + A.timePart v x)
    ∂(Q t : Measure ℝ)) = _
  rw [integral_sub hs (hj.fun_add hk),integral_add hj hk,he',he]
  unfold Family.plane_actionMean
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const_mul]
  rfl

include ht hφ in
theorem plane_corrected_average (Z : ScalarRealization H μ) (h : B.PriceTime t)
    (ha : SectionDerivative univ (fun x => d.a (t,x)) (fun x => H.ax (t,x))) :
    let r := fun x => (W.family t).plane_correctedRate φ v D H x (Z.density.score (t,x))
    Integrable r (Z.Q t : Measure ℝ) ∧
    (∫ x, r x ∂(Z.Q t : Measure ℝ)) = W.planePower Z.Q φ (W.frozenRate Z.Q) t v := by
  let A := W.family t
  have he : A.t = t := W.time_eq ht
  have ht' : A.t ∈ Ioc 0 d.T := by rw [he]; exact W.live ht
  have h' : B.PriceTime A.t := by rw [he]; exact h
  have ha' : SectionDerivative univ (fun x => d.a (A.t,x)) (fun x => H.ax (A.t,x)) := by
    rw [he]; exact ha
  have hh := A.plane_price_parts φ hφ v Z ht' h' ha'
  dsimp only at hh
  rw [he] at hh
  obtain ⟨hi,hj⟩ := W.plane_rate_average φ hφ v ht B H Z.Q
  refine ⟨hi.sub (hh.1.const_mul _),?_⟩
  dsimp only [Family.plane_correctedRate]
  rw [integral_sub hi (hh.1.const_mul _),integral_const_mul,hh.2,mul_zero,sub_zero,hj]

end Window
end
end LSV.Interval

/-! ## The energy inequality at a regular time -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}

theorem Bounds.plane_window_estimate (B : Bounds P D) (H : Target d) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (μ : ProbabilityMeasure (ℝ × ℝ)) (Z : ScalarRealization H μ)
      (ι : Type) [Fintype ι] (W : Window P ι) (φ : ι → PlaneTest d),
      W.test = (fun i => (φ i).bounded) → ∀ θ : ℝ → ι → ℝ, Continuous θ →
      ∀ t ∈ Icc W.τ d.T, RegularTime B H t →
      let p := Model.slice (W.joint Z.density θ) t
      let g := Model.slice (W.plane_gradientCost φ θ) t
      let s := W.source Z.density θ t
      Integrable (fun z => p z * s z) d.plane →
      Integrable (fun z => p z * g z) d.plane ∧
      W.planePower Z.Q φ (W.frozenRate Z.Q) t (θ t) +
        d.margin/2 * t^2 * (∫ z, p z * g z ∂d.plane) ≤
        C * (∫ z, p z * s z ∂d.plane) +
        (K-W.L) * (∫ x, W.costR θ t x ∂(Z.Q t : Measure ℝ)) +
        W.L*P.C * (∫ x, W.meanCost θ t x ∂(Z.Q t : Measure ℝ)) := by
  obtain ⟨C,K,hC,hK,h⟩ := B.plane_conditional_estimate H
  refine ⟨C,K,hC,hK,?_⟩
  intro μ Z ι _ W φ hφ θ hc t ht hreg p g s hi
  let A := W.family t
  let v := θ t
  let q := Z.density
  let r := fun x => A.plane_correctedRate φ v D H x (q.score (t,x))
  let a := W.conditional θ t g
  let b := W.conditional θ t s
  have he : A.t = t := W.time_eq ht
  have hg : Measurable g := (W.plane_gradientCost_measurable φ hc).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hp (x y : ℝ) (_ : y ∈ d.I) : 0 ≤ g (x,y) := W.plane_gradientCost_nonneg φ θ _
  have hf (x : ℝ) : Integrable (fun y => g (x,y)) (W.state θ (t,x)).law :=
    (A.fibre v x).integrable_slow (A.plane_gradient_slow φ v B H x).2.2
  obtain ⟨hr,hr'⟩ := W.plane_corrected_average φ hφ v ht Z hreg.price hreg.derivative
  have hn (x : ℝ) : 0 ≤ a x := integral_nonneg_of_ae
    ((W.state θ (t,x)).supported.mono fun y hy => hp x y hy)
  have hh : ∀ᵐ x ∂(Z.Q t : Measure ℝ), r x + d.margin/2 * t^2 * a x ≤
      C * b x + (K-W.L)*W.costR θ t x + W.L*P.C*W.meanCost θ t x := by
    filter_upwards [(Z.ac_price (W.live ht)).ae_le hreg.sections] with x hx
    rw [← he] at hx
    have hu := h ι A φ hφ rfl v x (q.score (t,x)) hx.1 hx.2.1
      (hx.2.2 _ (A.fibre v x).ac)
    dsimp only at hu
    rw [he] at hu
    exact hu
  have hs := W.conditional_integrable ht q θ s hi
  obtain ⟨ha,hb⟩ := integrate_rate (mul_pos (half_pos d.margin_pos)
    (pow_pos (W.live ht).1 2)) hr (W.conditional_measurable hc t hg) hn hs
    (W.costR_integrable hc ht (Z.Q t)) (W.meanCost_integrable θ hc t (Z.Q t))
    C (K-W.L) (W.L*P.C) hh
  have hj := W.joint_integrable_of_nonneg q θ ht hc g hg hp hf ha
  refine ⟨hj,?_⟩
  rw [hr'] at hb
  rw [W.joint_average q θ ht g hj,W.joint_average q θ ht s hi]
  exact hb

end
end LSV.Interval

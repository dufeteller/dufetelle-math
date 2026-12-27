/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.IntegrateRate
import LSV.Interval.GradientCost

/-!
# An energy inequality at a regular time

A scalar realization and the joint density built from it appear
on both sides. The regular times depend only on the coefficients.
The time window, test family and parameter path are arbitrary.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}

theorem Bounds.window_estimate (B : Bounds P D) (H : Target d) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (μ : ProbabilityMeasure (ℝ × ℝ)) (Z : ScalarRealization H μ)
      (ι : Type) [Fintype ι] (W : Window P ι) (φ : ι → InteriorTest d),
      W.test = (fun i => (φ i).bounded) → ∀ θ : ℝ → ι → ℝ, Continuous θ →
      ∀ t ∈ Icc W.τ d.T, RegularTime B H t →
      let p := Model.slice (W.joint Z.density θ) t
      let g := Model.slice (W.gradientCost φ θ) t
      let s := W.source Z.density θ t
      Integrable (fun z => p z * s z) d.plane →
      Integrable (fun z => p z * g z) d.plane ∧
      W.power Z.Q φ (W.frozenRate Z.Q) t (θ t) +
        d.margin/2 * t^2 * (∫ z, p z * g z ∂d.plane) ≤
        C * (∫ z, p z * s z ∂d.plane) +
        (K-W.L) * (∫ x, W.costR θ t x ∂(Z.Q t : Measure ℝ)) +
        W.L*P.C * (∫ x, W.meanCost θ t x ∂(Z.Q t : Measure ℝ)) := by
  obtain ⟨C,K,hC,hK,h⟩ := B.conditional_estimate H
  refine ⟨C,K,hC,hK,?_⟩
  intro μ Z ι _ W φ hφ θ hc t ht hreg p g s hi
  let A := W.family t
  let v := θ t
  let q := Z.density
  let r := fun x => A.correctedRate φ v D H x (q.score (t,x))
  let a := W.conditional θ t g
  let b := W.conditional θ t s
  have he : A.t = t := W.time_eq ht
  have hg : Measurable g := (W.gradientCost_measurable φ hc).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hp (x y : ℝ) (_ : y ∈ d.I) : 0 ≤ g (x,y) := W.gradientCost_nonneg φ θ _
  have hf (x : ℝ) : Integrable (fun y => g (x,y)) (W.state θ (t,x)).law :=
    (A.fibre v x).integrable_slow (A.gradient_slow φ v B H x).2.2
  obtain ⟨hr,hr'⟩ := W.corrected_average φ hφ v ht Z hreg.price hreg.derivative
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

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.JointScores

/-!
# Time-weighted score bounds integrated in both spatial variables

The estimate at positive time only requires integrability of the
dissipation on that slice. The scalar term has already been bounded
uniformly in time, so it contributes a constant to the right-hand side.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → InteriorTest d} {L : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {r : ℝ}

theorem Approximation.gradient_average (S : Approximation P μ Q φ L)
    (q : PriceDensity d.T Q) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T)
    (hi : Integrable (Model.slice (S.gradientDensity q n) t) d.plane) :
    let W := S.W n
    let G := fun x => t^2 * ∫ y,
      (W.family t).dissipation (prefixTests φ n) (S.θ n t) x y ∂(W.state (S.θ n) (t,x)).law
    Integrable G (Q t : Measure ℝ) ∧ (∫ x, G x ∂(Q t : Measure ℝ)) = S.gradientMass q n t := by
  intro W G
  let g := fun z => t^2 * Model.slice (W.gradientCost (prefixTests φ n) (S.θ n)) t z
  have he : Model.slice (S.gradientDensity q n) t =
      fun z => Model.slice (W.joint q (S.θ n)) t z * g z := by
    funext z
    exact mul_left_comm _ _ _
  rw [he] at hi
  have hh : G = W.conditional (S.θ n) t g := by
    funext x
    unfold G Window.conditional g
    rw [integral_const_mul]
    rfl
  rw [hh,Approximation.gradientMass,he]
  exact ⟨W.conditional_integrable ht q (S.θ n) g hi,(W.joint_average q (S.θ n) ht g hi).symm⟩

theorem Bounds.joint_scores (H : Target d) (hr : B.Allows r) :
    ∃ C K M : ℝ, 0 < C ∧ 0 < K ∧ 0 < M ∧
    ∀ (μ : ProbabilityMeasure (ℝ × ℝ)) (Z : ScalarRealization H μ)
      (φ : ℕ → InteriorTest d) (L : ℝ) (S : Approximation P μ Z.Q φ L)
      (n : ℕ), ∀ t ∈ Icc (S.W n).τ d.T,
      Integrable (Model.slice (S.gradientDensity Z.density n) t) d.plane →
      Integrable (Model.slice (S.scoreDensity Z.density r n) t) d.plane ∧
      (∫ z, Model.slice (S.scoreDensity Z.density r n) t z ∂d.plane) ≤
        C*S.gradientMass Z.density n t + K*S.confinement Z.density n t + M := by
  obtain ⟨C,K,M,hC,hK,hM,h⟩ := Bounds.score_powers H hr
  obtain ⟨N,hN,hs⟩ := H.weighted_scores hr.1
  refine ⟨C,K,M*N,hC,hK,by positivity,?_⟩
  intro μ Z φ L S n t ht hi
  let W := S.W n
  let A := W.family t
  let θ := S.θ n
  let ψ := prefixTests φ n
  let q := Z.density
  let g := Model.slice (S.momentField q r n) t
  let s := fun x => |t*q.score (t,x)|^r
  let G := fun x => t^2 * ∫ y, A.dissipation ψ (θ t) x y ∂(W.state θ (t,x)).law
  have he : A.t = t := W.time_eq ht
  have he' (x : ℝ) : A.scorePowers ψ (θ t) r x (q.score (t,x)) = fun y => g (x,y) := by
    funext y
    rw [Family.scorePowers,he]
    rfl
  have hf (x : ℝ) : Integrable (fun y => g (x,y)) (W.state θ (t,x)).law ∧
      W.conditional θ t g x ≤ C*G x + K*W.costR θ t x + M*s x := by
    have hu := h _ A ψ (θ t) x (q.score (t,x))
    dsimp only at hu
    rw [he' x,he] at hu
    exact hu
  obtain ⟨hg,hg'⟩ := S.gradient_average q n ht hi
  obtain ⟨hj,hj'⟩ := hs μ Z t (W.live ht)
  have hk := W.costR_integrable (S.continuous n) ht (Z.Q t)
  have hm : Measurable g := (S.momentField_measurable q r n).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hp (x y : ℝ) (_ : y ∈ d.I) : 0 ≤ g (x,y) := S.momentField_nonneg q r n _
  have hu := ((hg.const_mul C).fun_add (hk.const_mul K)).fun_add (hj.const_mul M)
  have hd : Integrable (W.conditional θ t g) (Z.Q t : Measure ℝ) := by
    refine hu.mono' (W.conditional_measurable (S.continuous n) t hm).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hn : 0 ≤ W.conditional θ t g x := integral_nonneg_of_ae
      ((W.state θ (t,x)).supported.mono (hp x))
    exact (Real.norm_of_nonneg hn).trans_le (hf x).2
  have hb := W.joint_integrable_of_nonneg q θ ht (S.continuous n) g hm hp (fun x => (hf x).1) hd
  refine ⟨hb,(W.joint_average q θ ht g hb).trans_le ?_⟩
  refine (integral_mono hd hu (fun x => (hf x).2)).trans ?_
  rw [integral_add ((hg.const_mul C).fun_add (hk.const_mul K)) (hj.const_mul _),
    integral_add (hg.const_mul _) (hk.const_mul _),integral_const_mul C,integral_const_mul K,
    integral_const_mul M,hg']
  have hR : (∫ x, W.costR (S.θ n) t x ∂(Z.Q t : Measure ℝ)) = S.confinement q n t :=
    S.costR_eq q n ht
  rw [hR]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hj' hM.le) _

end
end LSV.Interval

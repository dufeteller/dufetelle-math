/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Budgets
import LSV.Interval.ScoreBudget
import LSV.Interval.PlaneSections

/-!
# Score moments and weak spatial sections
-/

/-! ## Measurability of both scores -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → PlaneTest d} {L : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ}

namespace Window
variable (W : Window P ι) (ψ : ι → PlaneTest d) (q : PriceDensity d.T Q)
  {θ : ℝ → ι → ℝ} (hc : Continuous θ)

def plane_priceField (θ : ℝ → ι → ℝ) (z : Cylinder) :=
  (W.family z.1.1).plane_jointScore ψ (θ z.1.1) z.1.2 (q.score z.1) z.2

def plane_factorField (θ : ℝ → ι → ℝ) (z : Cylinder) :=
  (W.family z.1.1).plane_factorScore ψ (θ z.1.1) z.1.2 z.2

include hc in
theorem plane_priceField_measurable : Measurable (W.plane_priceField ψ q θ) := by
  let g (z : Cylinder) := testDx
    (plane_potentialTest ψ (θ z.1.1) (W.family z.1.1).scale) (z.1.2,z.2)
  have hg : Measurable g := by
    simp only [g,plane_testDx_potential]
    exact W.plane_test_measurable (fun i => (ψ i).dx) hc
  have hm : Measurable (fun w : ℝ × ℝ => (W.family w.1).plane_firstMean ψ (θ w.1) w.2) := by
    simp only [Family.plane_firstMean,Fibre.average]
    exact ((W.u_measurable hc).mul hg).stronglyMeasurable.integral_prod_right'.measurable
  exact (q.score_measurable.comp measurable_fst).add (hg.sub (hm.comp measurable_fst))

include hc in
theorem plane_factorField_measurable : Measurable (W.plane_factorField ψ θ) := by
  have hy : Measurable (fun z : Cylinder => testDy
      (plane_potentialTest ψ (θ z.1.1) (W.family z.1.1).scale) (z.1.2,z.2)) := by
    simp only [plane_testDy_potential]
    exact W.plane_test_measurable (fun i => (ψ i).dy) hc
  have ht : Measurable (fun z : Cylinder => W.time z.1.1) :=
    W.time_continuous.measurable.comp (measurable_fst.comp measurable_fst)
  exact hy.sub ((measurable_const.div (ht.pow_const (2 : ℕ))).mul
    (P.my.comp (ht.prodMk measurable_snd)))

end Window

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)

def X (n : ℕ) := (S.W n).plane_priceField (planePrefix φ n) q (S.θ n)
def Y (n : ℕ) := (S.W n).plane_factorField (planePrefix φ n) (S.θ n)

theorem measurable_X (n : ℕ) : Measurable (S.X q n) :=
  (S.W n).plane_priceField_measurable _ q (S.continuous n)

theorem measurable_Y (n : ℕ) : Measurable (S.Y n) :=
  (S.W n).plane_factorField_measurable _ (S.continuous n)

def momentField (r : ℝ) (n : ℕ) (z : Cylinder) :=
  |z.1.1 * S.X q n z|^r + |z.1.1 * S.Y n z|^r

def scoreDensity (r : ℝ) (n : ℕ) (z : Cylinder) :=
  S.density q n z * S.momentField q r n z

theorem momentField_measurable (r : ℝ) (n : ℕ) : Measurable (S.momentField q r n) :=
  (((measurable_fst.comp measurable_fst).mul (S.measurable_X q n)).norm.pow_const r).add
    (((measurable_fst.comp measurable_fst).mul (S.measurable_Y n)).norm.pow_const r)

theorem scoreDensity_measurable (r : ℝ) (n : ℕ) : Measurable (S.scoreDensity q r n) :=
  (S.measurable q n).mul (S.momentField_measurable q r n)

theorem momentField_nonneg (r : ℝ) (n : ℕ) (z : Cylinder) : 0 ≤ S.momentField q r n z :=
  add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

theorem scoreDensity_nonneg (r : ℝ) (n : ℕ) (z : Cylinder) : 0 ≤ S.scoreDensity q r n z :=
  mul_nonneg (S.nonnegative q _ _) (S.momentField_nonneg q r n z)

end PlaneSequence
end
end LSV.Interval

/-! ## Pointwise estimate for joint score moments -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → PlaneTest d} {L : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {r : ℝ}

theorem PlaneSequence.gradient_average (S : PlaneSequence P μ Q φ L)
    (q : PriceDensity d.T Q) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T)
    (hi : Integrable (Model.slice (S.gradientDensity q n) t) d.plane) :
    let W := S.W n
    let G := fun x => t^2 * ∫ y,
      (W.family t).plane_dissipation (planePrefix φ n) (S.θ n t) x y ∂(W.state (S.θ n) (t,x)).law
    Integrable G (Q t : Measure ℝ) ∧ (∫ x, G x ∂(Q t : Measure ℝ)) = S.gradientMass q n t := by
  intro W G
  let g := fun z => t^2 * Model.slice (W.plane_gradientCost (planePrefix φ n) (S.θ n)) t z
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
  rw [hh,PlaneSequence.gradientMass,he]
  exact ⟨W.conditional_integrable ht q (S.θ n) g hi,(W.joint_average q (S.θ n) ht g hi).symm⟩

theorem Bounds.plane_joint_scores (H : Target d) (hr : B.Allows r) :
    ∃ C K M : ℝ, 0 < C ∧ 0 < K ∧ 0 < M ∧
    ∀ (μ : ProbabilityMeasure (ℝ × ℝ)) (Z : ScalarRealization H μ)
      (φ : ℕ → PlaneTest d) (L : ℝ) (S : PlaneSequence P μ Z.Q φ L)
      (n : ℕ), ∀ t ∈ Icc (S.W n).τ d.T,
      Integrable (Model.slice (S.gradientDensity Z.density n) t) d.plane →
      Integrable (Model.slice (S.scoreDensity Z.density r n) t) d.plane ∧
      (∫ z, Model.slice (S.scoreDensity Z.density r n) t z ∂d.plane) ≤
        C*S.gradientMass Z.density n t + K*S.confinement Z.density n t + M := by
  obtain ⟨C,K,M,hC,hK,hM,h⟩ := Bounds.plane_score_powers H hr
  obtain ⟨N,hN,hs⟩ := H.weighted_scores hr.1
  refine ⟨C,K,M*N,hC,hK,by positivity,?_⟩
  intro μ Z φ L S n t ht hi
  let W := S.W n
  let A := W.family t
  let θ := S.θ n
  let ψ := planePrefix φ n
  let q := Z.density
  let g := Model.slice (S.momentField q r n) t
  let s := fun x => |t*q.score (t,x)|^r
  let G := fun x => t^2 * ∫ y, A.plane_dissipation ψ (θ t) x y ∂(W.state θ (t,x)).law
  have he : A.t = t := W.time_eq ht
  have he' (x : ℝ) : A.plane_scorePowers ψ (θ t) r x (q.score (t,x)) = fun y => g (x,y) := by
    funext y
    rw [Family.plane_scorePowers,he]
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

/-! ## Integrated power bounds -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → PlaneTest d} {L : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {r : ℝ} {H : Target d}

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)

def ScoreBudget (r : ℝ) : Prop := ∃ C : ℝ, ∀ n : ℕ,
  Integrable (S.scoreDensity q r n) d.cylinder ∧
    (∫ z, S.scoreDensity q r n z ∂d.cylinder) ≤ C

theorem confinement_mass (n : ℕ) :
    S.confinement q n =ᵐ[d.clock] d.spatialMass (fun z => weightR P z * S.density q n z) := by
  filter_upwards [d.slice_integrable (S.weighted q n)] with t ht
  exact (integral_prod _ ht).symm

theorem score_budget (Z : ScalarRealization H μ) (hr : B.Allows r)
    {M : ℝ} (S : PlaneSequence P μ Z.Q φ L) (hM : S.Estimates Z.density M) :
    S.ScoreBudget Z.density r := by
  obtain ⟨C,K,N,hC,hK,hN,h⟩ := Bounds.plane_joint_scores H hr
  let q := Z.density
  refine ⟨C*M + K*M + (∫ _ : ℝ, N ∂d.clock),fun n => ?_⟩
  let R (z : Cylinder) := weightR P z * S.density q n z
  let G (t : ℝ) := C*S.gradientMass q n t + K*d.spatialMass R t + N
  obtain ⟨hi,hi'⟩ := Model.spatial_mass_integral (hM.integrable n)
  obtain ⟨hj,hj'⟩ := Model.spatial_mass_integral (S.weighted q n)
  have hk := (hi.const_mul C).fun_add (hj.const_mul K)
  have hu : Integrable (fun _ : ℝ => N) d.clock := integrable_const _
  have hg : Integrable G d.clock := hk.fun_add hu
  have he : ∀ᵐ t ∂d.clock, Integrable (Model.slice (S.scoreDensity q r n) t) d.plane ∧
      d.spatialMass (S.scoreDensity q r n) t ≤ G t := by
    filter_upwards [d.slice_integrable (hM.integrable n),S.confinement_mass q n] with t ht hc
    by_cases hw : t ∈ Icc (S.W n).τ d.T
    · have h' := h μ Z φ L S n t hw ht
      change S.confinement Z.density n t = _ at hc
      rw [hc] at h'
      exact h'
    have h₀ : Model.slice (S.scoreDensity q r n) t = 0 := by
      funext z
      simp [Model.slice,scoreDensity,density,Window.joint,hw]
    have h₁ : Model.slice R t = 0 := by
      funext z
      simp only [Model.slice,R,density,Window.joint,hw,ite_false,mul_zero,Pi.zero_apply]
    rw [Model.spatialMass,h₀]
    refine ⟨integrable_zero _ _ _,?_⟩
    simp only [G,Model.spatialMass,h₁,gradientMass,S.gradient_off q n hw,
      Pi.zero_apply,integral_zero,mul_zero,zero_add]
    exact hN.le
  obtain ⟨ha,hb⟩ := Model.spatial_mass_bound (S.scoreDensity_measurable q r n)
    (S.scoreDensity_nonneg q r n) hg he
  refine ⟨ha,hb.trans ?_⟩
  change (∫ t, C*d.spatialMass (S.gradientDensity Z.density n) t +
    K*d.spatialMass (fun z => weightR P z * S.density q n z) t + N ∂d.clock) ≤ _
  rw [integral_add hk hu,integral_add (hi.const_mul C) (hj.const_mul K),
    integral_const_mul C,integral_const_mul K,hi',hj']
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left (hM.gradients n) hC.le)
    (mul_le_mul_of_nonneg_left (hM.confinement n) hK.le)) _

end PlaneSequence
end
end LSV.Interval

/-! ## Weak differentiation on sections -/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → PlaneTest d} {L : ℝ} {H : Target d}

namespace Family
variable (A : Family P ι) (ψ : ι → PlaneTest d) (hψ : A.test = fun i => (ψ i).bounded)
  (v : ι → ℝ)

include hψ in
theorem plane_log_price_formula (x y : ℝ) :
    log ((A.fibre v x).u y) = plane_potentialTest ψ v A.scale (x,y) -
      A.L / A.scale * P.U (A.t,y) - (A.deviation v x + A.psi 0 0) / A.scale := by
  rw [Fibre.log_u,deviation,sub_add_cancel]
  have he : plane_potentialTest ψ v A.scale (x,y) = A.z v x y := by
    simp only [plane_potentialTest_apply,z,hψ,PlaneTest.bounded_apply]
  rw [he,psi,mul_div_cancel_left₀ _ A.scale_pos.ne']
  rfl

include hψ in
theorem plane_price_density_section (y : ℝ) :
    SectionDerivative univ (fun x => (A.fibre v x).u y)
      (fun x => (A.fibre v x).u y * A.plane_centeredDx ψ v x y) := by
  have hc := (A.plane_spatial_test ψ hψ v).1
  apply SectionDerivative.exp_of_log _ (fun x => (A.fibre v x).u_pos y)
  apply SectionDerivative.smooth_line
  · simp_rw [A.plane_log_price_formula ψ hψ]
    exact (((plane_potentialTest ψ v A.scale).property.1.comp
      (contDiff_id.prodMk contDiff_const)).sub contDiff_const |>.sub
        ((hc.add contDiff_const).div_const _)).of_le (by simp)
  intro x
  have hd := (hc.differentiable (by simp) x).hasDerivAt
  rw [A.plane_spatial_dx ψ hψ v x] at hd
  have hh := (hd.add_const (A.psi 0 0)).div_const A.scale
  rw [mul_div_cancel_left₀ _ A.scale_pos.ne'] at hh
  simp_rw [A.plane_log_price_formula ψ hψ]
  exact ((testDx_spec _ x y).sub_const _).sub hh

include hψ in
theorem plane_factor_test (x : ℝ) (g : smoothCompactTests) :
    (∫ y, (A.fibre v x).u y * A.plane_factorScore ψ v x y * g (x,y) ∂d.factor) =
      -(∫ y, (A.fibre v x).u y * testDy g (x,y) ∂d.factor) := by
  let m := A.fibre v x
  have he := m.parts (A.plane_factor_density_section ψ hψ v x) (A.plane_factorScore_slow ψ v x)
    (Potential.Slow.test P A.ht g x) (Potential.Slow.test P A.ht (testDy g) x)
    (d.section_C1 (fun y _ => testDy_spec g x y)
      ((testDy g).property.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
  rw [m.average,m.average] at he
  simp only [mul_assoc]
  exact (neg_eq_iff_eq_neg.mp he.symm)

end Family

namespace PlaneSequence
variable (Z : ScalarRealization H μ) (S : PlaneSequence P μ Z.Q φ L)
  (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T)

include ht in
theorem plane_price_section (y : ℝ) :
    SectionDerivative univ (fun x => S.density Z.density n ((t,x),y))
      (fun x => S.density Z.density n ((t,x),y) * S.X Z.density n ((t,x),y)) := by
  let W := S.W n
  let A := W.family t
  let v := S.θ n t
  let q := Z.density
  have hq : SectionDerivative univ (fun x => q.q (t,x)) (fun x => q.q (t,x)*q.score (t,x)) := by
    simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
    exact ⟨_,EventuallyEq.rfl,Z.price_derivative (W.live ht)⟩
  have ha := A.plane_price_density_section (planePrefix φ n) (S.tests n) v y
  have he (x : ℝ) : S.density q n ((t,x),y) = q.q (t,x) * (A.fibre v x).u y :=
    ite_eq_left ht
  refine (hq.mul ha).replace (ae_of_all _ fun x => (he x).symm) (ae_of_all _ fun x => ?_)
  change q.q (t,x)*q.score (t,x)*(A.fibre v x).u y +
    q.q (t,x)*((A.fibre v x).u y * A.plane_centeredDx (planePrefix φ n) v x y) =
    S.density q n ((t,x),y) * (q.score (t,x) + A.plane_centeredDx (planePrefix φ n) v x y)
  rw [he]
  ring

include ht in
theorem plane_factor_section (x : ℝ) (g : smoothCompactTests) :
    (∫ y, S.density Z.density n ((t,x),y) * S.Y n ((t,x),y) * g (x,y) ∂d.factor) =
      -(∫ y, S.density Z.density n ((t,x),y) * testDy g (x,y) ∂d.factor) := by
  have he := ((S.W n).family t).plane_factor_test (planePrefix φ n) (S.tests n) (S.θ n t) x g
  simp only [density,Window.joint,ite_eq_left ht,mul_assoc,integral_const_mul]
  simp only [mul_assoc] at he
  exact (congrArg (Z.density.q (t,x) * ·) he).trans (mul_neg _ _)

end PlaneSequence
end
end LSV.Interval

/-! ## Weak derivatives of the zero extensions -/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → PlaneTest d} {L : ℝ} {H : Target d} {p : Cylinder → ℝ} {t : ℝ}

namespace PlaneSequence
variable (Z : ScalarRealization H μ) (S : PlaneSequence P μ Z.Q φ L)
  (n : ℕ) (ht : t ∈ Icc (S.W n).τ d.T)

include ht in
theorem plane_weak_price
    (hi : Integrable (Model.slice (fun z => S.density Z.density n z * S.X Z.density n z) t)
      d.plane) (g : smoothCompactTests) :
    (∫ z, d.extended (fun w => S.density Z.density n w * S.X Z.density n w) (t,z) * g z) =
      -(∫ z, d.extended (S.density Z.density n) (t,z) * testDx g z) := by
  have hp : Integrable (Model.slice (S.density Z.density n) t) d.plane :=
    ((S.W n).joint_slice Z.density (S.θ n) (S.continuous n) ht).1
  rw [d.extended_average,d.extended_average,integral_prod_symm _ (integrable_test hi g),
    integral_prod_symm _ (integrable_test hp (testDx g)),← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y => (S.plane_price_section Z n ht y).test_x g y)

include ht in
theorem plane_weak_factor
    (hi : Integrable (Model.slice (fun z => S.density Z.density n z * S.Y n z) t)
      d.plane) (g : smoothCompactTests) :
    (∫ z, d.extended (fun w => S.density Z.density n w * S.Y n w) (t,z) * g z) =
      -(∫ z, d.extended (S.density Z.density n) (t,z) * testDy g z) := by
  have hp : Integrable (Model.slice (S.density Z.density n) t) d.plane :=
    ((S.W n).joint_slice Z.density (S.θ n) (S.continuous n) ht).1
  rw [d.extended_average,d.extended_average,integral_prod _ (integrable_test hi g),
    integral_prod _ (integrable_test hp (testDy g)),← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x => S.plane_factor_section Z n ht x g)

end PlaneSequence
end
end LSV.Interval

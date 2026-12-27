/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.DiscountedRate

/-!
# The Lyapunov moment bound for the selected path at every date
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}

open LSV.Interval (Profile UpperCut primitive plateauTest)

open LSV.Interval (cutoff cutoff_antitone primitive_bounds primitive_deriv)
open ProbabilityTheory LSV.Interval.Clock

namespace Solution
variable (S : Solution H B μ Q)


theorem nonincrease (J : BarrierTest d) (hj : ∀ w ∈ d.domain, J.rate w ≤ 0)
    (s t : Icc (0:ℝ) d.T) (hst : s ≤ t) (A : Set (Paths d.T))
    (hA : MeasurableSet[planarNaturalPathFiltration d.T s] A) :
    (∫ z in A, J.observable t z ∂(S.law : Measure _)) ≤
      ∫ z in A, J.observable s z ∂(S.law : Measure _) := by
  let W := S.path.event s t A
  have : IsFiniteMeasure (d.scalarModel.occupation S.p) := by
    rw [← S.path.occupation]
    infer_instance
  obtain ⟨he,_⟩ := J.event_factor S.p (S.path.event_tests s t A hst hA) S.equation
  have hh (r : Icc (0:ℝ) d.T) :
      (∫ z, J.u (r.val,z.2) ∂((S.law : Measure (Paths d.T)).restrict A).map (fun z => z r)) =
        ∫ z in A, J.observable r z ∂(S.law : Measure _) :=
    integral_map_of_stronglyMeasurable (ContinuousMap.measurable_eval r)
      (J.value.measurable.comp (measurable_const.prodMk measurable_snd)).stronglyMeasurable
  rw [← hh s,← hh t,← sub_nonpos]
  change (∫ z, J.u (t.val,z.2) ∂W.right) - (∫ z, J.u (s.val,z.2) ∂W.left) ≤ 0
  exact he.trans_le (integral_nonpos_of_ae
    (ae_mono W.middle_le ((d.scalarModel.occupation_domain S.p).mono hj)))

def potentialAt (P : Potential d) (t : Icc (0:ℝ) d.T) (z : Paths d.T) :=
  P.U (t.val,(z t).2)

def testAt (P : Potential d) (n : ℕ) (t : Icc (0:ℝ) d.T) (z : Paths d.T) :=
  primitive n (P.discounted (t.val,(z t).2))

theorem truncated (n : ℕ) (t : Icc (0:ℝ) d.T) :
    Integrable (testAt P n t) (S.law : Measure _) ∧
    (∫ z, testAt P n t z ∂(S.law : Measure _)) ≤
      ∫ z, testAt P n (origin d) z ∂(S.law : Measure _) := by
  obtain ⟨J,hv,hj⟩ := P.discounted_profile n
  let L : Measure (Paths d.T) := S.law
  have he (r : Icc (0:ℝ) d.T) : (fun z => J.observable r z + primitive n (n+1)) =ᵐ[L]
      testAt P n r := by
    filter_upwards [S.path.lives r] with z hz
    rw [BarrierTest.observable,hv _ r.2 _ hz,sub_add_cancel]
    rfl
  have hi (r : Icc (0:ℝ) d.T) := J.observable_integrable S.law r
  have hk := S.nonincrease J hj (origin d) t t.2.1 univ MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at hk
  refine ⟨((hi t).fun_add (integrable_const _)).congr (he t),?_⟩
  rw [← integral_congr_ae (he t),← integral_congr_ae (he (origin d)),
    integral_add (hi t) (integrable_const _),integral_add (hi _) (integrable_const _)]
  exact add_le_add_left hk _

theorem initial_moment (hμ : P.Initial μ) : Integrable (potentialAt P (origin d))
    (S.law : Measure _) ∧ (∫ z, potentialAt P (origin d) z ∂(S.law : Measure _)) =
      ∫ w, P.U (0,w.2) ∂(μ : Measure (ℝ × ℝ)) := by
  have hm := ContinuousMap.measurable_eval (X := Icc (0:ℝ) d.T) (Y := ℝ × ℝ) (origin d)
  have hc : Measurable (fun z : ℝ × ℝ => P.U (0,z.2)) :=
    P.mU.comp (measurable_const.prodMk measurable_snd)
  have hi := hμ.2.2
  rw [← S.initial] at hi ⊢
  exact ⟨hi.comp_measurable hm,(integral_map hm.aemeasurable hc.aestronglyMeasurable).symm⟩

theorem discounted_moment (hμ : P.Initial μ) (t : Icc (0:ℝ) d.T) :
    Integrable (fun z : Paths d.T => P.discounted (t.val,(z t).2)) (S.law : Measure _) ∧
    (∫ z : Paths d.T, P.discounted (t.val,(z t).2) ∂(S.law : Measure _)) ≤
      ∫ w, P.U (0,w.2) ∂(μ : Measure (ℝ × ℝ)) := by
  apply LSV.nonnegative_fatou_bound (fun n => testAt P n t) _ _ (fun n => (S.truncated n t).1)
  · have hm : Measurable (fun z : Paths d.T => P.U (t.val,(z t).2)) :=
      P.mU.comp (measurable_const.prodMk (ContinuousMap.measurable_eval t).snd)
    exact ((measurable_const (a := exp (-P.C*t.val))).mul hm).aestronglyMeasurable
  · exact fun n => (S.path.lives t).mono (fun z hz =>
      (primitive_bounds n (P.discounted_pos t.2 hz).le).1)
  · exact (S.path.lives t).mono fun _ hz => (P.discounted_pos t.2 hz).le
  · intro n
    obtain ⟨hi,he⟩ := S.initial_moment hμ
    rw [← he]
    refine (S.truncated n t).2.trans (integral_mono_ae (S.truncated n (origin d)).1 hi ?_)
    filter_upwards [S.path.lives (origin d)] with z hz
    have hu := (primitive_bounds n (P.discounted_pos (origin d).2 hz).le).2
    simpa only [testAt,potentialAt,Potential.discounted,origin,mul_zero,exp_zero,one_mul] using hu
  filter_upwards [S.path.lives t] with z hz
  exact tendsto_const_nhds.congr' ((primitive_eventually (P.discounted_pos t.2 hz).le).mono fun _ he => he.symm)

theorem moment (hμ : P.Initial μ) (t : Icc (0:ℝ) d.T) :
    Integrable (potentialAt P t) (S.law : Measure _) ∧
    (∫ z, potentialAt P t z ∂(S.law : Measure _)) ≤
      exp (P.C*t.val)*(∫ w, P.U (0,w.2) ∂(μ : Measure (ℝ × ℝ))) := by
  obtain ⟨hi,he⟩ := S.discounted_moment hμ t
  have hh := hi.const_mul (exp (P.C*t.val))
  simp only [Potential.discounted,neg_mul,exp_neg,mul_inv_cancel_left₀ (exp_pos _).ne'] at hh
  simp only [Potential.discounted,neg_mul,exp_neg,integral_const_mul,
    inv_mul_le_iff₀ (exp_pos _)] at he
  exact ⟨hh,he⟩

end Solution
end
end LSV.Calibration.V5

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.MaximalBarrier
import LSV.Interval.ClockPaths
import LSV.Interval.PrimitiveTest

/-!
# Compact factor tests prevent pathwise exit

Subtract a constant plateau before testing and restore it afterwards.
The plateau grows with the truncation level. Adding the remaining
time multiplied by the drift bound produces a nonnegative barrier.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}


open Clock
variable {L : ProbabilityMeasure (Paths d.T)}

theorem plateau_lower (n : ℕ) : (n : ℝ) ≤ primitive n (n+1) := by
  have hc := (cutoff_contDiff n).continuous
  have he : EqOn (cutoff n) (fun _ => (1 : ℝ)) (uIcc 0 (n:ℝ)) := by
    rw [uIcc_of_le (Nat.cast_nonneg _)]
    exact fun _ hx => Real.smoothTransition.one_of_one_le (by linarith [hx.2])
  unfold primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (0 : ℝ) n) (hc.intervalIntegrable _ (n+1)),
    intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by linarith)
    (fun _ _ => Real.smoothTransition.nonneg _))

namespace FactorTest
variable (J : FactorTest d)

def obs (t : Icc (0:ℝ) d.T) (z : Paths d.T) := J.u (t,(z t).2)

theorem obs_measurable (t : Icc (0:ℝ) d.T) : Measurable (J.obs t) :=
  J.value.measurable.comp (measurable_const.prodMk (ContinuousMap.measurable_eval t).snd)

theorem obs_adapted (t : Icc (0:ℝ) d.T) :
    Measurable[planarNaturalPathFiltration d.T t] (J.obs t) := by
  apply StronglyMeasurable.measurable
  apply planarPathPast_stronglyMeasurable_of_measurable t _ (J.obs_measurable t)
  intro z w he
  unfold obs
  rw [he t le_rfl]

theorem obs_continuous (z : Paths d.T) : Continuous (fun t => J.obs t z) :=
  J.value.continuous.comp_continuous (continuous_subtype_val.prodMk z.continuous.snd)
    (fun t => ⟨t.property,mem_univ _⟩)

theorem obs_integrable (L : ProbabilityMeasure (Paths d.T)) (t : Icc (0:ℝ) d.T) :
    Integrable (J.obs t) (L : Measure _) := by
  obtain ⟨M,_,hm⟩ := J.value.bound J.compact
  exact (integrable_const M).mono' (J.obs_measurable t).aestronglyMeasurable
    (ae_of_all _ fun _ => hm _ t.property _)

def adjusted (P : Potential d) (n : ℕ) (t : Icc (0:ℝ) d.T) (z : Paths d.T) :=
  J.obs t z + (primitive n (n+1) + P.C * (d.T-t.val))

def Controlled (L : ProbabilityMeasure (Paths d.T)) (P : Potential d) : Prop :=
  ∀ s t : Icc (0:ℝ) d.T, s ≤ t → ∀ A, MeasurableSet[planarNaturalPathFiltration d.T s] A →
    (∫ z in A, J.obs t z ∂(L : Measure _)) - (∫ z in A, J.obs s z ∂(L : Measure _)) ≤
      (L : Measure _).real A * (P.C * (t.val - s.val))

variable {J} {n : ℕ}

theorem barrier (hh : J.Controlled L P)
    (hv : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, J.u (t,y) =
      primitive n (P.phi (t,y)) - primitive n (n+1))
    (hl : ∀ t : Icc (0:ℝ) d.T, ∀ᵐ z ∂(L : Measure (Paths d.T)), (z t).2 ∈ d.I) :
    Barrier (L : Measure _) (planarNaturalPathFiltration d.T) (J.adjusted P n) := by
  refine ⟨fun t => (J.obs_adapted t).add measurable_const,
    fun t => (J.obs_integrable L t).fun_add (integrable_const _),?_,?_⟩
  · intro t
    filter_upwards [hl t] with z hz
    unfold adjusted obs
    rw [hv t t.2 _ hz,← add_assoc,sub_add_cancel]
    exact add_nonneg (primitive_bounds _ (Real.log_nonneg (P.one_le t.2 hz))).1
      (mul_nonneg P.C_pos.le (sub_nonneg.mpr t.2.2))
  intro s t hst A hA
  unfold adjusted
  rw [integral_add (J.obs_integrable L t).integrableOn (integrable_const _),
    integral_add (J.obs_integrable L s).integrableOn (integrable_const _),
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
  linarith [hh s t hst A hA]

end FactorTest
end
end LSV.Interval

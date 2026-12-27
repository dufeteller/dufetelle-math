/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PastTests
import LSV.Calibration.V5.BarrierTest

/-!
# Control at all stopping levels and confinement for the entire path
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


open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (PastEvent compact_lift)
variable {L : ProbabilityMeasure (Paths d.T)}


open LSV.Interval (primitive primitive_bounds primitive_deriv plateau_lower Barrier ae_of_barriers)

namespace BarrierTest
variable (J : BarrierTest d)
def observable (t : Icc (0:ℝ) d.T) (z : Paths d.T) := J.u (t,(z t).2)

theorem observable_measurable (t : Icc (0:ℝ) d.T) : Measurable (J.observable t) :=
  J.value.measurable.comp (measurable_const.prodMk (ContinuousMap.measurable_eval t).snd)

theorem observable_adapted (t : Icc (0:ℝ) d.T) :
    Measurable[planarNaturalPathFiltration d.T t] (J.observable t) := by
  apply StronglyMeasurable.measurable
  apply planarPathPast_stronglyMeasurable_of_measurable t _ (J.observable_measurable t)
  intro z w he
  unfold observable
  rw [he t le_rfl]

theorem observable_continuous (z : Paths d.T) : Continuous (fun t => J.observable t z) :=
  J.value.continuous.comp_continuous (continuous_subtype_val.prodMk z.continuous.snd)
    (fun t => ⟨t.property,mem_univ _⟩)

theorem observable_integrable (L : ProbabilityMeasure (Paths d.T)) (t : Icc (0:ℝ) d.T) :
    Integrable (J.observable t) (L : Measure _) := by
  obtain ⟨M,_,hm⟩ := J.value.bound J.compact
  exact (integrable_const M).mono' (J.observable_measurable t).aestronglyMeasurable
    (ae_of_all _ fun _ => hm _ t.property _)

def adjusted (P : Potential d) (n : ℕ) (t : Icc (0:ℝ) d.T) (z : Paths d.T) :=
  J.observable t z + (primitive n (n+1) + P.C * (d.T-t.val))

def Controlled (L : ProbabilityMeasure (Paths d.T)) (P : Potential d) : Prop :=
  ∀ s t : Icc (0:ℝ) d.T, s ≤ t → ∀ A, MeasurableSet[planarNaturalPathFiltration d.T s] A →
    (∫ z in A, J.observable t z ∂(L : Measure _)) - (∫ z in A, J.observable s z ∂(L : Measure _)) ≤
      (L : Measure _).real A * (P.C * (t.val - s.val))

variable {J} {n : ℕ}

theorem barrier (hh : J.Controlled L P)
    (hv : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, J.u (t,y) =
      primitive n (P.phi (t,y)) - primitive n (n+1))
    (hl : ∀ t : Icc (0:ℝ) d.T, ∀ᵐ z ∂(L : Measure (Paths d.T)), (z t).2 ∈ d.I) :
    Barrier (L : Measure _) (planarNaturalPathFiltration d.T) (J.adjusted P n) := by
  refine ⟨fun t => (J.observable_adapted t).add measurable_const,
    fun t => (J.observable_integrable L t).fun_add (integrable_const _),?_,?_⟩
  · intro t
    filter_upwards [hl t] with z hz
    unfold adjusted BarrierTest.observable
    rw [hv t t.2 _ hz,← add_assoc,sub_add_cancel]
    exact add_nonneg (primitive_bounds _ (Real.log_nonneg (P.lower _ t.2 _ hz))).1
      (mul_nonneg P.C_pos.le (sub_nonneg.mpr t.2.2))
  intro s t hst A hA
  unfold adjusted
  rw [integral_add (J.observable_integrable L t).integrableOn (integrable_const _),
    integral_add (J.observable_integrable L s).integrableOn (integrable_const _),
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
  linarith [hh s t hst A hA]

end BarrierTest

def origin (d : Data) : Icc (0:ℝ) d.T := ⟨0,le_rfl,d.T_pos.le⟩

theorem nonexit_of_controlled
    (hμ : P.Initial μ)
    (hi : (L : Measure (Paths d.T)).map (fun z => z (origin d)) = (μ : Measure (ℝ × ℝ)))
    (hl : ∀ t : Icc (0:ℝ) d.T, ∀ᵐ z ∂(L : Measure (Paths d.T)), (z t).2 ∈ d.I)
    (hc : ∀ J : BarrierTest d, (∀ w ∈ d.domain, J.rate w ≤ P.C) → J.Controlled L P) :
    ∀ᵐ z ∂(L : Measure (Paths d.T)), ∀ t, (z t).2 ∈ d.I := by
  let M := (∫ w, P.phi (0,w.2) ∂(μ : Measure (ℝ × ℝ))) + P.C*d.T
  apply ae_of_barriers (F := planarNaturalPathFiltration d.T) (origin d)
    (fun t => t.property.1) (fun t z => (z t).2 ∈ d.I) M
  intro a _
  obtain ⟨n,hn⟩ := exists_nat_gt a
  obtain ⟨J,hv,hr⟩ := P.primitive_profile n
  have hh := hc J (fun w hw => (hr w hw).trans_le (P.truncated_le n hw))
  refine ⟨_,BarrierTest.barrier hh hv hl,fun z =>
    (J.observable_continuous z).add (continuous_const.add
      (continuous_const.mul (continuous_const.sub continuous_subtype_val))),?_,?_⟩
  · have h₀ := (origin d).property
    let g := fun w : ℝ × ℝ => primitive n (P.phi (0,w.2))
    have hm : Measurable g :=
      (continuous_iff_continuousAt.mpr fun x =>
        (primitive_deriv n x).continuousAt).measurable.comp
          (P.mU.log.comp (measurable_const.prodMk measurable_snd))
    have he : J.adjusted P n (origin d) =ᵐ[(L : Measure (Paths d.T))]
        fun z => g (z (origin d)) + P.C*d.T := by
      filter_upwards [hl (origin d)] with z hz
      unfold BarrierTest.adjusted BarrierTest.observable
      rw [hv _ h₀ _ hz,← add_assoc,sub_add_cancel]
      simp only [origin,g,sub_zero]
    have hj : Integrable (fun z => g (z (origin d))) (L : Measure (Paths d.T)) := by
      have hh' := ((BarrierTest.barrier hh hv hl).integrable (origin d)).congr he
      exact (hh'.sub (integrable_const (P.C*d.T))).congr
        (ae_of_all _ fun _ => add_sub_cancel_right _ _)
    rw [integral_congr_ae he,integral_add hj (integrable_const _),
      integral_const,probReal_univ,one_smul,
      ← integral_map_of_stronglyMeasurable (ContinuousMap.measurable_eval (origin d))
        hm.stronglyMeasurable,hi]
    exact add_le_add_left (P.initial_primitive_bound n hμ) _
  intro t z hz
  unfold BarrierTest.adjusted BarrierTest.observable
  rw [J.value.outside _ t.2 _ (fun he => hz (J.inside he)),zero_add]
  exact (hn.trans_le (plateau_lower n)).trans_le
    (le_add_of_nonneg_right (mul_nonneg P.C_pos.le (sub_nonneg.mpr t.2.2)))

end
end LSV.Calibration.V5

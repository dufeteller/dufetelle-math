/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Convention
import LSV.Calibration.CIR.ScalarDifference
import LSV.Calibration.CIR.StochasticEquation
import LSV.StrongExistence.BrownianProductMartingale

/-!
# Pathwise uniqueness for the CIR coordinate, including visits to zero
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (Cylinder Point pathHorizon)
open OriginalLSVCoefficientValues
variable {D : Market} {P : Parameters}

open Sequence.Limit (origin natural)
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths D.T} {c : Convention D}


def DrivenFactor (c : Convention D) (P : Parameters)
    (ν : Measure Ω) (ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω))
    (X W : Ω → Paths D.T) :=
  (pathHorizon D.T).HasTwoDriverCoordinate D.pos.le (c.row P) Prod.snd ν ℱ X
    (fun t o => (W o t).1) (fun t o => (W o t).2)

theorem factor_unique (hc : relativeCompletedFiltration ν ℱ = ℱ)
    (hw : V5.BrownianPair (D.data P) ν ℱ W)
    (hX : StronglyAdapted ℱ (fun t o => X o t))
    (hY : StronglyAdapted ℱ (fun t o => Y o t))
    (hXI : ∀ᵐ o ∂ν, ∀ t, 0 ≤ (X o t).2)
    (hYI : ∀ᵐ o ∂ν, ∀ t, 0 ≤ (Y o t).2)
    (hx : DrivenFactor c P ν ℱ X W) (hy : DrivenFactor c P ν ℱ Y W)
    (hinit : ∀ᵐ o ∂ν, X o (origin D) = Y o (origin D)) :
    ∀ᵐ o ∂ν, ∀ t, (X o t).2 = (Y o t).2 := by
  have hr := brownian_product_martingale_of_vector_increments ν ℱ _ _ hw.first hw.second
    (fun s t hst => ⟨hw.independent s t hst,hw.increments s t hst⟩)
  have hi (Z : Ω → Paths D.T) : ∀ᵐ o ∂ν, IntegrableOn
      (fun r => (c.row P).drift (r,Z o (scalarTimeClamp D.T D.pos.le r))) (Ioc 0 D.T) := by
    refine ae_of_all _ fun o => IntegrableOn.mono_set
      (ContinuousOn.integrableOn_Icc ?_) Ioc_subset_Icc_self
    change ContinuousOn (fun r => P.κ * (P.θ - (Z o (scalarTimeClamp D.T D.pos.le r)).2)) _
    fun_prop
  let : Fact (0 ≤ D.T) := ⟨D.pos.le⟩
  let t₀ : Icc (0 : ℝ) D.T := ⟨0,le_rfl,D.pos.le⟩
  let χ (R : ℝ) (ξ : Ω) := min (planarPathExit D.T D.pos.le R (X ξ)) (planarPathExit D.T D.pos.le R (Y ξ))
  let clamp := scalarTimeClamp D.T D.pos.le
  have hstop (R : ℝ) (hR : 0 < R) : ∀ᵐ ξ ∂ν, ∀ t,
      (X ξ (min t (χ R ξ))).2 = (Y ξ (min t (χ R ξ))).2 := by
    let τ := χ R
    have hτ : IsStoppingTime ℱ (fun ξ => (τ ξ : WithTop (Icc (0 : ℝ) D.T))) := by
      simpa only [τ,χ,WithTop.coe_min] using (planarPathExit_adapted ℱ X hX R).min
        (planarPathExit_adapted ℱ Y hY R)
    have hbefore (ξ : Ω) (r : ℝ) (hr : r ∈ Ioc 0 D.T) (h : r ≤ (τ ξ).val) :
        ‖X ξ (clamp r)‖ ≤ R ∧ ‖Y ξ (clamp r)‖ ≤ R := by
      exact ⟨norm_le_of_positive_time_before_planar_exit D.pos.le (Ioc_subset_Icc_self hr) hr.1 _ (h.trans (min_le_left _ _)),
        norm_le_of_positive_time_before_planar_exit D.pos.le (Ioc_subset_Icc_self hr) hr.1 _ (h.trans (min_le_right _ _))⟩
    have hS (i : ℝ × ℝ → ℝ) (hi : ∀ z, |i z| ≤ ‖z‖) : ∀ᵐ ξ ∂ν, ∀ t,
        |i (X ξ (min t (τ ξ)))-i (Y ξ (min t (τ ξ)))| ≤ 2*R := by
      filter_upwards [hinit] with ξ h0 t
      let u := min t (τ ξ)
      by_cases h : 0 < u.val
      · have hb := hbefore ξ u.val ⟨h,u.2.2⟩ (min_le_right _ _)
        have hu : clamp u.val = u := Subtype.ext (scalarTimeClamp_value D.T D.pos.le u.val u.2)
        rw [hu] at hb
        exact (abs_sub _ _).trans ((add_le_add ((hi _).trans hb.1) ((hi _).trans hb.2)).trans_eq (by ring))
      · have hu : u = t₀ := Subtype.ext (le_antisymm (le_of_not_gt h) u.2.1)
        change |i (X ξ u)-i (Y ξ u)| ≤ 2*R
        rw [hu,show X ξ t₀ = Y ξ t₀ from h0,sub_self,abs_zero]
        positivity

    let A := P.κ * (P.θ+R) + P.σ * √R
    have hA : 0 ≤ A := by
      have := P.hk
      have := P.hs
      have := P.ht
      unfold A
      positivity
    obtain ⟨Q,hQ,hg⟩ := HasTwoDriverCoordinate.stopped_difference_of_integrable
      (d := pathHorizon D.T) (hT := D.pos) hc (c.row P) Prod.snd continuous_snd
      X Y hX hY _ _ hw.first hw.second
      (fun o => continuous_fst.comp (W o).continuous)
      (fun o => continuous_snd.comp (W o).continuous) hr hx hy (hi X) (hi Y)
      τ hτ (2*R) A (by positivity) hA (hS _ (fun _ => le_max_right _ _)) (by
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
          with z hz ht
        obtain ⟨hu,hv⟩ := hbefore _ _ hz ht
        exact ⟨c.row_bound P (Ioc_subset_Icc_self hz) hu,c.row_bound P (Ioc_subset_Icc_self hz) hv⟩)
    have hT := D.pos
    have hf0 : ∀ᵐ o ∂ν, Q.state (origin D) o = 0 := by
      filter_upwards [hinit] with o ho
      rw [hQ]
      change (X o (min (origin D) (τ o))).2 - (Y o (min (origin D) (τ o))).2 = 0
      erw [min_eq_left (show origin D ≤ τ o from (τ o).2.1),ho,sub_self]
    have hz := scalar_zero D.pos.le (by positivity) (by positivity) Q P.σ hf0 (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hXI,
        Measure.quasiMeasurePreserving_fst.ae hYI,
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
        with z h1 h2 hz
      obtain ⟨hd,hq⟩ := hg z.2 hz z.1
      rw [hd,hq]
      by_cases ht : z.2 ≤ (τ z.1).val
      · have hu : clamp z.2 ≤ τ z.1 :=
          (scalarTimeClamp_value _ _ _ (Ioc_subset_Icc_self hz)).le.trans ht
        simp only [stoppedBracketDensity,indicator_of_mem (show z.2 ∈ Iic (τ z.1).val from ht),
          mul_one,hQ]
        erw [min_eq_left hu]
        exact c.row_gap P (Ioc_subset_Icc_self hz) _ _ (h1 _) (h2 _)
      · simp only [stoppedBracketDensity,indicator_of_notMem
          (show z.2 ∉ Iic (τ z.1).val from ht),mul_zero,le_refl,true_and]
        positivity)
    filter_upwards [hz] with o ho t
    have ht := ho t
    rw [hQ] at ht
    exact sub_eq_zero.mp ht
  have hall : ∀ᵐ ξ ∂ν, ∀ n : ℕ, ∀ t,
      (X ξ (min t (χ (n+1 : ℝ) ξ))).2 = (Y ξ (min t (χ (n+1 : ℝ) ξ))).2 :=
    ae_all_iff.2 (fun n => hstop (n+1 : ℝ) (by positivity))
  filter_upwards [hall] with ξ hξ t
  obtain ⟨NX,hNX⟩ := planarPathAlive_exhausts (X ξ)
  obtain ⟨NY,hNY⟩ := planarPathAlive_exhausts (Y ξ)
  let n := max NX NY
  have hx := planarPathAlive_le_exit D.T D.pos.le (n+1 : ℝ) t (X ξ) (hNX n (le_max_left ..) t)
  have hy := planarPathAlive_le_exit D.T D.pos.le (n+1 : ℝ) t (Y ξ) (hNY n (le_max_right ..) t)
  have hu : min t (χ ((n : ℝ)+1) ξ) = t := min_eq_left (le_min hx hy)
  have he := hξ n t
  rw [hu] at he
  exact he

end
end LSV.Calibration.CIR

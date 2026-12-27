/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CenteredConcentration

/-!
# Identities (41) and (42) beyond separable localizers
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)

variable {g : Sample → ℝ} {w : ℝ × ℝ → ℝ}

open FirstMoment.Projection (timesId timesId_regular multiplier mixed)
variable {f : ℝ → ℝ}

open Tensor (Regular)
open Compensation (Site times past)
open FirstMoment.Projection (v reaction reaction_regular)
variable {u : ℝ → ℝ} {a : ℝ}


theorem supported_late {χ : Site → ℝ} (hk : HasCompactSupport χ)
    (hs : ∀ z ∈ tsupport χ, 0 < z.1) : ∃ a : ℝ, 0 < a ∧ ∀ z ∈ tsupport χ, a ≤ z.1 := by
  by_cases h : (tsupport χ).Nonempty
  · obtain ⟨z,hz,hmin⟩ := IsCompact.exists_isMinOn hk h continuous_fst.continuousOn
    exact ⟨z.1,hs z hz,fun _ hy => hmin hy⟩
  exact ⟨1,one_pos,fun y hy => (h ⟨y,hy⟩).elim⟩

theorem weighted_integrable (F : ∀ n, Step D P μ n) {χ : Site → ℝ} (hc : Continuous χ)
    (hk : HasCompactSupport χ) (hs : ∀ z ∈ tsupport χ, 0 < z.1) :
    Integrable (fun z => χ z^2 * (price F z*v D z)) (base D P μ) := by
  obtain ⟨a,ha,hl⟩ := supported_late hk hs
  obtain ⟨A,hA,hB⟩ := price_estimate F ha
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  refine Integrable.of_bound ((hc.measurable.pow_const 2).mul
    ((F 0).F.q.measurable.mul (Projection.v_meas D))).aestronglyMeasurable
    (C^2*(A*|D.H.hi/2|)) ?_
  filter_upwards [Step.dates] with z hz
  by_cases ht : z ∈ tsupport χ
  · rw [norm_mul,norm_pow,norm_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hC _) 2)
      (mul_le_mul (hB z hz (hl z ht))
        ((Projection.v_bound D (Ioc_subset_Icc_self hz)).trans (le_abs_self _))
        (norm_nonneg _) hA.le) (by positivity) (sq_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport ht,zero_pow (by decide : 2 ≠ 0),zero_mul,norm_zero]
    positivity

theorem full_forty_one (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (hf : Regular f)
    {χ : Site → ℝ} (hc : Continuous χ) (hk : HasCompactSupport χ) (hs : ∀ z ∈ tsupport χ, 0 < z.1) :
    Tendsto (fun n => ∫ z, χ z^2 *
      (weight F (L.centered (R f)) n z * weight F (L.diffusion f) n z) ∂Fisher.plane D.T)
      atTop (𝓝 0) := by
  refine (L.compensation hi f hf _ (weighted_integrable F hc hk hs)).congr fun n => ?_
  rw [((F 0).transfer _).2,Sequence.base_plane]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [weight,diffusion,centered,fluctuation,price]
  ring

theorem decorrelation (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∀ᵐ z ∂base D P μ, ∀ g h : Sample → ℝ,
      L.average (fun a => g a*h a) z = L.average g z * L.average h z := by
  filter_upwards [L.concentration hi] with z hz
  obtain ⟨a,_,he,_⟩ := hz
  intro g h
  simp only [average,he,integral_dirac]

theorem equation_forty_two (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∀ᵐ z ∂base D P μ, ∀ f g : ℝ → ℝ,
      (L.average (fun a => R f a*S g a) z - L.average (R f) z * L.average (S g) z) +
      (L.average (fun a => R g a*S f a) z - L.average (R g) z * L.average (S f) z) = 0 := by
  filter_upwards [L.decorrelation hi] with z hz
  intro f g
  rw [hz,hz,sub_self,sub_self,add_zero]

end Young

end FirstMoment

end
end LSV.Calibration.CIR

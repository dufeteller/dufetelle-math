/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorTests

/-!
# Localization of the reference measure and identification of its weak time derivative
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}

open LogApprox (slab time price current ht hx)
variable {b e : Field} {l : ℝ}

open InteriorFlow
variable {f g : Field}


theorem volume_area (c d : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (slab (Icc c d)) = area c d := by
  have he : slab (Icc c d) = Icc c d ×ˢ (univ : Set ℝ) := by ext; simp [slab]
  rw [he,Measure.volume_eq_prod,← Measure.restrict_prod_eq_prod_univ]

def clip (c d : ℝ) (f : Field) :=
  (slab (Icc c d)).indicator (fun z => U.F.q.q z*f z)

theorem clip_meas (c d : ℝ) (hf : Measurable f) : Measurable (U.clip c d f) :=
  (U.F.q.measurable.mul hf).indicator (measurable_fst measurableSet_Icc)

theorem clip_int (H : Interior D c d) (hf : Measurable f) (hi : Integrable f U.law) :
    Integrable (U.clip c d f) := by
  have hm : MeasurableSet (slab (Icc c d)) := measurable_fst measurableSet_Icc
  rw [clip,integrable_indicator_iff hm,IntegrableOn,volume_area]
  exact U.local_integral H hf hi

abbrev qClip (c d : ℝ) := U.clip c d (fun _ => 1)
abbrev tClip (c d : ℝ) := U.clip c d U.β

theorem qClip_int (H : Interior D c d) : Integrable (U.qClip c d) :=
  U.clip_int H measurable_const U.one_budget.integrable

theorem tClip_int (H : Interior D c d) : Integrable (U.tClip c d) :=
  U.clip_int H U.score.measurable U.beta_int

theorem clipped_time (H : Interior D c d) :
    WeakTime c d (U.qClip c d) (U.tClip c d) := by
  refine weak_time (U.qClip_int H) (U.tClip_int H) ?_
  intro θ φ hθ
  have hs : Ioo c d ⊆ Ioo (0:ℝ) D.T := Ioo_subset_Ioo H.pos.le H.le
  have he := U.score.weak φ θ θ.property.1 θ.property.2 (hθ.trans hs)
  have he' : ∀ᵐ t : ℝ, t ∈ Ioo c d →
      Integrable (fun x => U.β (t,x)) (U.F.Z.Q t : Measure ℝ) := by
    have hh := (ae_restrict_iff' measurableSet_Ioc).mp U.score.first
    filter_upwards [hh] with t ht hu
    exact ht (Ioo_subset_Ioc_self (hs hu))
  have hi (t : ℝ) : Integrable (φ : ℝ → ℝ) (U.F.Z.Q t : Measure ℝ) :=
    φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2
  obtain ⟨K,hK⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [he'] with t ht
    by_cases hu : t ∈ Ioo c d
    · have hq := Score.density_integral U.F.q (Ioo_subset_Ioc_self (hs hu))
        ((ht hu).mul_bdd φ.property.1.continuous.aestronglyMeasurable (ae_of_all _ hK))
      have hm (x : ℝ) : (t,x) ∈ slab (Icc c d) := Ioo_subset_Icc_self hu
      simp only [tClip,clip,indicator_of_mem (hm _),mul_assoc,Score.pair,hq.2]
    simp only [image_eq_zero_of_notMem_tsupport (fun h => hu (hθ h) : t ∉ tsupport
      (θ : ℝ → ℝ)),mul_zero]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  by_cases hu : t ∈ Ioo c d
  · have hq := Score.density_integral U.F.q (Ioo_subset_Ioc_self (hs hu)) (hi t)
    have hm (x : ℝ) : (t,x) ∈ slab (Icc c d) := Ioo_subset_Icc_self hu
    simp only [qClip,clip,indicator_of_mem (hm _),mul_one,Score.priceTest,hq.2]
  have h₀ : t ∉ tsupport (deriv (θ : ℝ → ℝ)) := fun h => hu (hθ (tsupport_deriv_subset h))
  simp only [image_eq_zero_of_notMem_tsupport h₀,mul_zero]

end Quadratic.Construction
end
end LSV.Calibration.CIR

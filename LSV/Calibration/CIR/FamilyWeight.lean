/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CommonConfinement
import LSV.Calibration.CIR.FamilyJoint

/-!
# Uniform quadratic confinement and passage to the density limit
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}

namespace Family
section
variable {reg : Regime} (F : Family D P μ m reg) {n : ℕ} {t x δ R : ℝ}

namespace Narrow
variable {F} (L : F.Narrow) {s : ℝ}
open scoped ContDiff

open LSV.Interval (point measurable_point)
open Sequence.Limit.WeakSolution (secondBudget)
namespace Joint
variable {L} (H : L.Joint)

abbrev pn (L : F.Narrow) (n : ℕ) := F.density (L.σ n)

theorem positive (L : F.Narrow) (n : ℕ) :
    ∀ᵐ z ∂(D.model P).cylinder, 0 ≤ pn L n z := ae_of_all _ (F.U _).h.nonnegative

theorem limit_nonnegative : ∀ᵐ z ∂(D.model P).cylinder, 0 ≤ H.p z := ae_of_all _ H.nonnegative

theorem density_mass (F : Family D P μ m reg) (n : ℕ) :
    (∫ z, F.density n z ∂(D.model P).cylinder) ≤ D.T := by
  let U := F.U n
  have hh : (∫ _ : ℝ, (1:ℝ) ∂(D.model P).clock) = D.T := by
    rw [Model.clock,setIntegral_const,Real.volume_real_Icc_of_le (D.model P).T_pos.le,
      sub_zero,smul_eq_mul,mul_one]
    rfl
  have hu := (D.model P).extended_integrable (p := F.density n) U.h.density.1
  rw [← Model.extended_integral]
  refine (integral_prod _ hu).trans_le ?_
  exact (integral_mono_ae hu.integral_prod_left (integrable_const _)
    (U.good_times.mono fun _ ht => U.plane_mass ht)).trans_eq hh

abbrev weight (F : Family D P μ m reg) := (F.U 0).F.weight

def cap (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) (T : ℝ) :=
  2*T+T*secondBudget P μ

theorem common_weight_bound (n : ℕ) :
    Integrable (fun z => weight F z*F.density n z) (D.model P).cylinder ∧
    (∫ z, weight F z*F.density n z ∂(D.model P).cylinder) ≤ (F.U 0).F.totalBudget := by
  rw [weight,← (F.U 0).expense_eq]
  exact ⟨(F.U n).expense_int,(F.U n).common_bound (F.U 0) rfl⟩

theorem common_weight_budget :
    Integrable (fun z => weight F z * H.p z) (D.model P).cylinder ∧
      (∫ z, weight F z * H.p z ∂(D.model P).cylinder) ≤ (F.U 0).F.totalBudget := by
  obtain ⟨ns,_,hae⟩ := LSV.exists_subsequence_ae_of_L1 _ _ H.density.2.1
    H.density.1 H.density.2.2
  exact LSV.nonnegative_fatou_bound (fun n z => weight F z * F.density (L.σ (ns n)) z)
    _ _ (fun n => (common_weight_bound (F := F) _).1)
    ((F.U 0).F.weight_measurable.mul H.measurable).aestronglyMeasurable
    (fun n => ae_of_all _ fun z => mul_nonneg (abs_nonneg _) ((F.U _).h.nonnegative z))
    (ae_of_all _ fun z => mul_nonneg (abs_nonneg _) (H.nonnegative z))
    (fun n => (common_weight_bound (F := F) _).2) (hae.mono fun z hz => hz.const_mul (weight F z))
end Joint
end Narrow
end

namespace Narrow.Joint
variable {F : Family D P μ m} {L : F.Narrow} (H : L.Joint)
variable (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ)))

include hi in
theorem weight_bound (n : ℕ) :
    Integrable (fun z => weight F z*F.density n z) (D.model P).cylinder ∧
    (∫ z, weight F z*F.density n z ∂(D.model P).cylinder) ≤ cap P μ D.T := by
  have hh (z : Cylinder) : weight F z*F.density n z =
      2*F.density n z+z.2^2*F.density n z := by
    rw [weight,Sequence.weight,(F.U 0).confinement]
    change |2+z.2^2| * F.density n z = _
    rw [abs_of_pos (by positivity),add_mul]
  have h₀ : Integrable (F.density n) (D.model P).cylinder := (F.U n).h.density.1
  obtain ⟨h₁,h₂⟩ := (F.U n).solution.cylinder_second (F.U n).core hi
  simp_rw [hh]
  refine ⟨(h₀.const_mul 2).fun_add h₁,?_⟩
  rw [integral_add (h₀.const_mul _) h₁,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (density_mass F n) (by norm_num)) h₂

include hi in
theorem weight_budget :
    Integrable (fun z => weight F z * H.p z) (D.model P).cylinder ∧
      (∫ z, weight F z * H.p z ∂(D.model P).cylinder) ≤ cap P μ D.T := by
  obtain ⟨ns,_,hae⟩ := LSV.exists_subsequence_ae_of_L1 _ _ H.density.2.1
    H.density.1 H.density.2.2
  exact LSV.nonnegative_fatou_bound (fun n z => weight F z * F.density (L.σ (ns n)) z)
    _ _ (fun n => (weight_bound (F := F) hi _).1)
    ((F.U 0).F.weight_measurable.mul H.measurable).aestronglyMeasurable
    (fun n => ae_of_all _ fun z => mul_nonneg (abs_nonneg _) ((F.U _).h.nonnegative z))
    (ae_of_all _ fun z => mul_nonneg (abs_nonneg _) (H.nonnegative z))
    (fun n => (weight_bound (F := F) hi _).2) (hae.mono fun z hz => hz.const_mul (weight F z))
end Narrow.Joint

end Family

end Regularization

end
end LSV.Calibration.CIR

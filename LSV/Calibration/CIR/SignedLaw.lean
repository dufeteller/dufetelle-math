/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceOccupation
import LSV.Calibration.CIR.LogWeight
import LSV.Calibration.CIR.RankDensity

/-!
# The weighted price measure of Section 10 on the approximating sequence
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open V5.Parabolic (Field)


def prices := Fisher.occupation D.T F.Z.Q F.equation.1
def paid := F.prices.withDensity (fun z => ENNReal.ofReal (z.1^F.m))

theorem base_plane (D : Market) (P : Parameters) :
    (D.model P).base = Fisher.plane D.T := by
  have he : (D.model P).clock = volume.restrict (Ioc 0 D.T) :=
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  rw [Model.base_eq,he]
  rfl

theorem prices_ac : F.prices ≪ (D.model P).base := by
  rw [prices,Fisher.occupation_eq F.q,base_plane]
  exact withDensity_absolutelyContinuous _ _

theorem paid_ac : F.paid ≪ F.prices := withDensity_absolutelyContinuous _ _

theorem price_dates : ∀ᵐ z ∂F.prices, z.1 ∈ Ioc 0 D.T := by
  apply F.prices_ac.ae_le
  rw [base_plane]
  exact Fisher.dates _

theorem paid_eq :
    F.paid = LogApprox.law (LogApprox.clock D.T F.m) F.q.q := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (t^F.m)) :=
    (measurable_id.pow_const F.m).ennreal_ofReal
  have hn : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (z.1^F.m)) :=
    hm.comp measurable_fst
  unfold paid prices LogApprox.law LogApprox.plane LogApprox.clock
  simp only [Real.rpow_natCast]
  rw [Fisher.occupation_eq F.q,prod_withDensity_left hm,
    ← withDensity_mul _ F.q.measurable.ennreal_ofReal hn,
    ← withDensity_mul _ hn F.q.measurable.ennreal_ofReal,mul_comm]
  rfl

theorem paid_transfer (g : Field) :
    (Integrable g F.paid ↔ Integrable (fun z => z.1^F.m*g z) F.prices) ∧
    (∫ z, g z ∂F.paid) = ∫ z, z.1^F.m*g z ∂F.prices := by
  have hm := (measurable_fst.pow_const F.m).aemeasurable (μ := F.prices)
  have hn := F.price_dates.mono fun z hz => pow_nonneg hz.1.le F.m
  rw [paid,integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),integral_withDensity_ofReal _ _ hm hn]
  refine ⟨integrable_congr ?_,rfl⟩
  filter_upwards [hn] with z hz
  simp only [smul_eq_mul,ENNReal.toReal_ofReal hz]

theorem price_integral {g : Field} (hi : Integrable g F.prices) :
    IntegrableOn (fun s => ∫ x, g (s,x) ∂(F.Z.Q s : Measure ℝ)) (Ioc 0 D.T) ∧
    (∫ z, g z ∂F.prices) = ∫ s in Ioc 0 D.T, ∫ x, g (s,x) ∂(F.Z.Q s : Measure ℝ) :=
  ⟨hi.integral_compProd,Measure.integral_compProd hi⟩
theorem price_bound {g : Field} {f : ℝ → ℝ} (hm : Measurable g)
    (hi : IntegrableOn f (Ioc 0 D.T))
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 D.T),
      (∀ x, 0 ≤ g (t,x)) ∧ Integrable (fun x => g (t,x)) (F.Z.Q t : Measure ℝ) ∧
        (∫ x, g (t,x) ∂(F.Z.Q t : Measure ℝ)) ≤ f t) :
    Integrable g F.prices ∧ (∫ z, g z ∂F.prices) ≤ ∫ t in Ioc 0 D.T, f t := by
  have hj : Integrable g F.prices := by
    refine (Measure.integrable_compProd_iff hm.aestronglyMeasurable).mpr
      ⟨h.mono fun t ht => ht.2.1,hi.mono' ?_ ?_⟩
    · exact (hm.norm.stronglyMeasurable.integral_kernel_prod_right' (κ := narrowContinuousKernel F.Z.Q F.equation.1)).aestronglyMeasurable
    filter_upwards [h] with t ht
    change ‖∫ x, ‖g (t,x)‖ ∂(F.Z.Q t : Measure ℝ)‖ ≤ _
    simp only [Real.norm_of_nonneg (ht.1 _),Real.norm_of_nonneg (integral_nonneg ht.1)]
    exact ht.2.2
  obtain ⟨hh,he⟩ := F.price_integral hj
  exact ⟨hj,he.trans_le (integral_mono_ae hh hi (h.mono fun _ ht => ht.2.2))⟩

theorem paid_score {β : Field} (hβ : Score.TimeScore D.T F.Z.Q β) :
    MemLp β 2 F.paid := by
  rw [memLp_two_iff_integrable_sq hβ.measurable.aestronglyMeasurable,
    (F.paid_transfer _).1]
  refine (F.price_bound (g := fun z => z.1^F.m * β z^2) ((measurable_fst.pow_const F.m).mul (hβ.measurable.pow_const 2))
    (Score.raise_power F.power hβ.budget) ?_).1
  filter_upwards [hβ.fibre,ae_restrict_mem measurableSet_Ioc] with t ht hs
  refine ⟨fun x => mul_nonneg (pow_nonneg hs.1.le _) (sq_nonneg _),ht.const_mul (t^F.m),?_⟩
  rw [integral_const_mul]
  exact le_rfl

end Sequence
end
end LSV.Calibration.CIR

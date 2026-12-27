/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyCompact

/-!
# Uniform time modulus for arbitrary compact smooth joint observables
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


open V5 (Tests.value)

theorem rank_total_bound (n : ℕ) (g : smoothCompactTests) (t : D.Time) :
    ‖(D.model P).total ((D.data P).current (F.density n) g) t‖ ≤ Stage.envelope P D g := by
  let f (x : ℝ) := (F.A n).generator D F.m g (t,F.dual n t,x)
  have he : ‖∫ x, f x ∂(F.Z.Q t : Measure ℝ)‖ ≤ Stage.envelope P D g := by
    simpa only [probReal_univ,mul_one] using! norm_integral_le_of_norm_le_const
      (μ := (F.Z.Q t : Measure ℝ)) (f := f)
      (ae_of_all _ fun x => (F.A n).generator_bound D F.m g (t,F.dual n t,x))
  refine le_trans (le_of_eq (congrArg norm ?_)) he
  have hq : Measurable (fun x => F.q.q (t,x)) :=
    F.q.measurable.comp (measurable_const.prodMk measurable_id)
  rw [← F.q.law _ t.2,integral_withDensity_ofReal _ _ hq.aemeasurable
    (ae_of_all _ fun x => (F.q.positive _ t.2 x).le),Model.total]
  symm
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [f]
  rw [((F.A n).generator_eq D F.m g _).2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [F.action_fibre n _ t x y hy,F.density_eq n t.2 _ hy,mul_assoc]
  rfl

namespace Limit
variable {F} (h : F.Limit)

theorem observable_bound (hφ : V5.Tests.Core φ) (g : smoothCompactTests) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    dist (V5.Tests.value g (h.ν t)) (V5.Tests.value g (h.ν s)) ≤ Stage.envelope P D g*(t-s) := by
  have ht' : t ∈ Icc 0 D.T := ⟨hs.trans hst,ht⟩
  have hs' : s ∈ Icc 0 D.T := ⟨hs,hst.trans ht⟩
  rw [h.balance hφ g ht',h.balance hφ g hs',← h.rhs_eq g ht',← h.rhs_eq g hs',
    V5.Data.rhs,V5.Data.rhs,dist_add_left]
  refine le_of_tendsto (((h.current g).primitive.tendsto_at ht').dist
    ((h.current g).primitive.tendsto_at hs')) ?_
  refine Eventually.of_forall fun j => ?_
  let f := (D.model P).total ((D.data P).current (F.density (h.σ j)) g)
  have hi : IntegrableOn f (Icc 0 D.T) :=
    (D.model P).total_integrable ((h.current g).2.1 j)
  have he : (∫ r in Ioc 0 t, f r)-(∫ r in Ioc 0 s, f r) = ∫ r in Ioc s t, f r := by
    have hu := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs |>.mpr
        (hi.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs'.2))))
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst |>.mpr
        (hi.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs ht))))
    rw [intervalIntegral.integral_of_le hs,intervalIntegral.integral_of_le hst,
      intervalIntegral.integral_of_le ht'.1] at hu
    exact sub_eq_of_eq_add' hu.symm
  change dist (∫ r in Ioc 0 t, f r) (∫ r in Ioc 0 s, f r) ≤ _
  rw [dist_eq_norm,he]
  have hb : ∀ᵐ r ∂volume.restrict (Ioc s t), ‖f r‖ ≤ Stage.envelope P D g :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => F.rank_total_bound _ g
      ⟨r,Ioc_subset_Ioc hs ht hr⟩
  have hh := norm_integral_le_of_norm_le_const hb
  rwa [Measure.real,Measure.restrict_apply_univ,← Measure.real,volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hst)] at hh

end Limit

end Sequence

end
end LSV.Calibration.CIR

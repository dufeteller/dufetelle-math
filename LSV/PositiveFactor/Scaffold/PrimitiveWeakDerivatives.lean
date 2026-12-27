/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.LogDerivativeNullTransport

/-! discharge the three weak identities from P2–P4 via Fubini,
local AC and the actual AE physical derivatives. This is the intended
primitive source construction, not an extra assumption. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston OriginalLSVCoefficientValues

/-- Fubini for time and positive factor, also for non-Borel predicates:
`ae_ae_of_ae_prod` uses a measurable null cover. -/
theorem positive_physical_bound_slices (T : ℝ) (p : ℝ×ℝ → Prop)
    (h : ∀ᵐ w ∂volume.restrict {w : ℝ×ℝ | w.1 ∈ Icc 0 T ∧ 0 < w.2}, p w) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), p (t,y) := by
  have hm : MeasurableSet {w : ℝ×ℝ | w.1 ∈ Icc 0 T ∧ 0 < w.2} :=
    (measurableSet_Icc.preimage measurable_fst).inter (measurableSet_Ioi.preimage measurable_snd)
  have h' := (ae_restrict_iff' hm).mp h
  rw [Measure.volume_eq_prod ℝ ℝ] at h'
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod h'),ae_restrict_mem measurableSet_Icc] with t ht hT
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact ht.mono (fun y hy hypos => hy ⟨hT,hypos⟩)

/-- Fubini first in time, then in price, then in the positive factor. -/
theorem positive_physical_planar_bound_slices (T : ℝ) (p : CoefficientSpace → Prop)
    (h : ∀ᵐ w ∂volume.restrict {w : CoefficientSpace | w.1 ∈ Icc 0 T ∧ 0 < w.2.2}, p w) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂volume,
      ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), p (t,(x,y)) := by
  have hm : MeasurableSet {w : CoefficientSpace | w.1 ∈ Icc 0 T ∧ 0 < w.2.2} :=
    (measurableSet_Icc.preimage measurable_fst).inter (measurableSet_Ioi.preimage measurable_snd.snd)
  have h' := (ae_restrict_iff' hm).mp h
  rw [Measure.volume_eq_prod ℝ (ℝ×ℝ),Measure.volume_eq_prod ℝ ℝ] at h'
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod h'),ae_restrict_mem measurableSet_Icc] with t ht hT
  filter_upwards [Measure.ae_ae_of_ae_prod ht] with x hx
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact hx.mono (fun y hy hypos => hy ⟨hT,hypos⟩)

/-- The locally Lipschitz rho sections are obtained outside a set of
(time, price) measure zero, without any price regularity. -/
theorem positive_time_price_slices (T : ℝ) (p : ℝ×ℝ → Prop)
    (h : ∀ᵐ w ∂volume.restrict {w : ℝ×ℝ | w.1 ∈ Icc 0 T}, p w) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂volume, p (t,x) := by
  have h' := (ae_restrict_iff' (measurableSet_Icc.preimage measurable_fst)).mp h
  rw [Measure.volume_eq_prod ℝ ℝ] at h'
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod h'),ae_restrict_mem measurableSet_Icc] with t ht hT
  exact ht.mono (fun x hx => hx hT)

variable {a : LocalVariance} {P : PositiveParameters} {F : PositiveInput a P}

theorem PositiveDirectionalValues.weak_eta (V : PositiveDirectionalValues F) (n : ℕ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 a.T),
      HasWeakScalarDerivative (fun z => F.logEta n (t,z)) (fun z => V.etaY n (t,z)) := by
  have hB := positive_physical_bound_slices a.T
    (fun w => |w.2*deriv (fun y => F.s (w.1,y)) w.2| ≤ P.L*(1+w.2^P.d)) F.P2_derivative
  filter_upwards [F.P2_lipschitz,hB] with t hl hb
  have hgood := positive_section_log_good P (fun y => F.s (t,y)) hl hb
  apply positive_local_ac_weak
  · intro l u hlu
    exact positive_log_eta_local_ac _ hl (epsilon n) (epsilon_pos n) l u hlu
  · intro l u hlu
    filter_upwards [ae_restrict_of_ae hgood] with z hz
    exact V.etaY_agree n t z _ hz.1 hz.2

theorem PositiveDirectionalValues.weak_ell (V : PositiveDirectionalValues F) :
    ∀ᵐ t ∂volume.restrict (Icc 0 a.T),
      HasWeakDirectionalDerivative (fun z => F.logV (t,z)) (fun z => V.ellY (t,z)) (0,1) := by
  have hB := positive_physical_bound_slices a.T
    (fun w => |w.2*deriv (fun y => Real.log (F.v (w.1,y))) w.2| ≤ P.L*(1+w.2^P.d)) F.P3_derivative
  filter_upwards [F.P3_lipschitz,hB,ae_restrict_mem measurableSet_Icc] with t hl hb ht
  have hgood := positive_section_log_good P (fun y => Real.log (F.v (t,y))) hl hb
  have hfi : LocallyIntegrable (fun z : ℝ×ℝ => F.logV (t,z)) volume :=
    (F.logV_price_weak_zero t ht).1
  have hDi : LocallyIntegrable (fun z : ℝ×ℝ => V.ellY (t,z)) volume := by
    apply positive_planar_local_of_bound _ (V.ellY_measurable.comp (measurable_const.prodMk measurable_id))
      P.derivativeEnvelope (by unfold PositiveParameters.derivativeEnvelope; fun_prop) P.derivativeEnvelope_nonneg
    exact fun z => V.Ly_bound (t,z.2)
  apply sectionwise_factor_weak_derivative _ _ hfi hDi
  apply ae_of_all
  intro x
  apply positive_local_ac_weak
  · intro l u hlu
    simp_rw [F.logV_eq_log_sub t ht x]
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => F.c0 t) l u :=
      (show ContDiff ℝ 1 (fun _ : ℝ => F.c0 t) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval
    exact (positive_log_local_ac _ hl l u hlu).fun_sub hc
  · intro l u hlu
    filter_upwards [ae_restrict_of_ae hgood] with z hz
    exact V.ellY_agree t ht x z _ hz.1 hz.2

theorem PositiveDirectionalValues.weak_rho (V : PositiveDirectionalValues F) :
    ∀ᵐ t ∂volume.restrict (Icc 0 a.T),
      HasWeakDirectionalDerivative (fun z => F.logRho (t,z)) (fun z => V.Ry (t,z)) (0,1) := by
  have hL := positive_time_price_slices a.T
    (fun w => PositiveLocalLipschitz (fun y => F.rho (w.1,(w.2,y)))) F.P4_lipschitz
  have hB := positive_physical_planar_bound_slices a.T
    (fun w => |w.2.2*deriv (fun y => F.rho (w.1,(w.2.1,y))) w.2.2| ≤ P.L*(1+w.2.2^P.d)) F.P4_derivative
  filter_upwards [hL,hB,ae_restrict_mem measurableSet_Icc] with t hl hb ht
  have hfi : LocallyIntegrable (fun z : ℝ×ℝ => F.logRho (t,z)) volume := by
    apply positive_planar_local_of_bound _ ((F.coefficients 0).rho_measurable.comp (measurable_const.prodMk measurable_id))
      (fun _ => P.rhoStar) continuous_const (fun _ => P.rhoStar_nonneg)
    exact fun z => F.P4_values t ht z.1 _ (Real.exp_pos _)
  have hDi : LocallyIntegrable (fun z : ℝ×ℝ => V.Ry (t,z)) volume := by
    apply positive_planar_local_of_bound _ (V.Ry_measurable.comp (measurable_const.prodMk measurable_id))
      P.derivativeEnvelope (by unfold PositiveParameters.derivativeEnvelope; fun_prop) P.derivativeEnvelope_nonneg
    exact fun z => V.Ry_bound (t,z)
  apply sectionwise_factor_weak_derivative _ _ hfi hDi
  filter_upwards [hl,hb] with x hx hxb
  have hgood := positive_section_log_good P (fun y => F.rho (t,(x,y))) hx hxb
  apply positive_local_ac_weak
  · intro l u hlu
    exact positive_log_local_ac _ hx l u hlu
  · intro l u hlu
    filter_upwards [ae_restrict_of_ae hgood] with z hz
    exact V.rhoY_agree t x z _ hz.1 hz.2

/-- Discharge all three source identities with the same constructed fields. -/
theorem PositiveDirectionalValues.weak (V : PositiveDirectionalValues F) : PositiveDirectionalWeak V :=
  ⟨V.weak_eta,V.weak_ell,V.weak_rho⟩

/-- Target of the open obligation in lot G: only primitive inputs. -/
def PositiveInput.sourceDerivatives (F : PositiveInput a P) (n : ℕ) : (F.coefficients n).ClassicalSourceDerivatives :=
  F.directionalValues.sourceRecord F.directionalValues.weak n

theorem PositiveInput.sourceDerivatives_price_zero (F : PositiveInput a P) (n : ℕ) (w : CoefficientSpace) :
    (F.sourceDerivatives n).ellX w = 0 := rfl

theorem PositiveInput.primitive_source_budget (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      (∫ w, positiveLogEntropyH (F.coefficients n) (F.sourceDerivatives n) w *
        (F.selected law I F.sourceDerivatives n).curve.density w
        ∂(compactTimeMeasure a.T).prod (volume : Measure (ℝ×ℝ))) ≤ B :=
  F.directionalValues.sourceRecord_integrated F.directionalValues.weak law I

end
end LSV.PositiveFactor.Scaffold

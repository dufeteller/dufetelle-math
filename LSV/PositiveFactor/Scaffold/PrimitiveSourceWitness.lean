/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveEntropyPointwise
import LSV.PositiveFactor.Scaffold.PrimitiveHIntegration

/-! construct the G0 source record from the explicit fields and
three remaining spatial weak identities. The price derivative and all
fixed-index growth bounds are derived, not additional premises. -/
open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston OriginalLSVCoefficientValues
variable {a : LocalVariance} {P : PositiveParameters} {F : PositiveInput a P}

theorem PositiveParameters.derivative_envelope_gaussian (P : PositiveParameters) (z e : ℝ) (he : 0 < e) :
    P.derivativeEnvelope z ≤ (2*P.L*Real.exp (P.d^2/(4*e)))*Real.exp (e*z^2) := by
  have hb : P.d*max z 0 ≤ P.d*|z| := mul_le_mul_of_nonneg_left
    (max_le (le_abs_self z) (abs_nonneg z)) P.d_nonneg
  calc
    _ ≤ (2*P.L)*Real.exp (P.d*max z 0) := P.derivative_envelope_upper z
    _ ≤ (2*P.L)*Real.exp (P.d*|z|) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (by linarith [P.L_nonneg])
    _ ≤ (2*P.L)*(Real.exp (P.d^2/(4*e))*Real.exp (e*z^2)) :=
      mul_le_mul_of_nonneg_left (positive_exp_linear_gaussian P.d z e he) (by linarith [P.L_nonneg])
    _ = _ := by ring

theorem PositiveDirectionalValues.etaY_abs (V : PositiveDirectionalValues F) (n : ℕ)
    (t : ℝ) (ht : t ∈ Icc 0 a.T) (z : ℝ) :
    |V.etaY n (t,z)| ≤ (P.derivativeEnvelope z+P.sPlus/2)/Real.sqrt (epsilon n) := by
  let y := Real.exp z
  let s := F.s (t,y)
  let q := Real.sqrt (y+epsilon n)
  let q0 := Real.sqrt (epsilon n)
  have hy : 0 < y := Real.exp_pos _
  have hε := epsilon_pos n
  have hq : 0 < q := Real.sqrt_pos.mpr (add_pos hy hε)
  have hq0 : 0 < q0 := Real.sqrt_pos.mpr hε
  have hq2 : q^2=y+epsilon n := Real.sq_sqrt (add_pos hy hε).le
  have hqle : q0 ≤ q := Real.sqrt_le_sqrt (le_add_of_nonneg_left hy.le)
  have hs : 0 < s := F.s_pos t ht y hy
  have hS : s ≤ P.sPlus := (F.P2_values t ht y hy).2
  have hc : s*y/(2*q^2) ≤ P.sPlus/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*q^2)).mpr
    have hb : s*y ≤ P.sPlus*y := mul_le_mul_of_nonneg_right hS hy.le
    rw [hq2]
    nlinarith only [hb,mul_nonneg P.sPlus_pos.le hε.le]
  have hc0 : 0 ≤ s*y/(2*q^2) := by positivity
  have hrew : V.etaY n (t,z) = (V.Sy (t,z)-s*y/(2*q^2))/q := by
    change V.Sy (t,z)/q-s*y/(2*q^3)=_
    field_simp [hq.ne'] <;> ring
  rw [hrew,abs_div,abs_of_pos hq]
  calc
    _ ≤ (|V.Sy (t,z)|+|s*y/(2*q^2)|)/q := div_le_div_of_nonneg_right (abs_sub _ _) hq.le
    _ ≤ (P.derivativeEnvelope z+P.sPlus/2)/q := by
      rw [abs_of_nonneg hc0]
      exact div_le_div_of_nonneg_right (add_le_add (V.Sy_bound (t,z)) hc) hq.le
    _ ≤ _ := div_le_div_of_nonneg_left (add_nonneg (P.derivativeEnvelope_nonneg z) (by linarith [P.sPlus_pos])) hq0 hqle

theorem PositiveDirectionalValues.etaY_growth_bound (V : PositiveDirectionalValues F) (n : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 a.T, ∀ z, |V.etaY n (t,z)| ≤ C*Real.exp (e*z^2) := by
  let K := 2*P.L*Real.exp (P.d^2/(4*e))
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) P.L_nonneg) (Real.exp_pos _).le
  have hq : 0 < Real.sqrt (epsilon n) := Real.sqrt_pos.mpr (epsilon_pos n)
  refine ⟨(K+P.sPlus/2)/Real.sqrt (epsilon n),div_nonneg (add_nonneg hK (by linarith [P.sPlus_pos])) hq.le,?_⟩
  intro t ht z
  have h1 : 1 ≤ Real.exp (e*z^2) := Real.one_le_exp (mul_nonneg he.le (sq_nonneg _))
  calc
    _ ≤ (P.derivativeEnvelope z+P.sPlus/2)/Real.sqrt (epsilon n) := V.etaY_abs n t ht z
    _ ≤ ((K+P.sPlus/2)*Real.exp (e*z^2))/Real.sqrt (epsilon n) := by
      apply div_le_div_of_nonneg_right _ hq.le
      have h := P.derivative_envelope_gaussian z e he
      change P.derivativeEnvelope z ≤ K*Real.exp (e*z^2) at h
      nlinarith only [h,mul_nonneg (show 0 ≤ P.sPlus/2 by linarith [P.sPlus_pos]) (sub_nonneg.mpr h1)]
    _ = _ := by ring

/-- The log-variance's price derivative is zero on every time section of
[0,T], including times at which the factor section is exceptional. -/
theorem PositiveInput.logV_price_weak_zero (F : PositiveInput a P) (t : ℝ) (ht : t ∈ Icc 0 a.T) :
    HasWeakDirectionalDerivative (fun z => F.logV (t,z)) (fun _ => 0) (1,0) := by
  obtain ⟨C,hC,hb⟩ := F.logV_subquadratic 1 zero_lt_one
  have hm : Measurable (fun z : ℝ×ℝ => F.logV (t,z)) :=
    (F.coefficients 0).ell_measurable.comp (measurable_const.prodMk measurable_id)
  have hc : Continuous (fun z : ℝ×ℝ => C+z.2^2) := by fun_prop
  have hi : LocallyIntegrable (fun z : ℝ×ℝ => F.logV (t,z)) volume := by
    apply hc.locallyIntegrable.mono hm.aestronglyMeasurable
    exact ae_of_all _ (fun z => by
      simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (add_nonneg hC (sq_nonneg _))] using hb t ht z.1 z.2)
  exact positive_log_variance_price_zero (fun z => F.logV (t,(0,z))) hi

/-- Exactly the three weak identities still to be obtained from local AC,
AE agreement, null transport and Fubini. Not a primitive hypothesis. -/
structure PositiveDirectionalWeak (V : PositiveDirectionalValues F) : Prop where
  eta : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Icc 0 a.T),
    HasWeakScalarDerivative (fun y => F.logEta n (t,y)) (fun y => V.etaY n (t,y))
  ell : ∀ᵐ t ∂volume.restrict (Icc 0 a.T),
    HasWeakDirectionalDerivative (fun z => F.logV (t,z)) (fun z => V.ellY (t,z)) (0,1)
  rho : ∀ᵐ t ∂volume.restrict (Icc 0 a.T),
    HasWeakDirectionalDerivative (fun z => F.logRho (t,z)) (fun z => V.Ry (t,z)) (0,1)

/-- Construct the actual source record with no source or growth assumptions. -/
def PositiveDirectionalValues.sourceRecord (V : PositiveDirectionalValues F)
    (W : PositiveDirectionalWeak V) (n : ℕ) : (F.coefficients n).ClassicalSourceDerivatives where
  etaY := V.etaY n
  ellX := fun _ => 0
  ellY := V.ellY
  rhoY := V.Ry
  etaY_measurable := V.etaY_measurable n
  ellX_measurable := measurable_const
  ellY_measurable := V.ellY_measurable
  rhoY_measurable := V.Ry_measurable
  etaY_growth := by
    intro e he
    obtain ⟨C,hC,hb⟩ := V.etaY_growth_bound n e he
    refine ⟨C,hC,?_⟩
    filter_upwards [ae_restrict_mem (measurableSet_Icc.preimage measurable_fst)] with w hw
    exact hb w.1 hw w.2
  ellX_growth := by
    intro e he
    exact ⟨0,le_rfl,ae_of_all _ (fun _ => by simp)⟩
  ellY_growth := by
    intro e he
    refine ⟨2*P.L*Real.exp (P.d^2/(4*e)),by have := P.L_nonneg; positivity,?_⟩
    exact ae_of_all _ (fun w => (V.Ly_bound (w.1,w.2.2)).trans (P.derivative_envelope_gaussian w.2.2 e he))
  rhoY_growth := by
    intro e he
    refine ⟨2*P.L*Real.exp (P.d^2/(4*e)),by have := P.L_nonneg; positivity,?_⟩
    exact ae_of_all _ (fun w => (V.Ry_bound w).trans (P.derivative_envelope_gaussian w.2.2 e he))
  etaY_weak := W.eta n
  ellX_weak := (ae_restrict_mem measurableSet_Icc).mono (fun t ht => F.logV_price_weak_zero t ht)
  ellY_weak := W.ell
  rhoY_weak := W.rho

theorem PositiveDirectionalValues.sourceRecord_price_zero (V : PositiveDirectionalValues F)
    (W : PositiveDirectionalWeak V) (n : ℕ) (w : CoefficientSpace) :
    (V.sourceRecord W n).ellX w = 0 := rfl

theorem PositiveDirectionalValues.sourceRecord_entropy_bound (V : PositiveDirectionalValues F)
    (W : PositiveDirectionalWeak V) (n : ℕ) :
    ∀ᵐ w ∂(compactTimeMeasure a.T).prod (volume : Measure (ℝ×ℝ)),
      positiveLogEntropyH (F.coefficients n) (V.sourceRecord W n) w ≤
        P.entropyEnvelopeConstant*(1+Real.exp ((1+2*P.lambda)*w.2.2)+
          Real.exp ((2*P.d)*w.2.2)+Real.exp (-1*w.2.2)+epsilon n*Real.exp (-2*w.2.2)) := by
  have ht : ∀ᵐ t ∂compactTimeMeasure a.T, t ∈ Icc 0 a.T := ae_restrict_mem measurableSet_Icc
  have hT : ∀ᵐ w ∂(compactTimeMeasure a.T).prod (volume : Measure (ℝ×ℝ)), w.1 ∈ Icc 0 a.T :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr
      (ht.mono (fun t ht => ae_of_all _ (fun _ => ht)))
  filter_upwards [hT] with w hw
  exact V.entropyH_bound n w hw

theorem PositiveDirectionalValues.sourceRecord_integrated (V : PositiveDirectionalValues F)
    (W : PositiveDirectionalWeak V) (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      (∫ w, positiveLogEntropyH (F.coefficients n) (V.sourceRecord W n) w *
        (F.selected law I (V.sourceRecord W) n).curve.density w
        ∂(compactTimeMeasure a.T).prod (volume : Measure (ℝ×ℝ))) ≤ B :=
  F.selected_H_integrated_of_pointwise law I (V.sourceRecord W) P.entropyEnvelopeConstant
    P.entropyEnvelopeConstant_nonneg (V.sourceRecord_entropy_bound W)

end
end LSV.PositiveFactor.Scaffold

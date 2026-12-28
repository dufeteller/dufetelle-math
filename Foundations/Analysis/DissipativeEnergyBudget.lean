/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.IntegratedDissipativeEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Positivity

/-! Explicit bounds for a dissipative energy inequality with source and lower-order terms. -/

open MeasureTheory Set intervalIntegral

namespace DufetelleMath.Analysis

/-- Absorb the mixed terms in the energy inequality with the constant
used in the zero-trace estimate of Appendix A. -/
theorem dissipative_energy_absorb_budget {K g A D F e : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g)
    (h : e / 2 + g * D ^ 2 ≤ K * (A ^ 2 + A * D + (A + D) * F)) :
    e + g * D ^ 2 ≤ 4 * (K + K ^ 2 / g + 1) * (A ^ 2 + F ^ 2) := by
  let k := K ^ 2 / g
  have hk : 0 ≤ k := div_nonneg (sq_nonneg K) hg.le
  have hm : 2 * K * (A + F) * D ≤ g * D ^ 2 + k * (A + F) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hg).mp
    have eₖ : g * k = K ^ 2 := by dsimp only [k]; field_simp
    rw [mul_add g, ← mul_assoc g k, eₖ]
    nlinarith only [sq_nonneg (g * D - K * (A + F))]
  have hf : 2 * K * (A * F) ≤ K * (A ^ 2 + F ^ 2) := by
    nlinarith only [mul_nonneg hK (sq_nonneg (A - F))]
  have hf' : k * (A + F) ^ 2 ≤ 2 * k * (A ^ 2 + F ^ 2) := by
    nlinarith only [mul_nonneg hk (sq_nonneg (A - F))]
  change e + g * D ^ 2 ≤ 4 * (K + k + 1) * (A ^ 2 + F ^ 2)
  nlinarith only [h, hm, hf, hf', mul_nonneg hK (sq_nonneg A),
    mul_nonneg hK (sq_nonneg F), mul_nonneg hk (sq_nonneg A),
    mul_nonneg hk (sq_nonneg F), sq_nonneg A, sq_nonneg F]

/-- At zero trace, explicit uniform and integrated bounds follow from the
weighted energy inequality and the comparison of the weighted energy to
the square of the state norm. -/
theorem dissipative_energy_bounds_of_budget {T K g P : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hg : 0 < g) (hP : 0 < P) (E A D F : ℝ → ℝ)
    (cE : ContinuousOn E (Icc 0 T)) (cD : ContinuousOn D (Icc 0 T)) (cF : ContinuousOn F (Icc 0 T))
    (hzero : E 0 = 0) (hE : ∀ t ∈ Icc 0 T, A t ^ 2 ≤ P * E t)
    (hbal : ∀ t ∈ Ioo 0 T, ∃ e, HasDerivAt E e t ∧
      e / 2 + g * D t ^ 2 ≤ K * (A t ^ 2 + A t * D t + (A t + D t) * F t)) :
    let L := 4 * (K + K ^ 2 / g + 1)
    let S := L * Real.exp (L * P * T)
    (∀ t ∈ Icc 0 T, A t ^ 2 ≤ P * S * (∫ t in (0 : ℝ)..T, F t ^ 2)) ∧
    (∫ t in (0 : ℝ)..T, D t ^ 2) ≤ L * (1 + T * P * S) *
      (∫ t in (0 : ℝ)..T, F t ^ 2) / g := by
  intro L S
  let a := L * P
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have ha : 0 ≤ a := mul_nonneg hL hP.le
  have hET (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ E t := by
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hE t ht)) hP
  have htime := dissipative_energy_le hT E (fun t => D t ^ 2) (fun t => F t ^ 2)
    ha hg.le hL cE (cD.fun_pow 2) (cF.fun_pow 2) (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun t ht => by
      obtain ⟨e,he,hb⟩ := hbal t ht
      refine ⟨e,he,(dissipative_energy_absorb_budget hK hg hb).trans ?_⟩
      change L * (A t ^ 2 + F t ^ 2) ≤ (L * P) * E t + L * F t ^ 2
      rw [mul_add L, mul_assoc L P]
      exact add_le_add (mul_le_mul_of_nonneg_left (hE t (Ioo_subset_Icc_self ht)) hL) le_rfl)
  let N := ∫ t in (0 : ℝ)..T, F t ^ 2
  have nN : 0 ≤ N := integral_nonneg hT fun _ _ => sq_nonneg _
  have hS (t : ℝ) (ht : t ∈ Icc 0 T) :
      E t + g * (∫ r in (0 : ℝ)..t, D r ^ 2) ≤ S * N := by
    have hmono : (∫ r in (0 : ℝ)..t, F r ^ 2) ≤ N := by
      apply integral_mono_interval le_rfl ht.1 ht.2
      · exact ae_of_all _ (fun r => sq_nonneg (F r))
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hT]
        exact cF.fun_pow 2
    have hsource : 0 ≤ L * N := mul_nonneg hL nN
    have he : Real.exp (a * t) ≤ Real.exp (a * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha)
    calc
      E t + g * (∫ r in (0 : ℝ)..t, D r ^ 2)
          ≤ Real.exp (a * t) * (L * ∫ r in (0 : ℝ)..t, F r ^ 2) := by
        simpa only [hzero, sub_zero, zero_add] using htime t ht
      _ ≤ Real.exp (a * t) * (L * N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hL) (Real.exp_nonneg _)
      _ ≤ Real.exp (a * T) * (L * N) := mul_le_mul_of_nonneg_right he hsource
      _ = S * N := by dsimp only [a,S]; ring
  refine ⟨fun t ht => ?_, ?_⟩
  · have hn := mul_nonneg hg.le (integral_nonneg (μ := volume) ht.1 fun r _ => sq_nonneg (D r))
    have hEt : E t ≤ S * N := by linarith only [hS t ht, hn]
    rw [mul_assoc]
    exact (hE t ht).trans (mul_le_mul_of_nonneg_left hEt hP.le)
  · have hG := hS T (right_mem_Icc.mpr hT)
    have htn := hET T (right_mem_Icc.mpr hT)
    have low : (∫ t in (0 : ℝ)..T, D t ^ 2) * g ≤ S * N := by linarith only [hG, htn]
    have expb : Real.exp (a * T) ≤ 1 + a * T * Real.exp (a * T) := by
      have expneg := Real.add_one_le_exp (-(a * T))
      have tmp := mul_le_mul_of_nonneg_right expneg (Real.exp_nonneg (a * T))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at tmp
      linarith only [tmp]
    have hLS : S ≤ L * (1 + T * P * S) := by
      dsimp only [S]
      calc
        L * Real.exp (a * T) ≤ L * (1 + a * T * Real.exp (a * T)) :=
          mul_le_mul_of_nonneg_left expb hL
        _ = L * (1 + T * P * (L * Real.exp (L * P * T))) := by dsimp only [a]; ring
    exact (le_div_iff₀ hg).mpr (low.trans (mul_le_mul_of_nonneg_right hLS nN))

/-- The Appendix A energy estimates for an integrable rate, with only
square integrability of the gradient and source fields. -/
theorem dissipative_energy_bounds_of_integral_budget {T K g P : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hg : 0 < g) (hP : 0 < P) (E A D F e : ℝ → ℝ)
    (cE : ContinuousOn E (Icc 0 T)) (iD : IntervalIntegrable (fun t => D t ^ 2) volume 0 T)
    (iF : IntervalIntegrable (fun t => F t ^ 2) volume 0 T) (ie : IntervalIntegrable e volume 0 T)
    (hE : ∀ t ∈ Icc 0 T, A t ^ 2 ≤ P * E t)
    (hprim : ∀ t ∈ Icc 0 T, E t = ∫ s in 0..t, e s)
    (hbal : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      e t / 2 + g * D t ^ 2 ≤ K * (A t ^ 2 + A t * D t + (A t + D t) * F t)) :
    let L := 4 * (K + K ^ 2 / g + 1)
    let S := L * Real.exp (L * P * T)
    (∀ t ∈ Icc 0 T, A t ^ 2 ≤ P * S * (∫ t in (0 : ℝ)..T, F t ^ 2)) ∧
    (∫ t in (0 : ℝ)..T, D t ^ 2) ≤ L * (1 + T * P * S) *
      (∫ t in (0 : ℝ)..T, F t ^ 2) / g := by
  intro L S
  let a := L * P
  let N := ∫ t in (0 : ℝ)..T, F t ^ 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have ha : 0 ≤ a := mul_nonneg hL hP.le
  have hN : 0 ≤ N := integral_nonneg hT fun _ _ => sq_nonneg _
  have ir (v : ℝ → ℝ) (iv : IntervalIntegrable v volume 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable v volume 0 t :=
    iv.mono_set (by simpa only [uIcc_of_le ht.1, uIcc_of_le hT] using Icc_subset_Icc_right ht.2)
  have iE : IntervalIntegrable E volume 0 T := cE.intervalIntegrable_of_Icc hT
  have hI (t : ℝ) (ht : t ∈ Icc 0 T) :
      E t + g * (∫ s in (0 : ℝ)..t, D s ^ 2) ≤
        a * (∫ s in (0 : ℝ)..t, E s) + L * N := by
    have mid : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        e s + g * D s ^ 2 ≤ a * E s + L * F s ^ 2 := by
      have sub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
      filter_upwards [ae_mono (Measure.restrict_mono_set _ sub) hbal,
        ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs hst
      calc
        _ ≤ L * (A s ^ 2 + F s ^ 2) := dissipative_energy_absorb_budget hK hg hs
        _ ≤ a * E s + L * F s ^ 2 := by
          rw [mul_add, show a * E s = L * (P * E s) from mul_assoc _ _ _]
          exact add_le_add (mul_le_mul_of_nonneg_left (hE s (Ioc_subset_Icc_self (sub hst))) hL) le_rfl
    have de := ir e ie t ht
    have dd := ir _ iD t ht
    have df := ir _ iF t ht
    have ee := ir E iE t ht
    have H := integral_mono_ae_restrict ht.1 (de.add (dd.const_mul g))
      ((ee.const_mul a).add (df.const_mul L)) (by rwa [← restrict_Ioc_eq_restrict_Icc])
    rw [intervalIntegral.integral_add de (dd.const_mul g),
      intervalIntegral.integral_add (ee.const_mul a) (df.const_mul L)] at H
    simp_rw [intervalIntegral.integral_const_mul] at H
    have H' : E t + g * (∫ s in (0 : ℝ)..t, D s ^ 2) ≤
        a * (∫ s in (0 : ℝ)..t, E s) + L * (∫ s in (0 : ℝ)..t, F s ^ 2) := by
      rwa [hprim t ht]
    exact H'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun _ => sq_nonneg _) iF) hL))
  let clamp (t : ℝ) := max 0 (min t T)
  have cc : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hm (t : ℝ) : clamp t ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have eClamp (t : ℝ) (ht : t ∈ Icc 0 T) : clamp t = t := by
    simp [clamp, min_eq_left ht.2, max_eq_right ht.1]
  let V := E ∘ clamp
  have cV : Continuous V := cE.comp_continuous cc hm
  let Q (t : ℝ) := L * N + a * ∫ s in (0 : ℝ)..t, V s
  have cQ : Continuous Q := continuous_const.add (continuous_const.mul
    ((intervalIntegral.differentiable_integral_of_continuous cV).continuous))
  have hQ (t : ℝ) (ht : t ∈ Icc 0 T) : E t ≤ Q t := by
    have H := hI t ht
    have hn : 0 ≤ g * ∫ s in (0 : ℝ)..t, D s ^ 2 :=
      mul_nonneg hg.le (integral_nonneg ht.1 fun _ _ => sq_nonneg _)
    have eq : (∫ s in (0 : ℝ)..t, V s) = ∫ s in (0 : ℝ)..t, E s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      change E (clamp s) = E s
      rw [eClamp s ⟨hs.1, hs.2.trans ht.2⟩]
    dsimp only [Q]
    rw [eq]
    linarith only [H, hn]
  have estimate := dissipative_energy_le hT Q (fun _ => 0) (fun _ => 0) ha le_rfl le_rfl
    cQ.continuousOn continuousOn_const continuousOn_const (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun t ht => by
      have d := intervalIntegral.integral_hasDerivAt_right (cV.intervalIntegrable 0 t)
        cV.aestronglyMeasurable.stronglyMeasurableAtFilter cV.continuousAt
      have der : HasDerivAt Q (a * V t) t := (d.const_mul a).const_add (L*N)
      refine ⟨a * V t, der, ?_⟩
      simp only [mul_zero, add_zero]
      have h := Ioo_subset_Icc_self ht
      exact mul_le_mul_of_nonneg_left (by simpa only [V, Function.comp_apply, eClamp t h] using hQ t h) ha)
  have hSup (t : ℝ) (ht : t ∈ Icc 0 T) : E t ≤ S * N := by
    have H : Q t ≤ Real.exp (a*t) * (L*N) := by simpa [Q] using estimate t ht
    calc
      _ ≤ Q t := hQ t ht
      _ ≤ Real.exp (a*t) * (L*N) := H
      _ ≤ Real.exp (a*T) * (L*N) := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha)) (mul_nonneg hL hN)
      _ = S*N := by dsimp only [S,a]; ring
  refine ⟨fun t ht => (hE t ht).trans ?_, ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hSup t ht) hP.le
  · have H := hI T (right_mem_Icc.mpr hT)
    have hET : 0 ≤ E T := nonneg_of_mul_nonneg_right
      ((sq_nonneg _).trans (hE T (right_mem_Icc.mpr hT))) hP
    have hbound : (∫ t in (0 : ℝ)..T, E t) ≤ T * (S*N) := by
      have h := integral_mono_on hT iE (continuous_const.intervalIntegrable _ _) hSup
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h
    have bound := mul_le_mul_of_nonneg_left hbound ha
    apply (le_div_iff₀ hg).mpr
    have eq : a * (T * (S*N)) + L*N = L * (1 + T*P*S) * N := by dsimp only [a]; ring
    rw [← eq]
    linarith only [H, hET, bound]

open Filter in
/-- An almost-everywhere differential inequality for an absolutely
continuous energy controls both its trace and the full accumulated
dissipation, with integrable source and dissipation. -/
theorem dissipative_energy_le_of_ae_hasDerivAt {s T K : ℝ} (hsT : s ≤ T) (hK : 0 ≤ K)
    (E D F : ℝ → ℝ) (hE : AbsolutelyContinuousOnInterval E s T)
    (hD : IntervalIntegrable D volume s T) (hF : IntervalIntegrable F volume s T)
    (hD₀ : ∀ᵐ z, z ∈ Ioo s T → 0 ≤ D z)
    (hF₀ : ∀ᵐ z, z ∈ Ioo s T → 0 ≤ F z)
    (hIneq : ∀ᵐ z, z ∈ Ioo s T → ∃ d, HasDerivAt E d z ∧ d+D z ≤ K*E z+F z) :
    ∀ t ∈ Icc s T,
      E t+(∫ z in s..t, D z) ≤ Real.exp (K*(t-s))*(E s+∫ z in s..t, F z) := by
  intro t ht
  let q (z : ℝ) := Real.exp (-K*(z-s))
  let W (z : ℝ) := q z * E z
  have hq : ContDiff ℝ 1 q := by unfold q; fun_prop
  have hWt : AbsolutelyContinuousOnInterval W s t := by
    have hE' := hE.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hsT]; exact Icc_subset_Icc_right ht.2)
    exact hq.contDiffOn.absolutelyContinuousOnInterval.mul hE'
  have hiD : IntervalIntegrable D volume s t :=
    hD.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hsT]; exact Icc_subset_Icc_right ht.2)
  have hiF : IntervalIntegrable F volume s t :=
    hF.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hsT]; exact Icc_subset_Icc_right ht.2)
  have hqD : IntervalIntegrable (fun z => q z*D z) volume s t :=
    hiD.continuousOn_mul hq.continuous.continuousOn
  have hqF : IntervalIntegrable (fun z => q z*F z) volume s t :=
    hiF.continuousOn_mul hq.continuous.continuousOn
  have hp (z : ℝ) : HasDerivAt q (-K*q z) z := by
    have h := (((hasDerivAt_id z).sub_const s).const_mul (-K)).exp
    simpa only [q, id_eq, mul_one, mul_comm] using h
  have hae (P : ℝ → Prop) (h : ∀ᵐ z, z ∈ Ioo s T → P z) : ∀ᵐ z ∂volume.restrict (Icc s t), P z := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact (ae_restrict_iff' measurableSet_Ioo).2 (h.mono fun _ hz hzt => hz (Ioo_subset_Ioo_right ht.2 hzt))
  have hderiv : ∀ᵐ z ∂volume.restrict (Icc s t), deriv W z+q z*D z ≤ q z*F z := by
    filter_upwards [hae _ hIneq] with z hz
    obtain ⟨d, hd, hi⟩ := hz
    unfold W
    rw [((hp z).fun_mul hd).deriv]
    have h := mul_le_mul_of_nonneg_left hi (Real.exp_nonneg _ : 0 ≤ q z)
    linarith only [h, show -K*q z*E z + q z*d + q z*D z = q z*(d+D z) - q z*(K*E z) by ring]
  have hInt := intervalIntegral.integral_mono_ae_restrict ht.1
    (hWt.intervalIntegrable_deriv.add hqD) hqF hderiv
  rw [intervalIntegral.integral_add hWt.intervalIntegrable_deriv hqD, hWt.integral_deriv_eq_sub] at hInt
  have hL : (∫ z in s..t, q t*D z) ≤ ∫ z in s..t, q z*D z := by
    apply intervalIntegral.integral_mono_ae_restrict ht.1 (hiD.const_mul _) hqD
    filter_upwards [hae _ hD₀, ae_restrict_mem measurableSet_Icc] with z hz hzt
    have hq' : q t ≤ q z := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sub_le_sub_right hzt.2 s) (neg_nonpos.mpr hK))
    exact mul_le_mul_of_nonneg_right hq' hz
  have hR : (∫ z in s..t, q z*F z) ≤ ∫ z in s..t, F z := by
    apply intervalIntegral.integral_mono_ae_restrict ht.1 hqF hiF
    filter_upwards [hae _ hF₀, ae_restrict_mem measurableSet_Icc] with z hz hzt
    have hq' : q z ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (sub_nonneg.mpr hzt.1))
    exact (mul_le_mul_of_nonneg_right hq' hz).trans_eq (one_mul _)
  rw [intervalIntegral.integral_const_mul] at hL
  have hqs : q s = 1 := by simp [q]
  have hQ : 0 < q t := Real.exp_pos _
  apply (le_of_mul_le_mul_left _ hQ)
  have hqt : q t*Real.exp (K*(t-s)) = 1 := by
    change Real.exp (-K*(t-s))*Real.exp (K*(t-s)) = 1
    rw [← Real.exp_add, show -K*(t-s)+K*(t-s)=0 by ring, Real.exp_zero]
  rw [← mul_assoc, hqt, one_mul, mul_add]
  change q t*E t-q s*E s+(∫ z in s..t, q z*D z) ≤ _ at hInt
  rw [hqs, one_mul] at hInt
  linarith only [hInt, hL, hR]

end DufetelleMath.Analysis

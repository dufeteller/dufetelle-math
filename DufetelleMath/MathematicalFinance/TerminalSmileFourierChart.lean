/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TerminalSmileMultiplier
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Frequency-space inversion of the normalized constant-variance smile. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace DufetelleMath.MathematicalFinance

/-- At an early endpoint the bridge variances remain positive and the
normalized response decays at least exponentially in squared frequency. -/
theorem terminalSmileMultiplier_early_window_bounds (σ ξ : ℝ) {s b T : ℝ}
    (hs : 0 < s) (hsb : s ≤ b) (hbT : b ≤ T) :
    0 ≤ terminalSmileMultiplier σ T s b ξ ∧
    terminalSmileMultiplier σ T s b ξ ≤ (b-s)*Real.exp (-(σ^2*T*(T-b)*ξ^2/(2*b))) := by
  have hb := hs.trans_le hsb
  have hT := hb.trans_le hbT
  have hI : IntervalIntegrable (fun t => Real.exp (-(σ^2*T*(T-t)*ξ^2/(2*t)))) volume s b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hsb
    apply Real.continuous_exp.continuousOn.comp ?_ (mapsTo_univ _ _)
    apply ContinuousOn.neg
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht => (mul_pos (by norm_num) (hs.trans_le ht.1)).ne')
  constructor
  · exact intervalIntegral.integral_nonneg_of_forall hsb (fun _ => (Real.exp_pos _).le)
  · have hh := intervalIntegral.integral_mono_on hsb hI (intervalIntegrable_const
        (c := Real.exp (-(σ^2*T*(T-b)*ξ^2/(2*b))))) (fun t ht => by
        apply Real.exp_le_exp.mpr (neg_le_neg ?_)
        apply div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg σ) hT.le)
          (sub_nonneg.mpr (ht.2.trans hbT))) (sq_nonneg ξ))
        · have hh := mul_le_mul_of_nonneg_left (show T-b ≤ T-t by linarith [ht.2])
            (mul_nonneg (sq_nonneg σ) hT.le)
          exact mul_le_mul_of_nonneg_right hh (sq_nonneg ξ)
        · exact mul_pos (by norm_num) (hs.trans_le ht.1)
        · gcongr
          exact ht.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    exact hh

/-- The early-window multiplier admits no frequency-uniform lower
bound, even though the terminal-window multiplier has order two. -/
theorem not_terminalSmileMultiplier_early_window_uniform_inverse {σ s b T : ℝ}
    (hσ : σ ≠ 0) (hs : 0 < s) (hsb : s ≤ b) (hbT : b < T) :
    ¬ ∃ C : ℝ, ∀ ξ, 1 ≤ C*terminalSmileMultiplier σ T s b ξ := by
  let a := σ^2*T*(T-b)/(2*b)
  have hb := hs.trans_le hsb
  have hT := hb.trans hbT
  have ha : 0 < a := by
    dsimp only [a]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hσ) hT) (sub_pos.mpr hbT)) (by positivity)
  have hSq : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hScale : Tendsto (fun x : ℝ => a*x^2) atTop atTop := (tendsto_const_mul_atTop_of_pos ha).mpr hSq
  have hExp : Tendsto (fun x : ℝ => Real.exp (-(a*x^2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hScale)
  have hM : Tendsto (terminalSmileMultiplier σ T s b) atTop (𝓝 0) := by
    refine squeeze_zero (fun ξ => (terminalSmileMultiplier_early_window_bounds σ ξ hs hsb hbT.le).1)
      (fun ξ => ?_) (by simpa only [mul_zero] using (tendsto_const_nhds (x := b-s)).mul hExp)
    rw [show a*ξ^2 = σ^2*T*(T-b)*ξ^2/(2*b) by dsimp only [a]; ring]
    exact (terminalSmileMultiplier_early_window_bounds σ ξ hs hsb hbT.le).2
  rintro ⟨C,hC⟩
  have hLim : Tendsto (fun ξ => C*terminalSmileMultiplier σ T s b ξ) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hM
  have hFalse : (1 : ℝ) ≤ 0 := ge_of_tendsto' hLim hC
  norm_num at hFalse

/-- The multiplier is a measurable function of the log-strike
frequency, including at zero. -/
theorem measurable_terminalSmileMultiplier (σ T : ℝ) {s b : ℝ} (hsb : s ≤ b) :
    Measurable (terminalSmileMultiplier σ T s b) := by
  change Measurable (fun ξ => ∫ t in s..b, Real.exp (-(σ^2*T*(T-t)*ξ^2/(2*t))))
  simp_rw [intervalIntegral.integral_of_le hsb]
  let kernel := fun z : ℝ × ℝ => Real.exp (-(σ^2*T*(T-z.2)*z.1^2/(2*z.2)))
  have h : Measurable kernel := by unfold kernel; fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- Plancherel weights for orders (a) and (a+2) give equivalent
finite energies before and after the terminal smile multiplier. -/
theorem terminalSmileMultiplier_weighted_fourier_energy_iff {σ s T : ℝ}
    (hσ : σ ≠ 0) (hs : 0 < s) (hST : s < T) (a : ℝ) (f : ℝ → ℂ) (hf : Measurable f) :
    let M := terminalSmileMultiplier σ T s T
    Integrable (fun ξ => (1+ξ^2)^a*‖f ξ‖^2) ↔
      Integrable (fun ξ => (1+ξ^2)^(a+2)*‖M ξ • f ξ‖^2) := by
  intro M
  let lo := (T-s)/(1+(σ^2*T/(2*s))*(T-s))
  let hi := T-s+1/(σ^2/2)
  let E₀ := fun ξ => (1+ξ^2)^a*‖f ξ‖^2
  let E₂ := fun ξ => (1+ξ^2)^(a+2)*‖M ξ • f ξ‖^2
  have hT := hs.trans hST
  have hL := sub_pos.mpr hST
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  have hHi : 0 ≤ hi := by dsimp only [hi]; positivity
  have hM := measurable_terminalSmileMultiplier σ T hST.le
  have hE₀ : Measurable E₀ := by unfold E₀; fun_prop
  have hE₂ : Measurable E₂ := by unfold E₂; fun_prop
  have hPos (ξ : ℝ) : 0 ≤ E₀ ξ ∧ 0 ≤ E₂ ξ :=
    ⟨mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _),
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)⟩
  have hBound (ξ : ℝ) : lo^2*E₀ ξ ≤ E₂ ξ ∧ E₂ ξ ≤ hi^2*E₀ ξ := by
    let w := 1+ξ^2
    have hw : 0 < w := by dsimp only [w]; positivity
    have hB := terminalSmileMultiplier_frequency_bounds hσ hs hST ξ
    change lo/w ≤ M ξ ∧ M ξ ≤ hi/w at hB
    have hL := (le_div_iff₀ hw).1 (show M ξ ≤ hi/w from hB.2)
    have hU := (div_le_iff₀ hw).1 (show lo/w ≤ M ξ from hB.1)
    have hW : 0 ≤ M ξ*w := hlo.le.trans hU
    have hM₀ : 0 ≤ M ξ := (div_pos hlo hw).le.trans hB.1
    have hIdentity : E₂ ξ = (M ξ*w)^2*E₀ ξ := by
      change w^(a+2)*‖M ξ • f ξ‖^2 = (M ξ*w)^2*(w^a*‖f ξ‖^2)
      rw [Real.rpow_add hw,Real.rpow_two,norm_smul,Real.norm_of_nonneg hM₀]
      ring
    rw [hIdentity]
    exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlo.le hU 2) (hPos ξ).1,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW hL 2) (hPos ξ).1⟩
  constructor
  · intro h
    exact (h.const_mul (hi^2)).mono' hE₂.aestronglyMeasurable
      (ae_of_all _ (fun ξ => by rw [Real.norm_of_nonneg (hPos ξ).2]; exact (hBound ξ).2))
  · intro h
    refine (h.const_mul (lo^2)⁻¹).mono' hE₀.aestronglyMeasurable (ae_of_all _ (fun ξ => ?_))
    rw [Real.norm_of_nonneg (hPos ξ).1,← div_eq_inv_mul]
    exact (le_div_iff₀ (sq_pos_of_pos hlo)).2 (by simpa only [mul_comm] using (hBound ξ).1)

/-- Division by the positive terminal multiplier reconstructs the
unique measurable Fourier coefficient with the lower Sobolev energy. -/
theorem terminalSmileMultiplier_weighted_fourier_inverse {σ s T : ℝ}
    (hσ : σ ≠ 0) (hs : 0 < s) (hST : s < T) (a : ℝ)
    (g : ℝ → ℂ) (hg : Measurable g)
    (hEnergy : Integrable (fun ξ => (1+ξ^2)^(a+2)*‖g ξ‖^2)) :
    let M := terminalSmileMultiplier σ T s T
    ∃! f : ℝ → ℂ, Measurable f ∧ Integrable (fun ξ => (1+ξ^2)^a*‖f ξ‖^2) ∧
      ∀ ξ, M ξ • f ξ = g ξ := by
  intro M
  have hT := hs.trans hST
  have hL := sub_pos.mpr hST
  have hM (ξ : ℝ) : M ξ ≠ 0 := by
    have hb := (terminalSmileMultiplier_frequency_bounds hσ hs hST ξ).1
    exact ((by positivity : 0 < (T-s)/(1+(σ^2*T/(2*s))*(T-s))/(1+ξ^2)).trans_le hb).ne'
  let f := fun ξ => (M ξ)⁻¹ • g ξ
  have hm : Measurable f := (measurable_terminalSmileMultiplier σ T hST.le).inv.smul hg
  have hMap (ξ : ℝ) : M ξ • f ξ = g ξ := by
    rw [show f ξ = (M ξ)⁻¹ • g ξ from rfl,smul_smul,mul_inv_cancel₀ (hM ξ),one_smul]
  refine ⟨f,⟨hm,?_,hMap⟩,fun f' hf' => ?_⟩
  · apply (terminalSmileMultiplier_weighted_fourier_energy_iff hσ hs hST a f hm).2
    change Integrable (fun ξ => (1+ξ^2)^(a+2)*‖M ξ • f ξ‖^2)
    simp_rw [hMap]
    exact hEnergy
  · funext ξ
    change f' ξ = (M ξ)⁻¹ • g ξ
    rw [← hf'.2.2 ξ,smul_smul,inv_mul_cancel₀ (hM ξ),one_smul]

/-- In the weighted Fourier charts for orders a and a+2, the
terminal smile map is multiplication by the terminal multiplier times
one plus frequency squared. It is a continuous linear equivalence. -/
theorem exists_terminalSmileMultiplier_fourier_chart_equiv {σ s T : ℝ}
    (hσ : σ ≠ 0) (hs : 0 < s) (hST : s < T) :
    let V := Lp (α := ℝ) ℂ 2 volume
    let m := fun ξ => (1+ξ^2)*terminalSmileMultiplier σ T s T ξ
    let lo := (T-s)/(1+(σ^2*T/(2*s))*(T-s))
    let hi := T-s+1/(σ^2/2)
    ∃ U : V ≃L[ℂ] V,
      (∀ f : V, U f =ᵐ[volume] fun ξ => m ξ • f ξ) ∧
      (∀ f : V, U.symm f =ᵐ[volume] fun ξ => (m ξ)⁻¹ • f ξ) ∧
      (∀ f : V, ‖U f‖ ≤ hi*‖f‖ ∧ ‖U.symm f‖ ≤ lo⁻¹*‖f‖) := by
  intro V m lo hi
  have hT := hs.trans hST
  have hL := sub_pos.mpr hST
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  have hm (ξ : ℝ) : lo ≤ m ξ ∧ m ξ ≤ hi := by
    have hw : 0 < 1+ξ^2 := by positivity
    have hh := terminalSmileMultiplier_frequency_bounds hσ hs hST ξ
    change lo ≤ (1+ξ^2)*terminalSmileMultiplier σ T s T ξ ∧
      (1+ξ^2)*terminalSmileMultiplier σ T s T ξ ≤ hi
    rw [mul_comm (1+ξ^2)]
    exact ⟨(div_le_iff₀ hw).1 hh.1,(le_div_iff₀ hw).1 hh.2⟩
  have hm₀ (ξ : ℝ) : 0 < m ξ := hlo.trans_le (hm ξ).1
  have hmeas : Measurable m := (by fun_prop : Measurable (fun ξ : ℝ => 1+ξ^2)).mul
    (measurable_terminalSmileMultiplier σ T hST.le)
  let M := fun ξ => (m ξ : ℂ)
  let N := fun ξ => Complex.ofReal ((m ξ)⁻¹)
  have hM : MemLp M ∞ volume := memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp hmeas).aestronglyMeasurable hi
    (ae_of_all _ (fun ξ => by
      have he : ‖M ξ‖ = m ξ := by
        change ‖(Complex.ofReal (m ξ))‖ = _
        rw [Complex.norm_real,Real.norm_of_nonneg (hm₀ ξ).le]
      rw [he]
      exact (hm ξ).2))
  have hN : MemLp N ∞ volume := memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp hmeas.inv).aestronglyMeasurable lo⁻¹
    (ae_of_all _ (fun ξ => by
      have he : ‖N ξ‖ = (m ξ)⁻¹ := by
        change ‖(Complex.ofReal ((m ξ)⁻¹))‖ = _
        rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (hm₀ ξ).le)]
      rw [he]
      exact (inv_le_inv₀ (hm₀ ξ) hlo).2 (hm ξ).1))
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  let A : V →L[ℂ] V := B.holderL volume ∞ 2 2 (hM.toLp M)
  let Ainv : V →L[ℂ] V := B.holderL volume ∞ 2 2 (hN.toLp N)
  have hA (f : V) : A f =ᵐ[volume] fun ξ => m ξ • f ξ := by
    filter_upwards [B.coeFn_holder (r := 2) (hM.toLp M) f,hM.coeFn_toLp] with ξ hξ hh
    rw [show A f ξ = B (hM.toLp M ξ) (f ξ) from hξ,hh]
    exact rfl
  have hAi (f : V) : Ainv f =ᵐ[volume] fun ξ => (m ξ)⁻¹ • f ξ := by
    filter_upwards [B.coeFn_holder (r := 2) (hN.toLp N) f,hN.coeFn_toLp] with ξ hξ hh
    rw [show Ainv f ξ = B (hN.toLp N ξ) (f ξ) from hξ,hh]
    exact rfl
  have hLeft : Function.LeftInverse Ainv A := by
    intro f
    apply Lp.ext
    filter_upwards [hAi (A f),hA f] with ξ h₁ h₂
    rw [h₁,h₂,smul_smul,inv_mul_cancel₀ (hm₀ ξ).ne',one_smul]
  have hRight : Function.RightInverse Ainv A := by
    intro f
    apply Lp.ext
    filter_upwards [hA (Ainv f),hAi f] with ξ h₁ h₂
    rw [h₁,h₂,smul_smul,mul_inv_cancel₀ (hm₀ ξ).ne',one_smul]
  refine ⟨ContinuousLinearEquiv.equivOfInverse A Ainv hLeft hRight,hA,hAi,fun f => ⟨?_,?_⟩⟩
  · change ‖A f‖ ≤ hi*‖f‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hA f] with ξ h
    rw [h,norm_smul,Real.norm_of_nonneg (hm₀ ξ).le]
    exact mul_le_mul_of_nonneg_right (hm ξ).2 (norm_nonneg _)
  · change ‖Ainv f‖ ≤ lo⁻¹*‖f‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hAi f] with ξ h
    rw [h,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hm₀ ξ).le)]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hm₀ ξ) hlo).2 (hm ξ).1) (norm_nonneg _)

end DufetelleMath.MathematicalFinance

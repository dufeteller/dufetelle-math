/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.FiniteContrastPolynomialTestDensity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! Inverse moments and the quadratic occupation estimate at a
negative-power factor boundary. -/

open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MathematicalFinance

/-- The affine Laplace comparison stays uniformly below a power (z^{-ν})
even when the time-dependent affine scale tends to zero, provided the
starting-point factor in the exponential is bounded positively below. -/
theorem negativePower_affineLaplace_uniform_tail
    {ν ell₀ : ℝ} (hν : 0 ≤ ν) (hell₀ : 0 < ell₀) :
    ∃ C > 0, ∀ {c z ell : ℝ}, 0 ≤ c → 0 < z → ell₀ ≤ ell →
      (1+c*z)^(-ν)*Real.exp (-(ell*z/(1+c*z))) ≤ C*z^(-ν) := by
  obtain ⟨C,hC,hTail⟩ :=
    finiteContrast_gaussian_polynomial_bound (E := ℝ) (R := 0) hν hell₀
  refine ⟨C,hC,fun {c z ell} hc hz hell => ?_⟩
  let q := 1+c*z
  let v := z/q
  have hq : 0 < q := by dsimp only [q]; positivity
  have hv : 0 < v := div_pos hz hq
  have hx := hTail 0 (Real.sqrt v) ell (by simp) hell
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hv.le] at hx
  have hDom : v^ν * Real.exp (-(ell*v)) ≤ C :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hv.le (le_add_of_nonneg_left zero_le_one) hν)
      (Real.exp_pos _).le).trans hx
  have hEq : v^ν = z^ν*q^(-ν) := by
    dsimp only [v]
    rw [Real.div_rpow hz.le hq.le,Real.rpow_neg hq.le,div_eq_mul_inv]
  have hExp : ell*z/(1+c*z) = ell*v := by dsimp only [q,v]; rw [mul_div_assoc]
  rw [hEq] at hDom
  rw [hExp]
  change q^(-ν)*Real.exp (-(ell*v)) ≤ C*z^(-ν)
  rw [Real.rpow_neg hz.le,← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hz _)).2
  convert hDom using 1
  ring

/-- A polynomial bound on the Laplace transform implies inverse moments
at every strictly smaller positive exponent. The bound is uniform over a
family of positive random variables with the same Laplace tail constant. -/
theorem negativePower_inverse_moments_of_laplace_tail
    {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : I → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (hY₀ : ∀ i, ∀ᵐ w ∂μ, 0 < Y i w)
    {p ν C : ℝ} (hp : 0 < p) (hpν : p < ν) (hC : 0 ≤ C)
    (hLaplace : ∀ i (z : ℝ), 1 < z →
      (∫⁻ w, ENNReal.ofReal (Real.exp (-(Y i w*z))) ∂μ) ≤ ENNReal.ofReal (C*z^(-ν))) :
    ∃ M ≠ ∞, ∀ i, Integrable (fun w => (Y i w)^(-p)) μ ∧
      (∫⁻ w, ENNReal.ofReal ((Y i w)^(-p)) ∂μ) ≤ M := by
  let Q := volume.restrict (Ioi (0:ℝ))
  let S := volume.restrict (Ioc (0:ℝ) 1)
  let T := volume.restrict (Ioi (1:ℝ))
  let L := ∫⁻ z, ENNReal.ofReal (z^(p-1)) ∂S
  let H := ∫⁻ z, ENNReal.ofReal (C*z^(p-1-ν)) ∂T
  let G := ENNReal.ofReal (Real.Gamma p)
  have hGp : 0 < G := ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos hp)
  have hL : L < ∞ := by
    have h : IntervalIntegrable (fun z : ℝ => z^(p-1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    dsimp only [L,S]
    have hNN : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun z => z^(p-1)) :=
      eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun z hz => Real.rpow_nonneg hz.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal h.1 hNN]
    exact ENNReal.ofReal_lt_top
  have hH : H < ∞ := by
    have h := (integrableOn_Ioi_rpow_of_lt (a := p-1-ν) (c := 1) (by linarith) zero_lt_one).const_mul C
    dsimp only [H,T]
    have hNN : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] (fun z => C*z^(p-1-ν)) :=
      eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun z hz =>
        mul_nonneg hC (Real.rpow_nonneg (zero_lt_one.trans hz).le _)
    rw [← ofReal_integral_eq_lintegral_ofReal h hNN]
    exact ENNReal.ofReal_lt_top
  refine ⟨(L+H)*G⁻¹,ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hL.ne,hH.ne⟩)
    (ENNReal.inv_ne_top.mpr hGp.ne'),fun i => ?_⟩
  let F := fun (z : ℝ) (w : Ω) => ENNReal.ofReal (z^(p-1)*Real.exp (-(Y i w*z)))
  have hFm : Measurable (Function.uncurry F) := by
    dsimp only [F,Function.uncurry]
    exact ((measurable_fst.pow_const _).mul
      (Real.measurable_exp.comp (((hY i).comp measurable_snd).mul measurable_fst).neg)).ennreal_ofReal
  have hPrefactor (z : ℝ) (hz : 0 ≤ z) : (∫⁻ w, F z w ∂μ) =
      ENNReal.ofReal (z^(p-1)) * ∫⁻ w, ENNReal.ofReal (Real.exp (-(Y i w*z))) ∂μ := by
    simp_rw [F,ENNReal.ofReal_mul (Real.rpow_nonneg hz _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hSimple (z : ℝ) (hz : 0 ≤ z) : (∫⁻ w, ENNReal.ofReal (Real.exp (-(Y i w*z))) ∂μ) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ := lintegral_mono_ae (by
        filter_upwards [hY₀ i] with w hw
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hw.le hz))))
      _ = 1 := by simp
  have hQ : Q = S+T := by
    have hI : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
      ext z
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · rintro (hz | hz) <;> linarith
      · intro hz
        rcases le_or_gt z 1 with h | h
        · exact Or.inl ⟨hz,h⟩
        · exact Or.inr h
    dsimp only [Q,S,T]
    rw [← hI,Measure.restrict_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi]
  have hBound : (∫⁻ z, ∫⁻ w, F z w ∂μ ∂Q) ≤ L+H := by
    rw [hQ,lintegral_add_measure]
    apply add_le_add
    · apply setLIntegral_mono' measurableSet_Ioc
      intro z hz
      rw [hPrefactor z hz.1.le]
      exact (mul_le_mul_of_nonneg_left (hSimple z hz.1.le) (zero_le : 0 ≤ ENNReal.ofReal (z^(p-1)))).trans_eq
        (mul_one _)
    · apply setLIntegral_mono' measurableSet_Ioi
      intro z hz
      have hz₀ : 0 < z := zero_lt_one.trans hz
      rw [hPrefactor z hz₀.le]
      calc
        _ ≤ ENNReal.ofReal (z^(p-1))*ENNReal.ofReal (C*z^(-ν)) := by gcongr; exact hLaplace i z hz
        _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hz₀.le _)]
          congr 1
          rw [mul_left_comm,← Real.rpow_add hz₀]
          congr 2
  have hGamma : (fun w => ∫⁻ z, F z w ∂Q) =ᵐ[μ] fun w => ENNReal.ofReal ((Y i w)^(-p)) * G := by
    filter_upwards [hY₀ i] with w hw
    have hInt : IntegrableOn (fun z : ℝ => z^(p-1)*Real.exp (-(Y i w*z))) (Ioi 0) volume := by
      simpa only [Real.rpow_one,neg_mul] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p-1) (by linarith) one_pos hw)
    change (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (z^(p-1)*Real.exp (-(Y i w*z)))) = _
    have hNN : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun z => z^(p-1)*Real.exp (-(Y i w*z))) :=
      eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun z hz =>
        mul_nonneg (Real.rpow_nonneg (show 0 ≤ z from hz.le) _) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hNN,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hp hw,one_div,Real.inv_rpow hw.le,← Real.rpow_neg hw.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg hw.le _)]
  have hProduct : (∫⁻ w, ENNReal.ofReal ((Y i w)^(-p)) ∂μ) * G ≤ L+H := by
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,lintegral_congr_ae hGamma.symm]
    have hLeft := lintegral_prod (μ := Q) (ν := μ) (Function.uncurry F) hFm.aemeasurable
    have hRight := lintegral_prod_symm (μ := Q) (ν := μ) (Function.uncurry F) hFm.aemeasurable
    simpa only [Function.uncurry] using (hRight.symm.trans hLeft).le.trans hBound
  have hM : (∫⁻ w, ENNReal.ofReal ((Y i w)^(-p)) ∂μ) ≤ (L+H)*G⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hGp.ne') (Or.inl ENNReal.ofReal_ne_top)).2 hProduct
  refine ⟨⟨((hY i).pow_const _).aestronglyMeasurable,?_⟩,hM⟩
  rw [hasFiniteIntegral_iff_norm]
  have hEq : (fun w => ENNReal.ofReal ‖Y i w ^ (-p)‖) =ᵐ[μ]
      fun w => ENNReal.ofReal (Y i w ^ (-p)) := (hY₀ i).mono fun w hw => by
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hw.le (-p))]
  rw [lintegral_congr_ae hEq]
  exact hM.trans_lt (ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨hL,hH⟩)
    (ENNReal.inv_lt_top.mpr hGp))

/-- The affine comparison supplies a uniform inverse moment budget
over the whole time family, including at zero affine scale. -/
theorem negativePower_inverse_moments_of_affine_laplace
    {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : I → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (hY₀ : ∀ i, ∀ᵐ w ∂μ, 0 < Y i w)
    {p ν ell₀ : ℝ} (hp : 0 < p) (hpν : p < ν) (hell₀ : 0 < ell₀)
    {c ell : I → ℝ} (hc : ∀ i, 0 ≤ c i) (hell : ∀ i, ell₀ ≤ ell i)
    (hLaplace : ∀ i (z : ℝ), 1 < z →
      (∫ w, Real.exp (-(Y i w*z)) ∂μ) ≤
        (1+c i*z)^(-ν)*Real.exp (-(ell i*z/(1+c i*z)))) :
    ∃ M ≠ ∞, ∀ i, Integrable (fun w => (Y i w)^(-p)) μ ∧
      (∫⁻ w, ENNReal.ofReal ((Y i w)^(-p)) ∂μ) ≤ M := by
  obtain ⟨C,hC,hTail⟩ := negativePower_affineLaplace_uniform_tail (hp.trans hpν).le hell₀
  apply negativePower_inverse_moments_of_laplace_tail μ Y hY hY₀ hp hpν hC.le
  intro i z hz
  have hz₀ := zero_lt_one.trans hz
  have hInt : Integrable (fun w => Real.exp (-(Y i w*z))) μ :=
    Integrable.of_bound (C := 1) (Real.measurable_exp.comp (((hY i).mul_const z).neg)).aestronglyMeasurable
      (by
        filter_upwards [hY₀ i] with w hw
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hw.le hz₀.le)))
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal ((hLaplace i z hz).trans (hTail (hc i) hz₀ (hell i)))

/-- Below the inverse-moment threshold, the upper power singularity
admits an exterior moment exponent strictly greater than one. -/
theorem negativePower_exists_exterior_exponent {ω ν : ℝ} (hω : 0 < ω) (hων : ω < ν) :
    ∃ p₀ > 1, 0 < p₀*ω ∧ p₀*ω < ν := by
  let p₀ := (1+ν/ω)/2
  have hq : 1 < ν/ω := (lt_div_iff₀ hω).2 (by simpa using hων)
  have hp : 1 < p₀ := by dsimp only [p₀]; linarith
  refine ⟨p₀,hp,mul_pos (zero_lt_one.trans hp) hω,?_⟩
  have hEq : p₀*ω = (ω+ν)/2 := by dsimp only [p₀]; field_simp
  rw [hEq]
  linarith

/-- At a negative-power boundary with index (omega), the deterministic
quadratic occupation estimate uses the exact curve-market exponent
(2/(1-omega)). -/
theorem negativePower_pivot_quadratic_occupation_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ω : ℝ}
    (hω : 0 < ω) (hω₁ : ω < 1) {k V : Ω → ℝ}
    (hk : MemLp k (ENNReal.ofReal (2/(1-ω))) μ)
    (hV : MemLp V (ENNReal.ofReal (1/ω)) μ) (hV₀ : 0 ≤ᵐ[μ] V) :
    (∫ w, (k w)^2*V w ∂μ) ≤
      (∫ w, |k w|^(2/(1-ω)) ∂μ)^(1-ω) * (∫ w, (V w)^(1/ω) ∂μ)^ω := by
  let a := 1/(1-ω)
  let b := 1/ω
  have hδ : 0 < 1-ω := sub_pos.mpr hω₁
  have ha : 1 < a := (lt_div_iff₀ hδ).2 (by linarith)
  have hA : a.HolderConjugate b := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨ha,?_⟩
    dsimp only [a,b]
    field_simp
    ring
  have hK : MemLp (fun w => (k w)^2) (ENNReal.ofReal a) μ := by
    have h := hk.norm_rpow_div 2
    have hExp : ENNReal.ofReal (2/(1-ω))/2 = ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_div_of_pos (show (0:ℝ) < 2 by norm_num)]
      congr 1
      dsimp only [a]
      ring
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,hExp] using h
  have hHold := integral_mul_le_Lp_mul_Lq_of_nonneg hA (ae_of_all μ (fun w => sq_nonneg (k w)))
    hV₀ hK hV
  have he (w : Ω) : ((k w)^2)^a = |k w|^(2/(1-ω)) := by
    rw [← sq_abs (k w),← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp only [a]
    push_cast
    ring
  have ha' : 1/a = 1-ω := by dsimp only [a]; field_simp
  have hb' : 1/b = ω := by dsimp only [b]; field_simp
  simpa only [he,ha',hb',b] using hHold

end DufetelleMath.MathematicalFinance

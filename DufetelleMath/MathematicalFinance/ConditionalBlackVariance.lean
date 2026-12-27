/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.BlackScholesVega
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.Block

/-! The conditional Black vega on a cell of an autonomous factor. -/

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The conditional Black price in the independent total-variance coordinate. -/
noncomputable def conditionalDisplacedBlackPut (F K d C : ℝ) : ℝ :=
  (1-d)*forwardBlackScholesPut F ((K-d)/(1-d)) (Real.sqrt C)

/-- The calendar correction adds its occupation to the conditional
total variance. Its derivative is the Black vega in variance coordinates. -/
theorem hasDerivAt_conditionalDisplacedBlackPut_cell_variance
    {F K d C I u : ℝ} (hF : 0 < F) (hd : d < 1) (hK : d < K) (hC : 0 < C+u*I) :
    HasDerivAt (fun z => conditionalDisplacedBlackPut F K d (C+z*I))
      ((K-d)*I*gaussianPDFReal 0 1
        (Real.log (((K-d)/(1-d))/F)/Real.sqrt (C+u*I)+Real.sqrt (C+u*I)/2)/
          (2*Real.sqrt (C+u*I))) u := by
  have hS : HasDerivAt (fun z => Real.sqrt (C+z*I))
      (I/(2*Real.sqrt (C+u*I))) u := by
    have h := ((hasDerivAt_id u).mul_const I).const_add C
    have h' : HasDerivAt (fun z => C+z*I) I u := by simpa only [id_eq,one_mul] using h
    exact h'.sqrt hC.ne'
  have hBlack := forwardBlackScholesPut_hasDerivAt hF (div_pos (sub_pos.mpr hK) (sub_pos.mpr hd))
    (Real.sqrt_pos.mpr hC)
  convert (hBlack.comp u hS).const_mul (1-d) using 1
  · rfl
  · change (K-d)*I*_/(2*Real.sqrt (C+u*I)) = (1-d)*(((K-d)/(1-d)*_)*(I/(2*Real.sqrt (C+u*I))))
    field_simp [(sub_pos.mpr hd).ne',(Real.sqrt_pos.mpr hC).ne']

private theorem abs_conditionalDisplacedBlackPut_le
    {F K d C : ℝ} (hF : 0 ≤ F) (hd : d < 1) (hK : d < K) :
    |conditionalDisplacedBlackPut F K d C| ≤ K-d+(1-d)*F := by
  have hδ := (sub_pos.mpr hd).le
  have hk : 0 ≤ (K-d)/(1-d) := div_nonneg (sub_pos.mpr hK).le hδ
  have hBounds (x : ℝ) : |standardNormalCdf x| ≤ 1 := by
    unfold standardNormalCdf
    rw [abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  unfold conditionalDisplacedBlackPut forwardBlackScholesPut
  rw [abs_mul,abs_of_nonneg hδ]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hδ).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hk,abs_of_nonneg hF]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hBounds _) hk)
      (mul_le_mul_of_nonneg_left (hBounds _) hF)) hδ).trans_eq ?_
  rw [mul_one,mul_one,mul_add,mul_div_cancel₀ _ (sub_pos.mpr hd).ne']

private theorem gaussianPDFReal_standard_bound (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2*Real.pi))⁻¹ := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))

/-- The occupation controls the derivative on a fixed neighborhood,
including when the variance rate has no deterministic upper bound. -/
theorem conditionalDisplacedBlackPut_cell_variance_bound
    {F K d C I a u : ℝ} (hI : 0 < I) (ha : 0 < a) (hC : a*I ≤ C)
    (hu : -(a/2) < u) (hK : d < K) :
    (K-d)*I*gaussianPDFReal 0 1
        (Real.log (((K-d)/(1-d))/F)/Real.sqrt (C+u*I)+Real.sqrt (C+u*I)/2)/
        (2*Real.sqrt (C+u*I)) ≤
      ((K-d)/(2*Real.sqrt (a/2)*Real.sqrt (2*Real.pi)))*Real.sqrt I := by
  have hLow : (a/2)*I ≤ C+u*I := by
    nlinarith only [hC,mul_le_mul_of_nonneg_right hu.le hI.le]
  have hV : 0 < C+u*I := (mul_pos (by positivity : 0 < a/2) hI).trans_le hLow
  have hRoot := Real.sqrt_le_sqrt hLow
  rw [Real.sqrt_mul (by positivity : 0 ≤ a/2)] at hRoot
  have h₁ := Real.sqrt_pos.mpr (by positivity : 0 < a/2)
  have h₂ := Real.sqrt_pos.mpr hI
  have h₃ := Real.sqrt_pos.mpr (by positivity : 0 < 2*Real.pi)
  have h₄ := Real.sqrt_pos.mpr hV
  calc
    _ ≤ (K-d)*I*(Real.sqrt (2*Real.pi))⁻¹/(2*(Real.sqrt (a/2)*Real.sqrt I)) := by
      apply div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (gaussianPDFReal_standard_bound _) (by positivity))
        (by positivity)
      exact mul_le_mul_of_nonneg_left hRoot (by positivity)
    _ = _ := by
      field_simp [h₁.ne',h₂.ne',h₃.ne']
      rw [Real.sq_sqrt hI.le]

/-- A positive occupied variance cell gives a strictly positive
put-price derivative after averaging over the conditional laws. -/
theorem hasDerivAt_integral_conditionalDisplacedBlackPut_variance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F C I : Ω → ℝ) {K d a : ℝ} (hd : d < 1) (hK : d < K) (ha : 0 < a)
    (hFm : Measurable F) (hCm : Measurable C) (hIm : Measurable I)
    (hFi : Integrable F μ) (hIi : Integrable I μ)
    (hF : ∀ᵐ ω ∂μ, 0 < F ω) (hI : ∀ᵐ ω ∂μ, 0 < I ω) (hC : ∀ᵐ ω ∂μ, a*I ω ≤ C ω) :
    let price := fun u => ∫ ω, conditionalDisplacedBlackPut (F ω) K d (C ω+u*I ω) ∂μ
    let slope := ∫ ω, (K-d)*I ω*gaussianPDFReal 0 1
      (Real.log (((K-d)/(1-d))/F ω)/Real.sqrt (C ω)+Real.sqrt (C ω)/2)/
      (2*Real.sqrt (C ω)) ∂μ
    HasDerivAt price slope 0 ∧ 0 < slope := by
  intro price slope
  let V (u : ℝ) (ω : Ω) := C ω+u*I ω
  let Pay (u : ℝ) (ω : Ω) := conditionalDisplacedBlackPut (F ω) K d (V u ω)
  let G (u : ℝ) (ω : Ω) := (K-d)*I ω*gaussianPDFReal 0 1
    (Real.log (((K-d)/(1-d))/F ω)/Real.sqrt (V u ω)+Real.sqrt (V u ω)/2)/
    (2*Real.sqrt (V u ω))
  let M := (K-d)/(2*Real.sqrt (a/2)*Real.sqrt (2*Real.pi))
  let band := Ioi (-(a/2))
  have hBand : band ∈ 𝓝 (0:ℝ) := Ioi_mem_nhds (by linarith only [ha])
  have hV (u : ℝ) : Measurable (V u) := hCm.add (measurable_const.mul hIm)
  have hRoot (u : ℝ) : Measurable (fun ω => Real.sqrt (V u ω)) :=
    Real.continuous_sqrt.measurable.comp (hV u)
  have hLog : Measurable (fun ω => Real.log (((K-d)/(1-d))/F ω)) :=
    Real.measurable_log.comp (measurable_const.div hFm)
  have hP (u : ℝ) : Measurable (Pay u) := by
    have hCDF : Measurable standardNormalCdf := (monotone_cdf (μ := gaussianReal 0 1)).measurable
    have h₁ := hLog.div (hRoot u)
    have h₂ := (hRoot u).div_const 2
    unfold Pay conditionalDisplacedBlackPut forwardBlackScholesPut
    exact measurable_const.mul ((measurable_const.mul (hCDF.comp (h₁.add h₂))).sub
      (hFm.mul (hCDF.comp (h₁.sub h₂))))
  have hGMeas : Measurable (G 0) := by
    unfold G
    exact ((measurable_const.mul hIm).mul ((measurable_gaussianPDFReal 0 1).comp
      ((hLog.div (hRoot 0)).add ((hRoot 0).div_const 2)))).div (measurable_const.mul (hRoot 0))
  have hPInt : Integrable (Pay 0) μ := by
    refine ((integrable_const (K-d)).add (hFi.const_mul (1-d))).mono' (hP 0).aestronglyMeasurable ?_
    filter_upwards [hF] with ω hω
    rw [Real.norm_eq_abs]
    exact abs_conditionalDisplacedBlackPut_le hω.le hd hK
  have hRootInt : Integrable (fun ω => Real.sqrt (I ω)) μ := by
    refine (hIi.add (integrable_const 1)).mono'
      ((Real.continuous_sqrt.measurable.comp hIm).aestronglyMeasurable) ?_
    filter_upwards [hI] with ω hω
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt (I ω) ≤ I ω+1
    have h := Real.sq_sqrt hω.le
    nlinarith only [h,sq_nonneg (Real.sqrt (I ω)-1)]
  have hVpos (ω : Ω) {u : ℝ} (hu : u ∈ band) (hIω : 0 < I ω) (hCω : a*I ω ≤ C ω) :
      0 < V u ω := by
    have h₁ : -(a/2) < u := hu
    have h₂ := mul_le_mul_of_nonneg_right h₁.le hIω.le
    exact (mul_pos (show 0 < a/2 by positivity) hIω).trans_le
      (show a/2*I ω ≤ V u ω by dsimp [V]; nlinarith only [h₂,hCω])
  have hPos (ω : Ω) {u : ℝ} (hu : u ∈ band) (hIω : 0 < I ω) (hCω : a*I ω ≤ C ω) :
      0 < G u ω := by
    have h₁ := Real.sqrt_pos.mpr (hVpos ω hu hIω hCω)
    have h₂ := gaussianPDFReal_pos 0 1
      (Real.log (((K-d)/(1-d))/F ω)/Real.sqrt (V u ω)+Real.sqrt (V u ω)/2) one_ne_zero
    dsimp only [G]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hK) hIω) h₂) (by positivity)
  have hBound : ∀ᵐ ω ∂μ, ∀ u ∈ band, ‖G u ω‖ ≤ M*Real.sqrt (I ω) := by
    filter_upwards [hI,hC] with ω hIω hCω u hu
    rw [Real.norm_of_nonneg (hPos ω hu hIω hCω).le]
    exact conditionalDisplacedBlackPut_cell_variance_bound hIω ha hCω hu hK
  have hDiff : ∀ᵐ ω ∂μ, ∀ u ∈ band, HasDerivAt (Pay · ω) (G u ω) u := by
    filter_upwards [hF,hI,hC] with ω hFω hIω hCω u hu
    exact hasDerivAt_conditionalDisplacedBlackPut_cell_variance hFω hd hK (hVpos ω hu hIω hCω)
  obtain ⟨hGi,hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hBand
    (Eventually.of_forall fun u => (hP u).aestronglyMeasurable) hPInt hGMeas.aestronglyMeasurable
    hBound (hRootInt.const_mul M) hDiff
  have hGPos : ∀ᵐ ω ∂μ, 0 < G 0 ω := by
    filter_upwards [hI,hC] with ω hIω hCω
    exact hPos ω (show (0:ℝ) ∈ band by change -(a/2) < 0; linarith only [ha]) hIω hCω
  have hPositive : 0 < ∫ ω, G 0 ω ∂μ := by
    refine (integral_pos_iff_support_of_nonneg_ae (hGPos.mono fun ω hω => hω.le) hGi).mpr ?_
    have hFull : ∀ᵐ ω ∂μ, ω ∈ Function.support (G 0) := hGPos.mono fun ω hω => hω.ne'
    have hSupport : μ (Function.support (G 0)) = μ univ := measure_congr (ae_eq_univ.mpr hFull)
    rw [hSupport,measure_univ]
    exact zero_lt_one
  have he : (∫ ω, G 0 ω ∂μ) = slope := by simp only [G,V,zero_mul,add_zero,slope]
  rw [he] at hD hPositive
  exact ⟨hD,hPositive⟩

/-- A matrix supported on current and past cells has strictly positive
determinant whenever the diagonal variance sensitivities are positive. -/
theorem det_pos_of_causal_quote_jacobian {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (hCausal : ∀ i j, i < j → J i j = 0) (hDiag : ∀ i, 0 < J i i) :
    0 < J.det := by
  classical
  rw [Matrix.det_of_isLowerTriangular J hCausal]
  exact Finset.prod_pos fun i _ => hDiag i

/-- The market prices for independent variance corrections, one scalar
per cell, depend only on the cells up to the corresponding maturity. -/
noncomputable def conditionalVarianceQuoteCurve {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) (F C I : Fin n → Ω → ℝ)
    (K : Fin n → ℝ) (d : ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∫ ω, conditionalDisplacedBlackPut (F i ω) (K i) d
    (C i ω+∑ j : Fin n, if j ≤ i then u j*I j ω else 0) ∂μ

/-- Whenever the conditional quote curve is Fréchet differentiable,
its variance-correction Jacobian has exact causal zeros and positive
diagonal entries. This gives full rank on any finite maturity grid. -/
theorem conditionalVarianceQuoteCurve_jacobian_rank
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F C I : Fin n → Ω → ℝ) (K : Fin n → ℝ) {d a : ℝ}
    (hd : d < 1) (hK : ∀ i, d < K i) (ha : 0 < a)
    (hFm : ∀ i, Measurable (F i)) (hCm : ∀ i, Measurable (C i)) (hIm : ∀ i, Measurable (I i))
    (hFi : ∀ i, Integrable (F i) μ) (hIi : ∀ i, Integrable (I i) μ)
    (hF : ∀ i, ∀ᵐ ω ∂μ, 0 < F i ω) (hI : ∀ i, ∀ᵐ ω ∂μ, 0 < I i ω)
    (hC : ∀ i, ∀ᵐ ω ∂μ, a*I i ω ≤ C i ω)
    (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hJ : HasFDerivAt (conditionalVarianceQuoteCurve μ F C I K d) J 0) :
    let A : Matrix (Fin n) (Fin n) ℝ := fun i j => J (Pi.single j 1) i
    (∀ i j, i < j → A i j = 0) ∧ (∀ i, 0 < A i i) ∧ 0 < A.det := by
  classical
  intro A
  let Q := conditionalVarianceQuoteCurve μ F C I K d
  have hCell (i j : Fin n) (ω : Ω) (u : ℝ) :
      (∑ l : Fin n, if l ≤ i then (u • Pi.single j (1:ℝ)) l * I l ω else 0) =
        if j ≤ i then u*I j ω else 0 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [Pi.single_eq_of_ne hlj]
    · simp
  have hAlong (i j : Fin n) : HasDerivAt (fun u : ℝ => Q (u • Pi.single j (1:ℝ)) i) (A i j) 0 := by
    let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hProj : HasFDerivAt (fun q => Q q i) (L.comp J) 0 :=
      L.hasFDerivAt.comp 0 hJ
    have hPath : HasDerivAt (fun u : ℝ => u • (Pi.single j 1 : Fin n → ℝ))
        (Pi.single j 1) 0 := by
      simpa only [id_eq,one_smul] using
        (hasDerivAt_id (0:ℝ)).smul_const (Pi.single j (1:ℝ) : Fin n → ℝ)
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0 hProj hPath (by simp)
  have hCausal (i j : Fin n) (hij : i < j) : A i j = 0 := by
    have he (u : ℝ) : Q (u • Pi.single j (1:ℝ)) i = Q 0 i := by
      unfold Q conditionalVarianceQuoteCurve
      simp only [hCell,ite_eq_right (not_le_of_gt hij),Pi.zero_apply,zero_mul,ite_self,Finset.sum_const_zero,add_zero]
    have hZero := hasDerivAt_const (0:ℝ) (Q 0 i)
    exact (hAlong i j).unique (by simpa only [he] using hZero)
  have hDiag (i : Fin n) : 0 < A i i := by
    have h := hasDerivAt_integral_conditionalDisplacedBlackPut_variance μ (F i) (C i) (I i)
      hd (hK i) ha (hFm i) (hCm i) (hIm i) (hFi i) (hIi i) (hF i) (hI i) (hC i)
    dsimp only at h
    have he (u : ℝ) : Q (u • Pi.single i (1:ℝ)) i =
        ∫ ω, conditionalDisplacedBlackPut (F i ω) (K i) d (C i ω+u*I i ω) ∂μ := by
      unfold Q conditionalVarianceQuoteCurve
      simp only [hCell,ite_eq_left le_rfl]
    have hEq := (hAlong i i).unique (by simpa only [he] using h.1)
    exact hEq.symm ▸ h.2
  exact ⟨hCausal,hDiag,det_pos_of_causal_quote_jacobian A hCausal hDiag⟩

end DufetelleMath.MathematicalFinance

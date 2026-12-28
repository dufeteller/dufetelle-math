/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LogSquareVolterraPrice
import DufetelleMath.MathematicalFinance.TwoFixingEarlyCorrelatedIto
import Foundations.Analysis.LpTopPositive
import Foundations.Analysis.ParametricBorelExtension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Tactic

/-! The early Gaussian trace from deterministic price and factor loadings. -/

open Filter MeasureTheory ProbabilityTheory Set LSV
open scoped ENNReal InnerProductSpace Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

section GaussianParameters

open DufetelleMath.Analysis

variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]

/-- The early price–factor covariance in affine Gaussian factor
coordinates. The fixed weight contains the factor loading and correlation. -/
noncomputable def pointStartCovariance (w : Lp ℝ ∞ μ) : Lp ℝ ∞ μ → ℝ :=
  ((integralLpTop μ).comp (mulLpTop μ w)) ∘ sqrtLpTop μ

theorem pointStartCovariance_eq_integral (w a : Lp ℝ ∞ μ) :
    pointStartCovariance μ w a = ∫ t, w t * Real.sqrt (a t) ∂μ := by
  rw [pointStartCovariance, Function.comp_apply, ContinuousLinearMap.comp_apply, integralLpTop_apply]
  apply integral_congr_ae
  filter_upwards [mulLpTop_ae μ w (sqrtLpTop μ a), sqrtLpTop_ae μ a]
    with t ht hs
  rw [ht,hs]

omit [IsFiniteMeasure μ] in
private theorem analyticAnd_hasFDerivAt_weighted_sqrt
    (L : Lp ℝ ∞ μ →L[ℝ] ℝ) (a : Lp ℝ ∞ μ) {a₀ : ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ᵐ t ∂μ, a₀ ≤ a t) :
    AnalyticAt ℝ (L ∘ sqrtLpTop μ) a ∧
      HasFDerivAt (L ∘ sqrtLpTop μ) (L.comp (sqrtDerivativeLpTop μ a ha₀ ha)) a := by
  obtain ⟨hA,hD⟩ := analyticAnd_hasFDerivAt_sqrtLpTop_pos μ a ha₀ ha
  exact ⟨(L.analyticAt _).comp hA,L.hasFDerivAt.comp a hD⟩

/-- Exact analytical response of the covariance to arbitrary time
directions in the positive L∞ chart, including directions at the start. -/
theorem analyticAnd_hasFDerivAt_pointStartCovariance (w a : Lp ℝ ∞ μ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ᵐ t ∂μ, a₀ ≤ a t) :
    AnalyticAt ℝ (pointStartCovariance μ w) a ∧
      HasFDerivAt (pointStartCovariance μ w)
        (((integralLpTop μ).comp (mulLpTop μ w)).comp (sqrtDerivativeLpTop μ a ha₀ ha)) a :=
  analyticAnd_hasFDerivAt_weighted_sqrt μ _ a ha₀ ha

theorem pointStartCovariance_differential_eq_integral (w a h : Lp ℝ ∞ μ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ᵐ t ∂μ, a₀ ≤ a t) :
    fderiv ℝ (pointStartCovariance μ w) a h =
      ∫ t, w t * (h t / (2 * Real.sqrt (a t))) ∂μ := by
  rw [(analyticAnd_hasFDerivAt_pointStartCovariance μ w a ha₀ ha).2.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, integralLpTop_apply]
  apply integral_congr_ae
  filter_upwards [mulLpTop_ae μ w (sqrtDerivativeLpTop μ a ha₀ ha h),
    sqrtDerivativeLpTop_ae μ a h ha₀ ha] with t ht hs
  simp only [ht, hs]

/-- The price mean, its variance and the cross-covariance are jointly
analytic in the early deterministic local-variance curve. -/
theorem analyticAt_pointStartGaussianParameters (x₀ : ℝ) (w a : Lp ℝ ∞ μ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ᵐ t ∂μ, a₀ ≤ a t) :
    AnalyticAt ℝ (fun b => (x₀-integralLpTop μ b/2,
      integralLpTop μ b, pointStartCovariance μ w b)) a := by
  have hI := (integralLpTop μ).analyticAt a
  have hM : AnalyticAt ℝ (fun b => x₀-integralLpTop μ b/2) a :=
    analyticAt_const.sub (hI.div_const (c := 2))
  exact hM.prod (hI.prod (analyticAnd_hasFDerivAt_pointStartCovariance μ w a ha₀ ha).1)

/-- The time interval specialization computes the entire initial trace
parameter, with no support restriction near time zero. -/
theorem pointStartGaussianParameters_Ioc
    {δ x₀ : ℝ} (hδ : 0 ≤ δ) (w a : Lp ℝ ∞ ((volume : Measure ℝ).restrict (Set.Ioc 0 δ))) :
    let μ := (volume : Measure ℝ).restrict (Set.Ioc 0 δ)
    (x₀-integralLpTop μ a/2, integralLpTop μ a, pointStartCovariance μ w a) =
      (x₀-(∫ t in 0..δ, a t)/2, ∫ t in 0..δ, a t,
        ∫ t in 0..δ, w t * Real.sqrt (a t)) := by
  intro ν
  simp only [integralLpTop_apply, pointStartCovariance_eq_integral,
    intervalIntegral.integral_of_le hδ, ν]

end GaussianParameters

/-- Uniform interior correlation leaves the exact Schur lower bound
for the conditional covariance of a projected Gaussian factor. -/
theorem pointStartTrace_schur_lower_of_correlation_bound
    {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f g ρ : S → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hρ : AEStronglyMeasurable ρ μ)
    {R : ℝ} (hR₀ : 0 ≤ R) (hR₁ : R < 1) (hR : ∀ᵐ t ∂μ, |ρ t| ≤ R)
    (hA : 0 < ∫ t, (f t)^2 ∂μ) (hB : 0 < ∫ t, (g t)^2 ∂μ) :
    let A := ∫ t, (f t)^2 ∂μ
    let B := ∫ t, (g t)^2 ∂μ
    let C := ∫ t, f t * (ρ t * g t) ∂μ
    |C| ≤ R * Real.sqrt A * Real.sqrt B ∧
      (1-R^2)*B ≤ B-C^2/A ∧ 0 < B-C^2/A := by
  intro A B C
  let k := fun t => ρ t * g t
  have hk : MemLp k 2 μ := by
    refine (hg.norm.const_mul R).mono' (hρ.mul hg.aestronglyMeasurable) ?_
    filter_upwards [hR] with t ht
    rw [show ‖k t‖ = |ρ t| * ‖g t‖ by simp [k, Real.norm_eq_abs]]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  let F := hf.toLp f
  let K := hk.toLp k
  have hC : ⟪F,K⟫_ℝ = C := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hk] with t ht hs
    rw [show F t = f t from ht,show K t = k t from hs, Real.inner_apply, mul_comm]
  have hfNorm : ‖F‖ = Real.sqrt A := by
    have he : ‖F‖^2 = A := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hf] with t ht
      rw [show F t = f t from ht, Real.inner_apply, pow_two]
    rw [← he, Real.sqrt_sq (norm_nonneg _)]
  have hkNorm : ‖K‖^2 = ∫ t, (k t)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hk] with t ht
    rw [show K t = k t from ht, Real.inner_apply,pow_two]
  have hkB : ‖K‖ ≤ R * Real.sqrt B := by
    have hBI := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
    have hKI := (memLp_two_iff_integrable_sq hk.aestronglyMeasurable).mp hk
    have hb := integral_mono_ae hKI (hBI.const_mul (R^2)) (show ∀ᵐ t ∂μ, (k t)^2 ≤ R^2*(g t)^2 from by
      filter_upwards [hR] with t ht
      have hρSq := pow_le_pow_left₀ (abs_nonneg _) ht 2
      rw [sq_abs] at hρSq
      simpa only [k,mul_pow] using mul_le_mul_of_nonneg_right hρSq (sq_nonneg (g t)))
    rw [← hkNorm, integral_const_mul] at hb
    have he : (R * Real.sqrt B)^2 = R^2*B := by rw [mul_pow,Real.sq_sqrt hB.le]
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity)
      (by simpa only [pow_two] using hb.trans_eq he.symm)
  have hCov : |C| ≤ R * Real.sqrt A * Real.sqrt B := by
    rw [← hC, ← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hfNorm]
    exact (mul_le_mul_of_nonneg_left hkB (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hSq := pow_le_pow_left₀ (abs_nonneg C) hCov 2
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hA.le,Real.sq_sqrt hB.le] at hSq
  have hDiv : C^2/A ≤ R^2*B := (div_le_iff₀ hA).mpr (hSq.trans_eq (by ring))
  have hLower : (1-R^2)*B ≤ B-C^2/A := by nlinarith only [hDiv]
  have hR2 : R^2 < 1 := by simpa using pow_lt_pow_left₀ hR₁ hR₀ (by decide : 2 ≠ 0)
  exact ⟨hCov,hLower,(mul_pos (sub_pos.mpr hR2) hB).trans_le hLower⟩

/-- The real joint Gaussian trace of a point start disintegrates into
the affine conditional mean and the constant Schur covariance. -/
theorem pointStart_condDistrib_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (h : HasGaussianLaw (fun ω => (X ω,Y ω)) μ) (hX : 0 < Var[X; μ]) :
    let r := cov[X,Y; μ]/Var[X; μ]
    let R := fun ω => Y ω-r*X ω
    let V := Var[Y; μ]-cov[X,Y; μ]^2/Var[X; μ]
    (∀ᵐ x ∂μ.map X, condDistrib Y X μ x = gaussianReal ((∫ ω, R ω ∂μ)+r*x) V.toNNReal) ∧
      Var[R; μ] = V := by
  intro r R V
  have hXm := h.fst.memLp_two
  have hYm := h.snd.memLp_two
  have hRm : MemLp R 2 μ := hYm.sub (hXm.const_mul r)
  have hC : cov[X,R; μ] = 0 := by
    change cov[X,fun ω => Y ω-r*X ω; μ] = _
    rw [covariance_fun_sub_right hXm hYm (hXm.const_mul r), covariance_const_mul_right,
      covariance_self hXm.aemeasurable]
    dsimp only [r]
    rw [div_mul_cancel₀ _ hX.ne', sub_self]
  have hV : Var[R; μ] = V := by
    rw [← covariance_self hRm.aemeasurable]
    change cov[fun ω => Y ω-r*X ω,R; μ] = _
    rw [covariance_fun_sub_left hYm (hXm.const_mul r) hRm, covariance_const_mul_left, hC, mul_zero, sub_zero]
    change cov[Y,fun ω => Y ω-r*X ω; μ] = _
    rw [covariance_fun_sub_right hYm hYm (hXm.const_mul r), covariance_const_mul_right,
      covariance_self hYm.aemeasurable, covariance_comm Y X]
    dsimp only [V,r]
    ring
  let Lx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Ly := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hPair : HasGaussianLaw (fun ω => (X ω,R ω)) μ := h.map (Lx.prod (Ly-r • Lx))
  have hInd := hPair.indepFun_of_covariance_eq_zero hC
  let ν := gaussianReal (∫ ω,R ω ∂μ) V.toNNReal
  have hLaw : μ.map (fun ω => (X ω,R ω)) = (μ.map X).prod ν := by
    rw [hInd.map_prod_eq_prod_map_map hPair.fst.aemeasurable hPair.snd.aemeasurable,
      hPair.snd.map_eq_gaussianReal, hV]
  let F : ℝ × ℝ → ℝ := fun p => p.2+r*p.1
  let K : Kernel ℝ ℝ := (Kernel.id ×ₖ Kernel.const ℝ ν).map F
  have hF : Measurable F := by fun_prop
  have hK (x : ℝ) : K x = gaussianReal ((∫ ω, R ω ∂μ)+r*x) V.toNNReal := by
    dsimp only [K]
    rw [Kernel.map_apply _ hF,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
      Measure.dirac_prod,Measure.map_map hF measurable_prodMk_left]
    exact gaussianReal_map_add_const (r*x)
  let G : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,F p)
  have hG : Measurable G := measurable_fst.prodMk hF
  have hG₀ : (fun ω => (X ω,Y ω)) = G ∘ (fun ω => (X ω,R ω)) := by
    funext ω
    dsimp only [G,F,Function.comp_apply,R]
    rw [sub_add_cancel]
  have hMap : μ.map (fun ω => (X ω,Y ω)) = μ.map X ⊗ₘ K := by
    rw [hG₀,← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable
      (hPair.fst.aemeasurable.prodMk hPair.snd.aemeasurable), hLaw]
    ext s hs
    rw [Measure.map_apply hG hs, Measure.prod_apply (hG hs), Measure.compProd_apply hs]
    apply lintegral_congr
    intro x
    rw [show K x = ν.map (fun t => F (x,t)) by
      dsimp only [K]
      rw [Kernel.map_apply _ hF,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
        Measure.dirac_prod,Measure.map_map hF measurable_prodMk_left]
      rfl]
    have hFx : Measurable (fun t => F (x,t)) := hF.comp measurable_prodMk_left
    rw [Measure.map_apply hFx (measurable_prodMk_left hs)]
    rfl
  refine ⟨?_,hV⟩
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd h.fst.aemeasurable h.snd.aemeasurable hMap]
    with x hx
  exact hx.trans (hK x)

/-- The nondegenerate point-start Gaussian trace has the actual joint
density obtained by multiplying the price density and the conditional
factor density. The mean is affine in the physical price coordinate. -/
theorem pointStart_jointGaussianLaw_eq_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (h : HasGaussianLaw (fun ω => (X ω,Y ω)) μ) (hX : 0 < Var[X; μ])
    (hV : 0 < Var[Y; μ]-cov[X,Y; μ]^2/Var[X; μ]) :
    let r := cov[X,Y; μ]/Var[X; μ]
    let R := fun ω => Y ω-r*X ω
    let V := (Var[Y; μ]-cov[X,Y; μ]^2/Var[X; μ]).toNNReal
    let D := fun p : ℝ × ℝ => gaussianPDFReal (∫ ω, X ω ∂μ) Var[X; μ].toNNReal p.1 *
      gaussianPDFReal ((∫ ω, R ω ∂μ)+r*p.1) V p.2
    μ.map (fun ω => (X ω,Y ω)) =
      ((volume : Measure ℝ).prod volume).withDensity (fun p => ENNReal.ofReal (D p)) := by
  intro r R V D
  let a := ∫ ω, X ω ∂μ
  let b := ∫ ω, R ω ∂μ
  let vx := Var[X; μ].toNNReal
  have hvx : vx ≠ 0 := (Real.toNNReal_pos.mpr hX).ne'
  have hV₀ : V ≠ 0 := (Real.toNNReal_pos.mpr hV).ne'
  let F : ℝ × ℝ → ℝ := fun p => p.2+r*p.1
  let K : Kernel ℝ ℝ := (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal b V)).map F
  have hF : Measurable F := by fun_prop
  have hK (x : ℝ) : K x = gaussianReal (b+r*x) V := by
    dsimp only [K]
    rw [Kernel.map_apply _ hF,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
      Measure.dirac_prod,Measure.map_map hF measurable_prodMk_left]
    exact gaussianReal_map_add_const (r*x)
  have hCond : condDistrib Y X μ =ᵐ[μ.map X] K := by
    filter_upwards [(pointStart_condDistrib_gaussian h hX).1] with x hx
    exact hx.trans (hK x).symm
  let g (x y : ℝ) := gaussianPDF (b+r*x) V y
  have hgm : Measurable (Function.uncurry g) := by
    change Measurable (fun p : ℝ × ℝ => gaussianPDF (b+r*p.1) V p.2)
    fun_prop
  have hk : K = (Kernel.const ℝ (volume : Measure ℝ)).withDensity g := by
    ext x : 1
    rw [hK, Kernel.withDensity_apply _ hgm, Kernel.const_apply, gaussianReal_of_var_ne_zero _ hV₀]
  have : IsSFiniteKernel ((Kernel.const ℝ (volume : Measure ℝ)).withDensity g) :=
    hk ▸ inferInstanceAs (IsSFiniteKernel K)
  rw [← compProd_map_condDistrib h.fst.aemeasurable h.snd.aemeasurable,
    Measure.compProd_congr hCond, h.fst.map_eq_gaussianReal,
    gaussianReal_of_var_ne_zero _ hvx, hk,
    Measure.withDensity_compProd_withDensity (measurable_gaussianPDF _ _) hgm, Measure.compProd_const]
  congr 1
  funext p
  simp only [D,g,gaussianPDF,ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rfl

set_option maxHeartbeats 1200000 in
/-- The variance and covariance integrals of a deterministic Itô
trace certify strict positivity of the physical two-dimensional
Gaussian density under interior correlation. -/
theorem pointStart_jointGaussianLaw_positive_density_of_Ito_blocks
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {ν : Measure S} {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (h : HasGaussianLaw (fun ω => (X ω,Y ω)) μ)
    {u η ρ : S → ℝ} (hu : MemLp u 2 ν) (hη : MemLp η 2 ν)
    (hm : AEStronglyMeasurable ρ ν) {R : ℝ}
    (hR₀ : 0 ≤ R) (hR₁ : R < 1) (hρ : ∀ᵐ s ∂ν, |ρ s| ≤ R)
    (hA₀ : 0 < ∫ s, (u s)^2 ∂ν) (hB₀ : 0 < ∫ s, (η s)^2 ∂ν)
    (hA : Var[X; μ] = ∫ s, (u s)^2 ∂ν) (hB : Var[Y; μ] = ∫ s, (η s)^2 ∂ν)
    (hC : cov[X,Y; μ] = ∫ s, u s*(ρ s*η s) ∂ν) :
    let r := cov[X,Y; μ]/Var[X; μ]
    let V := Var[Y; μ] - cov[X,Y; μ]^2/Var[X; μ]
    let m := (∫ ω,Y ω ∂μ) - r * (∫ ω,X ω ∂μ)
    let D := fun p : ℝ × ℝ => gaussianPDFReal (∫ ω,X ω ∂μ) Var[X; μ].toNNReal p.1 *
      gaussianPDFReal (m+r*p.1) V.toNNReal p.2
    (1-R^2) * Var[Y; μ] ≤ V ∧
      μ.map (fun ω => (X ω,Y ω)) =
        ((volume : Measure ℝ).prod volume).withDensity (fun p => ENNReal.ofReal (D p)) ∧
      ∀ p, 0 < D p := by
  intro r V m D
  obtain ⟨_,hLower,hV⟩ := pointStartTrace_schur_lower_of_correlation_bound hu hη hm hR₀ hR₁ hρ hA₀ hB₀
  rw [← hA,← hB,← hC] at hLower hV
  have hX : 0 < Var[X; μ] := hA.symm ▸ hA₀
  have hm' : (∫ ω, Y ω-r*X ω ∂μ) = m := by
    rw [integral_sub (h.snd.memLp_two.integrable (by norm_num))
      ((h.fst.memLp_two.integrable (by norm_num)).const_mul r),integral_const_mul]
  refine ⟨hLower,?_ ,fun p => ?_⟩
  · have he := pointStart_jointGaussianLaw_eq_withDensity h hX hV
    dsimp only at he
    change (μ.map (fun ω => (X ω,Y ω))) =
      ((volume : Measure ℝ).prod volume).withDensity (fun p => ENNReal.ofReal
        (gaussianPDFReal (∫ ω,X ω ∂μ) Var[X; μ].toNNReal p.1 *
          gaussianPDFReal ((∫ ω,Y ω-r*X ω ∂μ)+r*p.1) V.toNNReal p.2)) at he
    rw [hm'] at he
    exact he
  · exact mul_pos (gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr hX).ne')
      (gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr hV).ne')

/-- The terminal Gaussian trace for arbitrary deterministic early
price and factor loadings. The factor can be Brownian or an affine OU
coordinate, since the terminal OU load is deterministic. -/
theorem exists_pointStartItoGaussianTrace
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    (u η ρ : ℝ → ℝ) (hu : Measurable u) (hη : Measurable η) (hρ : Measurable ρ)
    (U H : ℝ) (huB : ∀ r, |u r| ≤ U) (hηB : ∀ r, |η r| ≤ H)
    (hρB : ∀ r, |ρ r| ≤ 1) (t : Icc (0 : ℝ) d.T) :
    let I := Icc (0 : ℝ) d.T
    let clamp := fun r => (scalarTimeClamp d.T hT.le r).val
    ∃ J K L : I → Ω → ℝ,
      d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun r _ => u (clamp r)) J ∧
      d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun r _ => η (clamp r)*ρ (clamp r)) K ∧
      d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun r _ => η (clamp r)*Real.sqrt (1-(ρ (clamp r))^2)) L ∧
      let X := fun p : Ω × Ω => J t p.1
      let Y := fun p : Ω × Ω => K t p.1+L t p.2
      HasGaussianLaw (fun p => (X p,Y p)) (μ.prod μ) ∧
      Var[X; μ.prod μ] = ∫ r in Ioc (0 : ℝ) t.val, u r ^ 2 ∧
      Var[Y; μ.prod μ] = ∫ r in Ioc (0 : ℝ) t.val, η r ^ 2 ∧
      cov[X,Y; μ.prod μ] = ∫ r in Ioc (0 : ℝ) t.val, u r * (η r * ρ r) := by
  intro I clamp
  let f : Option Bool → I → ℝ
    | some true, s => u s.val
    | some false, s => η s.val * ρ s.val
    | none, s => η s.val * Real.sqrt (1-(ρ s.val)^2)
  have hm (j : Option Bool) : Measurable (f j) := by
    rcases j with _ | j
    · exact (hη.comp measurable_subtype_coe).mul (Real.continuous_sqrt.measurable.comp
        (measurable_const.sub ((hρ.comp measurable_subtype_coe).pow_const _)))
    · cases j
      · exact (hη.comp measurable_subtype_coe).mul (hρ.comp measurable_subtype_coe)
      · exact hu.comp measurable_subtype_coe
  let B := max U H
  have hB : 0 ≤ B := (abs_nonneg (u 0)).trans ((huB 0).trans (le_max_left _ _))
  have hBound (j : Option Bool) (s : I) : |f j s| ≤ B := by
    rcases j with _ | j
    · change |η s.val * Real.sqrt (1-(ρ s.val)^2)| ≤ B
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      have hS := Real.sqrt_le_sqrt (show 1-(ρ s.val)^2 ≤ 1 by nlinarith [sq_nonneg (ρ s.val)])
      rw [Real.sqrt_one] at hS
      exact ((mul_le_mul_of_nonneg_left hS (abs_nonneg _)).trans (by simpa using hηB s.val)).trans
        (le_max_right _ _)
    · cases j
      · change |η s.val * ρ s.val| ≤ B
        rw [abs_mul]
        exact ((mul_le_mul_of_nonneg_left (hρB _) (abs_nonneg _)).trans (by simpa using hηB s.val)).trans
          (le_max_right _ _)
      · exact (huB _).trans (le_max_left _ _)
  obtain ⟨Z,hZ,hZG⟩ := d.exists_deterministic_Ito_gaussian_continuous_process
    hT μ ℱ W hW hQ hWg hWc f hm (fun _ => B) (fun _ => hB) hBound
  let J := Z (some true)
  let K := Z (some false)
  let L := Z none
  have hJI := (hZ (some true)).2.2.toFiniteEnergy (hZ (some true)).1.stronglyAdapted
  have hKI := (hZ (some false)).2.2.toFiniteEnergy (hZ (some false)).1.stronglyAdapted
  have hLI := (hZ none).2.2.toFiniteEnergy (hZ none).1.stronglyAdapted
  have hG : HasGaussianLaw (fun ω => (J t ω,J t ω,K t ω)) μ :=
    twoFixing_gaussianLaw_three_evaluations μ hZG (some true,t) (some true,t) (some false,t)
  have hL := hZG.hasGaussianLaw_eval (none,t)
  obtain ⟨hJnt,hX,_,_,hCov,_⟩ := twoFixing_add_independentGaussian_factor μ μ hG hL
    ((((hZ (some true)).1.stronglyMeasurable t).mono (ℱ.le t)).measurable.prodMk
      ((((hZ (some true)).1.stronglyMeasurable t).mono (ℱ.le t)).measurable.prodMk
        (((hZ (some false)).1.stronglyMeasurable t).mono (ℱ.le t)).measurable))
    (((hZ none).1.stronglyMeasurable t).mono (ℱ.le t)).measurable
  have hW₂ (s : I) : MemLp (W s) 2 μ := (hWg.hasGaussianLaw_eval s).memLp_two
  have hClamp {s : ℝ} (hs : s ∈ Ioc 0 t.val) : clamp s = s :=
    scalarTimeClamp_value d.T hT.le s ⟨hs.1.le,hs.2.trans t.2.2⟩
  have hE (j k : Option Bool) :
      cov[Z j t,Z k t; μ] = ∫ r in Ioc (0 : ℝ) t.val, f j (scalarTimeClamp d.T hT.le r) *
        f k (scalarTimeClamp d.T hT.le r) := by
    exact deterministicIto_covariance_of_le d hT μ ℱ hW hQ hW₂
      (hZ j).1 (hZ k).1 ((hZ j).2.2.toFiniteEnergy (hZ j).1.stronglyAdapted)
      ((hZ k).2.2.toFiniteEnergy (hZ k).1.stronglyAdapted) (s := t) (t := t) le_rfl
  have hVar (j : Option Bool) :
      Var[Z j t; μ] = ∫ r in Ioc (0 : ℝ) t.val, (f j (scalarTimeClamp d.T hT.le r))^2 := by
    rw [← covariance_self (hZG.hasGaussianLaw_eval (j,t)).aemeasurable, hE]
    exact setIntegral_congr_fun measurableSet_Ioc (fun _ _ => (pow_two _).symm)
  refine ⟨J,K,L,hJI,hKI,hLI,hJnt.snd,?_ ,?_ ,?_⟩
  · rw [hX,hVar]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
      change u (clamp s)^2 = _
      rw [hClamp hs]
  · rw [variance_add_prod hG.snd.snd.memLp_two hL.memLp_two,hVar,hVar]
    have hI : ∀ j, IntegrableOn (fun r => (f j (scalarTimeClamp d.T hT.le r))^2)
        (Ioc (0 : ℝ) t.val) := by
      intro j
      apply Integrable.of_bound (((hm j).comp (scalarTimeClamp d.T hT.le).continuous.measurable).pow_const 2).aestronglyMeasurable (B^2)
      exact ae_of_all _ fun r => by
        rw [Real.norm_eq_abs,abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hBound j _) 2
    rw [← integral_add (hI (some false)) (hI none)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change (η (clamp s)*ρ (clamp s))^2+(η (clamp s)*Real.sqrt (1-(ρ (clamp s))^2))^2 = _
    rw [hClamp hs,mul_pow,mul_pow, Real.sq_sqrt]
    · ring
    · have h := pow_le_pow_left₀ (abs_nonneg _) (hρB s) 2
      simpa only [sq_abs,one_pow,sub_nonneg] using h
  · rw [hCov,hE]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
      change u (clamp s)*(η (clamp s)*ρ (clamp s)) = _
      rw [hClamp hs]

/-- The affine conditional factor mean at a point-start Gaussian
trace can be frozen near the physical price band. The extended mean
has a uniform bound at every derivative order. -/
theorem exists_bounded_smooth_gaussianMean_extension
    {D U : Set ℝ} (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (m b : ℝ) :
    ∃ (M : ℝ → ℝ) (K : Set ℝ), IsCompact K ∧ K ⊆ U ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) M ∧
      (∀ x ∈ D, M =ᶠ[𝓝 x] fun y => m + b*y) ∧
      (∀ x ∉ K, M x = 0) ∧
      ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |iteratedDeriv n M x| ≤ B := by
  obtain ⟨χ,K,hK,hKU,hχ,hZero,hOne⟩ :=
    DufetelleMath.Analysis.exists_compact_cutoff_one_near_compact hD hU hDU
  let M := fun x => χ x * (m + b*x)
  have hM : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) M := hχ.mul (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hM₀ (x : ℝ) (hx : x ∉ K) : M x = 0 := by simp [M,hZero x hx]
  refine ⟨M,K,hK,hKU,hM,fun x hx => ?_,hM₀,fun n => ?_⟩
  · filter_upwards [hOne x hx] with y hy
    simp [M,hy]
  · have hC : Continuous (fun x => |iteratedDeriv n M x|) :=
      (ContDiff.continuous_iteratedDeriv n hM (by simp)).abs
    obtain ⟨B,hB⟩ := hK.bddAbove_image hC.continuousOn
    refine ⟨max 0 B, le_max_left _ _,fun x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
    · have hN : ∀ᶠ y in 𝓝 x, y ∉ K := hK.isClosed.isOpen_compl.mem_nhds hx
      have he : M =ᶠ[𝓝 x] (0 : ℝ → ℝ) := hN.mono hM₀
      rw [he.iteratedDeriv_eq n, iteratedDeriv_const_zero, abs_zero]
      exact le_max_left _ _

end DufetelleMath.MathematicalFinance

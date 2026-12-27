/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.RealWeakFactorFirst
import LSV.StrongExistence.FactorFirstPricePrefactor
import LSV.StrongExistence.OpenFactorLocalization
import LSV.Classical.OriginalSourceDerivativeGrowth
import LSV.OriginalScalarLipschitz

/-! Compact price bounds for the original price-dependent real profile. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 6500000

namespace LSV

private theorem eq_univ_of_ae_closed_real (s : Set ℝ) (hs : IsClosed s)
    (hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ s) : ∀ x : ℝ, x ∈ s := by
  intro x
  have hd : Dense s := Measure.dense_of_ae hae
  apply (hs.closure_subset_iff.mpr subset_rfl)
  rw [hd.closure_eq]
  exact mem_univ x

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {lam : ℝ} {hlam : 0 ≤ lam} {μ₀ : ProbabilityMeasure (ℝ × ℝ)}

/-- The spatially continuous sections in (H4) inherit the derivative
bound of the periodic logarithmic approximations. The extension from
almost-everywhere convergence uses continuity of those original sections. -/
theorem real_logVariance_price_lipschitz
    (d : OriginalLSVCoefficientValues) (h : d.ClassicalSourceDerivatives)
    (hEll : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun z : ℝ × ℝ => d.ell (t,z))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ x y z : ℝ,
      |d.ell (t,(x,z))-d.ell (t,(y,z))| ≤ (C*Real.exp (z^2))*|x-y| := by
  let f := fun n => originalLogVarianceApproximation d.T n d.ell
  have hp := originalLogVarianceApproximation_properties d.T d.ell d.ell_measurable d.ell_subquadratic
  have hb := originalLogVarianceApproximation_derivative_properties d.T d.ell h.ellX
    d.ell_measurable h.ellX_measurable d.ell_subquadratic h.ellX_growth (1,0) h.ellX_weak
  obtain ⟨C,hC,hCb⟩ := hb.1 1 zero_lt_one
  have hDer (n : ℕ) (t x z : ℝ) :
      HasDerivAt (fun x => f n (t,(x,z))) (fderiv ℝ (f n) (t,(x,z)) (0,(1,0))) x := by
    have hfn : Differentiable ℝ (f n) := (hp.1 n).differentiable (by simp)
    exact (hfn _).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x z)))
  have hLip (n : ℕ) (t x y z : ℝ) :
      |f n (t,(x,z))-f n (t,(y,z))| ≤ (C*Real.exp (z^2))*|x-y| := by
    simp only [← Real.norm_eq_abs]
    apply Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u (_ : u ∈ univ) => (hDer n t u z).differentiableAt) _ convex_univ (mem_univ y) (mem_univ x)
    intro w _
    rw [(hDer n t w z).deriv,Real.norm_eq_abs]
    simpa only [one_mul] using hCb n (t,(w,z))
  have hAE : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ᵐ z : ℝ × ℝ ∂volume,
      Tendsto (fun n => f n (t,z)) atTop (𝓝 (d.ell (t,z))) := by
    have hh : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂(volume.restrict (Icc 0 d.T)).prod volume,
        Tendsto (fun n => f n w) atTop (𝓝 (d.ell w)) := by
      rw [Measure.restrict_prod_eq_prod_univ,← Measure.volume_eq_prod]
      rw [show Icc 0 d.T ×ˢ (univ : Set (ℝ × ℝ)) = {z : CoefficientSpace | z.1 ∈ Icc 0 d.T}
        from Set.prod_univ]
      exact hp.2.2.2.2.2.mono (fun _ hw => hw.1)
    exact Measure.ae_ae_of_ae_prod hh
  refine ⟨C,hC,?_⟩
  filter_upwards [hAE,hEll] with t ht hct
  have hs : ∀ᵐ z : ℝ ∂volume, ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n => f n (t,(x,z))) atTop (𝓝 (d.ell (t,(x,z)))) := by
    have ht' : ∀ᵐ w : ℝ × ℝ ∂volume.prod volume,
        Tendsto (fun n => f n (t,w)) atTop (𝓝 (d.ell (t,w))) := by
      rwa [← Measure.volume_eq_prod]
    have hswap : ∀ᵐ w : ℝ × ℝ ∂volume.prod volume,
        Tendsto (fun n => f n (t,(w.2,w.1))) atTop (𝓝 (d.ell (t,(w.2,w.1)))) :=
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae ht'
    exact Measure.ae_ae_of_ae_prod hswap
  have hGoodZ : ∀ᵐ z : ℝ ∂volume, ∀ x y,
      |d.ell (t,(x,z))-d.ell (t,(y,z))| ≤ (C*Real.exp (z^2))*|x-y| := by
    filter_upwards [hs] with z hz
    have hL (x : ℝ) : Continuous (fun y => d.ell (t,(y,z))) :=
      hct.comp (continuous_id.prodMk continuous_const)
    have h1 : ∀ᵐ x : ℝ ∂volume, ∀ y : ℝ,
        |d.ell (t,(x,z))-d.ell (t,(y,z))| ≤ (C*Real.exp (z^2))*|x-y| := by
      filter_upwards [hz] with x hx
      apply eq_univ_of_ae_closed_real _
        (isClosed_le (continuous_const.sub (hL x)).abs
          (continuous_const.mul (continuous_const.sub continuous_id).abs))
      filter_upwards [hz] with y hy
      exact le_of_tendsto ((hx.sub hy).abs) (Eventually.of_forall (fun n => hLip n t x y z))
    intro x y
    apply eq_univ_of_ae_closed_real _
      (isClosed_le ((hL y).sub continuous_const).abs
        (continuous_const.mul (continuous_id.sub continuous_const).abs)) _ x
    exact h1.mono (fun _ hw => hw y)
  intro x y z
  have hc₁ (x : ℝ) : Continuous (fun z => d.ell (t,(x,z))) :=
    hct.comp (continuous_const.prodMk continuous_id)
  apply eq_univ_of_ae_closed_real _
    (isClosed_le ((hc₁ x).sub (hc₁ y)).abs (by fun_prop)) _ z
  exact hGoodZ.mono (fun _ hw => hw x y)

noncomputable def WholeSpaceDensityCurve.realPricePrefactor
    (_C : d.WholeSpaceDensityCurve hT lam hlam μ₀) (w : CoefficientSpace) : ℝ × ℝ :=
  factorFirstPricePrefactor w.2.1 (d.a (w.1,w.2.1)) (Real.sqrt (Real.exp (d.ell w))) (d.rho w)

theorem WholeSpaceDensityCurve.factor_first_price_split
    (C : d.WholeSpaceDensityCurve hT lam hlam μ₀) (H : WholeSpaceGeneratorFluxes C)
    (t : ℝ) (z : ℝ × ℝ) :
    ((C.factorFirstCoefficients H).priceB (t,z),(C.factorFirstCoefficients H).priceU (t,z)) =
      (Real.sqrt (d.wholeSpaceConditionalMoment C.density (t,z.1)))⁻¹ • C.realPricePrefactor (t,z) := by
  let M := d.wholeSpaceConditionalMoment C.density (t,z.1)
  dsimp only [WholeSpaceDensityCurve.factorFirstCoefficients,WholeSpaceDensityCurve.realPricePrefactor,
    wholeSpaceEffectiveVariance,factorFirstPricePrefactor,factorFirstCorrelation]
  rw [Real.sqrt_div' _ (show 0 ≤ M from (H.core.conditional_positive _).le),
    Real.sqrt_mul' _ (Real.exp_pos _).le]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,div_eq_mul_inv,M] <;> ring

/-- Under (H4) and the spatial correlation hypothesis in Proposition
15.5, the prefactor verifies the compact price coefficient estimates. -/
theorem WholeSpaceDensityCurve.real_price_prefactor_local_bounds
    (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (h : d.ClassicalSourceDerivatives)
    (hEll : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun z : ℝ × ℝ => d.ell (t,z)))
    (La : ℝ) (hLa : 0 ≤ La)
    (ha : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ x y, |d.a (t,x)-d.a (t,y)| ≤ La*|x-y|)
    (hρ : ∀ K : Set (ℝ × ℝ), IsCompact K →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 d.T, ∀ x y z, (x,z) ∈ K → (y,z) ∈ K →
        |d.rho (t,(x,z)) - d.rho (t,(y,z))| ≤ L*|x-y|) :
    ∀ R : ℝ, 0 < R →
      ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
          ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ factorDomainCompact univ R,
            ‖C.realPricePrefactor (t,(x,z))‖ ≤ B ∧
            ‖C.realPricePrefactor (t,(y,z))‖ ≤ B ∧
            ‖C.realPricePrefactor (t,(x,z))-C.realPricePrefactor (t,(y,z))‖ ≤ L*|x-y| := by
  obtain ⟨Cb,hCb,hb⟩ := d.ell_subquadratic 1 zero_lt_one
  obtain ⟨Ce,hCe,he⟩ := d.real_logVariance_price_lipschitz h hEll
  intro R hR
  let K := Icc (-R) R ×ˢ Icc (-R) R
  let U := (Cb+R^2)/2
  obtain ⟨Lr,hLr,hr⟩ := hρ K (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,L,hB,hL,hCompare⟩ := factorFirstPricePrefactor_bounds (R := R) (M := d.amax)
    d.amin_pos (Real.exp_pos U).le hLa
    (show 0 ≤ Real.exp U*(Ce*Real.exp (R^2))/2 by positivity)
    hLr d.rhoStar_nonneg d.rhoStar_lt_one
  refine ⟨B,L,hB,hL,?_⟩
  filter_upwards [ha,he,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t hta hte ht
  intro x hx y hy z hz
  have hz₂ : z^2 ≤ R^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz.1) 2
  have hEllBound (w : ℝ) : d.ell (t,(w,z))/2 ∈ Icc (-U) U := by
    have hs := (hb t ht w z).trans (show Cb+1*z^2 ≤ Cb+R^2 by linarith only [hz₂])
    obtain ⟨hl,hu⟩ := abs_le.mp hs
    exact ⟨by dsimp only [U]; linarith only [hl],by dsimp only [U]; linarith only [hu]⟩
  have hRoot (w : ℝ) : |Real.sqrt (Real.exp (d.ell (t,(w,z))))| ≤ Real.exp U := by
    rw [← Real.exp_half,abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (hEllBound w).2
  have hInc : |Real.sqrt (Real.exp (d.ell (t,(x,z))))-Real.sqrt (Real.exp (d.ell (t,(y,z))))| ≤
      (Real.exp U*(Ce*Real.exp (R^2))/2)*|x-y| := by
    rw [← Real.exp_half,← Real.exp_half]
    have hh := abs_exp_sub_le_of_mem (hEllBound x) (hEllBound y)
    rw [← sub_div,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
    have hd := (hte x y z).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz₂) hCe) (abs_nonneg _))
    exact hh.trans (by
      calc
        _ ≤ Real.exp U * ((Ce * Real.exp (R^2) * |x-y|)/2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd (by norm_num)) (Real.exp_pos _).le
        _ = _ := by ring)
  exact hCompare hx hy (d.a_bounds t ht x) (d.a_bounds t ht y) (hRoot x) (hRoot y)
    (d.rho_bound t ht x z) (d.rho_bound t ht y z) (hta x y) hInc (hr t ht x y z ⟨hx,hz.1⟩ ⟨hy,hz.1⟩)

end OriginalLSVCoefficientValues
end LSV

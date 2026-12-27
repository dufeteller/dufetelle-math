/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveM1
import LSV.Heston.Estimates.PeriodicMoments

/-! Transfer the actual primitive bounds through the *inner* G0 smoothing.
The asymmetric exponents of P3 survive the cutoff and time extension. -/
open MeasureTheory Set
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston
variable {a : LocalVariance} {P : PositiveParameters}

theorem PositiveInput.periodic_log_bounds (F : PositiveInput a P) (n k : ℕ) (t x z : ℝ)
    (hx : |x| ≤ driftTorusRadius k) (hz : |z| ≤ driftTorusRadius k) :
    let l := originalLogVarianceApproximation a.T k (F.coefficients n).ell (t,(x,z));
    -(P.logLower+P.gamma+P.mMinus)-P.gamma*max (-z) 0-P.mMinus*max z 0 ≤ l ∧
    l ≤ P.logUpper+P.omega+P.mv+P.omega*max (-z) 0+P.mv*max z 0 := by
  intro l
  let L := -(P.logLower+P.gamma+P.mMinus)-P.gamma*max (-z) 0-P.mMinus*max z 0
  let U := P.logUpper+P.omega+P.mv+P.omega*max (-z) 0+P.mv*max z 0
  have hLL : 0 ≤ P.logLower := le_max_left _ _
  have hUU : 0 ≤ P.logUpper := le_max_left _ _
  have hL : L ≤ 0 := by
    dsimp [L]
    have h₁ := mul_nonneg P.gamma_nonneg (le_max_right (-z) 0)
    have h₂ := mul_nonneg P.mMinus_nonneg (le_max_right z 0)
    linarith only [hLL,P.gamma_nonneg,P.mMinus_nonneg,h₁,h₂]
  have hU : 0 ≤ U := by
    dsimp [U]
    have h₁ := mul_nonneg P.omega_nonneg (le_max_right (-z) 0)
    have h₂ := mul_nonneg P.mv_nonneg (le_max_right z 0)
    linarith only [hUU,P.omega_nonneg,P.mv_nonneg,h₁,h₂]
  let d := F.coefficients n
  let f := extendedSpaceTimeCoefficient a.T d.ell
  let G := fun u : CoefficientSpace => f ((t,(x,z))-u)
  let σ := coefficientSpaceKernelMeasure k
  have hm : Measurable f := extendedSpaceTimeCoefficient_measurable a.T d.ell d.ell_measurable
  have hG : Measurable G := hm.comp (show Measurable (fun u : CoefficientSpace => (t,(x,z))-u) by fun_prop)
  have hg : ∀ᵐ u ∂σ, L ≤ G u ∧ G u ≤ U := by
    filter_upwards [coefficientSpaceKernelMeasure_support k] with u hu
    change |u.2.2| ≤ 1 at hu
    have hu' := abs_le.mp hu
    change L ≤ extendedSpaceTimeCoefficient a.T d.ell (t-u.1,(x-u.2.1,z-u.2.2)) ∧
      extendedSpaceTimeCoefficient a.T d.ell (t-u.1,(x-u.2.1,z-u.2.2)) ≤ U
    by_cases ht : t-u.1 ∈ Icc 0 a.T
    · simp only [extendedSpaceTimeCoefficient,ite_eq_left ht]
      change L ≤ F.logV (t-u.1,(x-u.2.1,z-u.2.2)) ∧ F.logV (t-u.1,(x-u.2.1,z-u.2.2)) ≤ U
      have hb := F.logV_bounds (t-u.1) ht (x-u.2.1) (z-u.2.2)
      have hp : max (z-u.2.2) 0 ≤ max z 0+1 := max_le (by linarith [le_max_left z 0]) (by linarith [le_max_right z 0])
      have hn : max (-(z-u.2.2)) 0 ≤ max (-z) 0+1 := max_le (by linarith [le_max_left (-z) 0]) (by linarith [le_max_right (-z) 0])
      refine ⟨?_,?_⟩
      · dsimp [L]
        linarith only [hb.1,mul_le_mul_of_nonneg_left hp P.mMinus_nonneg,mul_le_mul_of_nonneg_left hn P.gamma_nonneg]
      · dsimp [U]
        linarith only [hb.2,mul_le_mul_of_nonneg_left hp P.mv_nonneg,mul_le_mul_of_nonneg_left hn P.omega_nonneg]
    · simpa only [extendedSpaceTimeCoefficient,ite_eq_right ht] using And.intro hL hU
  have hi : Integrable G σ := by
    refine (integrable_const (U-L)).mono' hG.aestronglyMeasurable ?_
    filter_upwards [hg] with u hu
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  let m := ∫ u, G u ∂σ
  have hml : L ≤ m := by
    have h := integral_mono_ae (integrable_const L) hi (hg.mono (fun _ h => h.1))
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hmu : m ≤ U := by
    have h := integral_mono_ae hi (integrable_const U) (hg.mono (fun _ h => h.2))
    simpa only [integral_const,probReal_univ,one_smul] using h
  let c := coefficientFactorCutoff k x * coefficientFactorCutoff k z
  have hc : 0 ≤ c := mul_nonneg (coefficientFactorCutoff k).nonneg (coefficientFactorCutoff k).nonneg
  have hc₁ : c ≤ 1 := by
    simpa only [one_mul] using mul_le_mul ((coefficientFactorCutoff k).le_one (x := x))
      ((coefficientFactorCutoff k).le_one (x := z)) ((coefficientFactorCutoff k).nonneg (x := z)) (zero_le_one : (0:ℝ)≤1)
  have hl : l = c*m := by
    change originalLogVarianceApproximation a.T k d.ell (t,(x,z)) = _
    unfold originalLogVarianceApproximation
    rw [periodicSpaceTimeCoefficient_centered_value _ _ _ hx hz,coefficientSpaceMollify_average]
  change L ≤ l ∧ l ≤ U
  rw [hl]
  exact ⟨(by nlinarith only [mul_nonneg (sub_nonneg.mpr hc₁) (neg_nonneg.mpr hL)] :
      L ≤ c*L).trans (mul_le_mul_of_nonneg_left hml hc),
    (mul_le_mul_of_nonneg_left hmu hc).trans (mul_le_of_le_one_left hU hc₁)⟩

/-- The positive half-line rate is sufficient for reciprocal diffusion.
The coarser polynomial power here only costs positive moments. -/
theorem PositiveInput.periodic_inverse_eta (F : PositiveInput a P) (n k : ℕ) (t z : ℝ)
    (hz : |z| ≤ driftTorusRadius k) :
    let d := F.coefficients n
    let η := originalDiffusionApproximation a.T d.etaMax k d.eta (t,z)
    0 < η ∧ η⁻¹ ≤ (3*Real.exp (P.lambda*Real.log 2)/P.sMinus)*Real.exp ((1+P.lambda)*max (z+1) 0) := by
  intro d η
  let K := 3*Real.exp (P.lambda*Real.log 2)/P.sMinus
  let E := K*Real.exp ((1+P.lambda)*max (z+1) 0)
  let B := E⁻¹
  have hK : 0 < K := div_pos (by positivity) P.sMinus_pos
  have hE : 0 < E := mul_pos hK (Real.exp_pos _)
  have hB : 0 < B := inv_pos.mpr hE
  have hfloor (u w : ℝ) (hu : u ∈ Icc 0 a.T) (hw : w ≤ z+1) : B ≤ d.eta (u,w) := by
    have he := (F.logEta_bounds n u hu w).1
    have h := F.logEta_inverse_envelope n u hu w
    rw [abs_of_pos (inv_pos.mpr he)] at h
    have hmono : K*Real.exp ((1+P.lambda)*max w 0) ≤ E :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le_max hw le_rfl)
        (by linarith [P.lambda_nonneg]))) hK.le
    change E⁻¹ ≤ F.logEta n (u,w)
    have hb := (inv_le_inv₀ hE (inv_pos.mpr he)).mpr (h.trans hmono)
    simpa only [inv_inv] using hb
  have hmax : B ≤ d.etaMax := (hfloor 0 (z+1) ⟨le_rfl,a.T_pos.le⟩ le_rfl).trans
    (d.eta_bounds 0 ⟨le_rfl,a.T_pos.le⟩ (z+1)).2
  let f := extendedFactorDiffusion a.T d.etaMax d.eta
  have hm : Measurable f := extendedFactorDiffusion_measurable a.T d.etaMax d.eta d.eta_measurable
  have hf : ∀ w, 0 < f w ∧ f w ≤ d.etaMax :=
    extendedFactorDiffusion_bounds a.T d.etaMax d.etaMax_pos d.eta fun u hu y => d.eta_bounds u hu y
  have hlow : ∀ᵐ u ∂coefficientKernelMeasure k, B ≤ f (t-u.1,z-u.2) := by
    filter_upwards [coefficientKernelMeasure_factor_support k] with u hu
    have hsup := abs_le.mp hu
    by_cases ht : t-u.1 ∈ Icc 0 a.T
    · change B ≤ extendedFactorDiffusion a.T d.etaMax d.eta (t-u.1,z-u.2)
      simp only [extendedFactorDiffusion,ite_eq_left ht]
      exact hfloor _ _ ht (by linarith [hsup.1])
    · change B ≤ extendedFactorDiffusion a.T d.etaMax d.eta (t-u.1,z-u.2)
      simpa only [extendedFactorDiffusion,ite_eq_right ht] using hmax
  have hmean : B ≤ lsvMollify k f (t,z) := by
    rw [lsvMollify_eq_kernel_average]
    have hi := positive_factor_average_integrable k f hm d.etaMax d.etaMax_pos.le hf t z
    have h := integral_mono_ae (integrable_const B) hi hlow
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hη : B ≤ η := hmean.trans
    (periodicFactorDiffusion_centered_bounds k f hm d.etaMax d.etaMax_pos.le hf t z hz).1
  refine ⟨hB.trans_le hη,?_⟩
  have hinv := (inv_le_inv₀ (hB.trans_le hη) hB).mpr hη
  change η⁻¹ ≤ E
  simpa only [B,inv_inv] using hinv

end
end LSV.PositiveFactor.Scaffold

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockWeightedVarianceCalibrationC11
import DufetelleMath.MathematicalFinance.VarianceClockCalibratedSmoothPathPrice
import DufetelleMath.MathematicalFinance.VarianceClockGridPayoff

/-! Recalibrated risk for smooth physical log-spot grid payoffs under weighted variance calibration. -/

open Filter LSV MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace DufetelleMath.MathematicalFinance

/-- Smooth finite-grid log-spot payoffs have a recalibrated L² adjoint
for the weighted realized-variance curve on the actual physical family. -/
theorem exists_weightedRealizedVariance_calibrated_grid_price_L2_adjoint
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hWc : ∀ ω, Continuous (W · ω))
    (V : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hVm : Measurable V)
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t)) (hV₀ : ∀ ω t, 0 ≤ V ω t)
    {v₂ v₄ mmin mmax : ℝ} (hv₄ : 0 ≤ v₄) (hm : 0 < mmin)
    (hMean : ∀ t, (∫ ω,V ω t ∂μ) ∈ Icc mmin mmax)
    (hDV : ∀ t, Filter.Tendsto (fun s => ∫ ω, |V ω s-V ω t| ∂μ) (𝓝 t) (𝓝 0))
    (hV₂ : ∀ t, MemLp (fun ω => V ω t) 2 μ ∧ Real.sqrt (∫ ω,(V ω t)^2 ∂μ) ≤ v₂)
    (hV₄ : ∀ t, Integrable (fun ω => (V ω t)^4) μ)
    (hFourth : ∀ t, (∫ ω,(V ω t)^4 ∂μ) ≤ v₄^4)
    (x₀ : Ω → ℝ) (hx₀ : StronglyMeasurable[ℱ ⟨0,le_rfl,hT.le⟩] x₀)
    {R₀ : ℝ} (hxBound : ∀ᵐ ω ∂μ, |x₀ ω| ≤ R₀)
    {h h' h'' h''' w w' w'' : ℝ → ℝ}
    (hD : ∀ x, HasDerivAt h (h' x) x) (hD' : ∀ x, HasDerivAt h' (h'' x) x)
    (hD'' : ∀ x, HasDerivAt h'' (h''' x) x) (hp : ∀ x, 0 < h x) (hSign : ∀ x, 0 ≤ h' x+h'' x)
    {hmin H H₁ H₂ L L₂ B wmin wmax W₁ W₂ : ℝ} (hhmin : 0 < hmin)
    (hRange : ∀ x, h x ∈ Icc hmin H) (hFirst : ∀ x, |h' x| ≤ H₁) (hSecond : ∀ x, |h'' x| ≤ H₂)
    (hL : ∀ x, |h' x+h'' x| ≤ L) (hL₂ : ∀ x, |h'' x+h''' x| ≤ L₂) (hB : ∀ x, |h x+h' x| ≤ B)
    (hwmin : 0 < wmin) (hwRange : ∀ x, w x ∈ Icc wmin wmax)
    (hwD : ∀ x, HasDerivAt w (w' x) x) (hwD' : ∀ x, HasDerivAt w' (w'' x) x)
    (hwB : ∀ x, |w' x| ≤ W₁) (hwB' : ∀ x, |w'' x| ≤ W₂)
    (g₀ : C(Icc (0 : ℝ) d.T, ℝ)) (hg₀ : ∀ t, 0 < g₀ t)    {ι : Type*} [Fintype ι] (fixing : ι → Icc (0 : ℝ) d.T)
    (payoff : (ι → ℝ) → ℝ) (Dpayoff : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ)
    {Bp Lp₀ Kp : ℝ} (hPay : Continuous payoff) (hDPay : Continuous Dpayoff)
    (hLp : 0 ≤ Lp₀) (hKp : 0 ≤ Kp) (hPB : ∀ x, |payoff x| ≤ Bp)
    (hDPB : ∀ x, ‖Dpayoff x‖ ≤ Lp₀) (hPLip : ∀ x z, |payoff x-payoff z| ≤ Lp₀*‖x-z‖)
    (hPT : ∀ x z, |payoff z-payoff x-Dpayoff x (z-x)| ≤ Kp*‖z-x‖^2) :
    let P := C(Icc (0 : ℝ) d.T,ℝ)
    let ν := varianceClockTimeMeasure d.T
    let ℱc := relativeCompletedFiltration μ ℱ
    ∃ (X N : P → Ω → P) (M U : P → P) (R : Icc (0 : ℝ) d.T × Icc (0 : ℝ) d.T → ℝ)
      (p adj : Lp ℝ 2 ν) (DP D : P →L[ℝ] ℝ),
      (∀ u, Measurable (X u) ∧ StronglyAdapted ℱc (fun t ω => X u ω t) ∧
        Measurable (N u) ∧ Martingale (fun t ω => N u ω t) ℱc μ ∧
        d.IsFiniteEnergyItoIntegral hT.le μ ℱc W
          (d.progressiveRealExtension hT.le (fun t ω => h (X u ω t)*(u t*Real.sqrt (V ω t))))
          (fun t ω => N u ω t) ∧
        ∀ᵐ ω ∂μ, ∀ t, X u ω t = x₀ ω+N u ω t-∫ s in (0 : ℝ)..(t : ℝ),
          let r := scalarTimeClamp d.T hT.le s
          (u r*h (X u ω r))^2*V ω r/2) ∧
      (∀ v t, M v t = varianceClockOccupation μ (fun ω => V ω t) (fun ω => X v ω t) (fun x => w x*(h x)^2)) ∧
      (∀ᶠ g in 𝓝 g₀, (∀ t, 0 < U g t) ∧ (U g)^2*M (U g) = g ∧
        ∀ v, (∀ t, 0 < v t) → v^2*M v = g → v = U g) ∧
      Measurable R ∧ (∀ t s, t < s → R (t,s) = 0) ∧
      (∀ᵐ s ∂ν, p s = 2*U g₀ s*M (U g₀) s*adj s +
        ∫ t in Ici s,R (t,s)*((U g₀ t)^2*adj t) ∂ν) ∧
      (∀ v : Lp ℝ 2 ν, (∀ᵐ s ∂ν, p s = 2*U g₀ s*M (U g₀) s*v s +
        ∫ t in Ici s,R (t,s)*((U g₀ t)^2*v t) ∂ν) → v = adj) ∧
      HasFDerivAt (fun u => ∫ ω,payoff (fun i => X u ω (fixing i)) ∂μ) DP (U g₀) ∧
      (∀ k, DP k = ∫ t,p t*k t ∂ν) ∧
      HasFDerivAt (fun g => ∫ ω,payoff (fun i => X (U g) ω (fixing i)) ∂μ) D g₀ ∧
      (∀ k, D k = ∫ t,adj t*k t ∂ν) ∧
      ∃ C ≥ 0, ∀ᶠ g in 𝓝 g₀,
        |(∫ ω,payoff (fun i => X (U g) ω (fixing i)) ∂μ)-
          (∫ ω,payoff (fun i => X (U g₀) ω (fixing i)) ∂μ)-
          (∫ t,adj t*(g-g₀) t ∂ν)| ≤ C*‖g-g₀‖^2 := by
  intro P ν ℱc
  obtain ⟨hqD,hqD',hqRange,hqB,hqB'⟩ := varianceClock_weightedVarianceProfile_bounds
    hD hD' hwD hwD' hhmin hwmin hRange hwRange hFirst hSecond hwB hwB'
  have hUpper (x : ℝ) : h x ≤ H := (hRange x).2
  have hc : Continuous h := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  have hC'' : Continuous h'' := continuous_iff_continuousAt.mpr (fun x => (hD'' x).continuousAt)
  obtain ⟨F,hF,_⟩ := exists_varianceClockLamperti_orderIso hc hp hUpper
  obtain ⟨hDa,ha',hSign',hALip,hABound⟩ :=
    varianceClockLamperti_drift_profile hD hD' hC'' hp F hF hSign hUpper hL hB
  have hH : 0 ≤ H := (hp 0).le.trans (hUpper 0)
  have hH₁ : 0 ≤ H₁ := (abs_nonneg _).trans (hFirst 0)
  have hL₀ : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hL₂₀ : 0 ≤ L₂ := (abs_nonneg _).trans (hL₂ 0)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hQ₁ : 0 ≤ W₁*H^2+2*wmax*H*H₁ := (abs_nonneg _).trans (hqB 0)
  have hQ₂ : 0 ≤ W₂*H^2+4*W₁*H*H₁+2*wmax*H₁^2+2*wmax*H*H₂ :=
    (abs_nonneg _).trans (hqB' 0)
  have hADLip := varianceClockLamperti_drift_derivative_lipschitz hD hD' hD'' hp F hF
    hH hH₁ hL₀ hL₂₀ hUpper hFirst hL hL₂
  obtain ⟨hf,hf',hDf,hFLip,hFTaylor⟩ := varianceClockLamperti_weight_taylor_bounds hD hp F hF hqD hqD'
    hH hH₁ hQ₁ hQ₂ hUpper hFirst hqB hqB'
  have hQmin : 0 < wmin*hmin^2 := mul_pos hwmin (sq_pos_of_pos hhmin)
  let G : C(ℝ,ℝ) := ⟨F.symm,F.symm.continuous⟩
  have hId (x : ℝ) : HasDerivAt id 1 x := hasDerivAt_id x
  have hConst (x : ℝ) : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
  obtain ⟨_,hG',hGB,hGL,hGQ⟩ := varianceClockLamperti_weight_taylor_bounds hD hp F hF hId hConst
    hH hH₁ (W₁ := 1) (W₂ := 0) (by norm_num) (by norm_num) hUpper hFirst
    (by intro z; norm_num) (by intro z; norm_num)
  let G' := fun z => h (F.symm z)
  have hGc' : Continuous G' := by simpa only [G',one_mul] using hG'
  have hGB' (z : ℝ) : |G' z| ≤ H := by simpa only [G',one_mul] using hGB z
  have hGL' (z x : ℝ) : |G z-G x| ≤ H*|z-x| := by
    change |F.symm z-F.symm x| ≤ H*|z-x|
    simpa only [id_eq,one_mul] using hGL z x
  have hGQ' (x z : ℝ) : |G z-G x-G' x*(z-x)| ≤ (H₁*H)*(z-x)^2 := by
    change |F.symm z-F.symm x-h (F.symm x)*(z-x)| ≤ _
    simpa only [id_eq,one_mul,zero_mul,zero_add] using hGQ x z
  obtain ⟨DPath,hPath,hDPath,_,hPathB,hDPathB,hPathLip,hPathTaylor⟩ :=
    varianceClock_grid_payoff_taylor fixing G G' G.continuous hGc' hH (mul_nonneg hH₁ hH)
      hGB' hGL' hGQ' payoff Dpayoff hPay hDPay hLp hKp hPB hDPB hPLip hPT
  have hz₀ := F.continuous.comp_stronglyMeasurable hx₀
  obtain ⟨J,Z,M,U,R,p,adj,DP,D,hZ,hM,hCal,hR,hCausal,hBack,hUnique,hPrice,hSource,hDeriv,hPair,C,hC,hRem⟩ :=
    exists_varianceClock_calibrated_smooth_path_price_adjoint hT μ ℱ W hW hWsq hW₂ hWc
      V hVm hVa hV₀ hv₄ hm hMean hDV hV₂ hV₄ hFourth (fun ω => F (x₀ ω)) hz₀ hDa ha' hSign'
      hf hf' (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hQmin
      hALip hADLip hABound (fun z => hqRange (F.symm z)) hDf hFLip hFTaylor g₀ hg₀
      (fun x => payoff (fun i => G (x (fixing i)))) DPath hPath hDPath
      (mul_nonneg hLp hH) (by positivity) hPathB hDPathB hPathLip hPathTaylor
  have hVa' : StronglyAdapted ℱc (fun t ω => V ω t) := fun t => (hVa t).mono (le_relativeCompletedFiltration μ ℱ t)
  obtain ⟨Rinit,hRinit⟩ := (isCompact_Icc.image F.continuous : IsCompact (F '' Icc (-R₀) R₀)).isBounded.exists_norm_le
  have hF₀ : ∀ᵐ ω ∂μ, |F (x₀ ω)| ≤ Rinit :=
    hxBound.mono (fun ω h => by simpa only [Real.norm_eq_abs] using hRinit _ ⟨x₀ ω,abs_le.mp h,rfl⟩)
  have ha (x : ℝ) : |(h x+h' x)/2| ≤ B/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hB x) (by norm_num)
  let X := fun (u : P) ω => G.comp (Z u ω)
  have hN (u : P) := varianceClock_inverse_solves_logSpot d hT μ ℱc
    (relativeCompletedFiltration_idempotent μ ℱ) W (martingale_relativeCompleted μ ℱ W hW)
    (martingale_relativeCompleted μ ℱ _ hWsq) hW₂ hWc u V (Z u) (J u) hVa' (hZ u).2.2.2.2.1
    hV₀ (hZ u).2.1 (hZ u).2.2.1 hD hD' hC'' hp hUpper ha F hF x₀ hF₀
    (ae_of_all _ (hZ u).2.2.2.2.2)
  choose N hNm hNM hNI hEq using hN
  refine ⟨X,N,M,U,R,p,adj,DP,D,fun u => ⟨?_,?_,hNm u,hNM u,hNI u,hEq u⟩,
    hM,hCal,hR,hCausal,hBack,hUnique,hPrice,hSource,hDeriv,hPair,C,hC,hRem⟩
  · exact ContinuousMap.measurable_iff_eval.mpr (fun t =>
      G.continuous.measurable.comp ((ContinuousMap.measurable_eval t).comp (hZ u).2.2.2.1))
  · exact fun t => G.continuous.comp_stronglyMeasurable ((hZ u).2.2.2.2.1 t)

end DufetelleMath.MathematicalFinance

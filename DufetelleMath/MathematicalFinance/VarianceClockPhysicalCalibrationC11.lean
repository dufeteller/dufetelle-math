/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockCommonDriverCalibrationC11
import DufetelleMath.MathematicalFinance.VarianceClockLamperti
import DufetelleMath.MathematicalFinance.VarianceClockPhysicalIto

/-! Locally Lipschitz calibration derivatives in the physical log-spot model. -/

open LSV MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DufetelleMath.MathematicalFinance

/-- The physical profile gives a Lipschitz derivative of the
Lamperti drift when the next physical derivative is bounded. -/
theorem varianceClockLamperti_drift_derivative_lipschitz
    {h h' h'' h''' : ℝ → ℝ}
    (hD : ∀ x, HasDerivAt h (h' x) x) (hD' : ∀ x, HasDerivAt h' (h'' x) x)
    (hD'' : ∀ x, HasDerivAt h'' (h''' x) x) (hp : ∀ x, 0 < h x) (F : ℝ ≃o ℝ)
    (hF : (F : ℝ → ℝ) = lampertiWindowCoordinate (fun z => (h z)^2-1))
    {H H₁ L L₂ : ℝ} (hH : 0 ≤ H) (hH₁ : 0 ≤ H₁) (hL : 0 ≤ L) (hL₂ : 0 ≤ L₂)
    (hBound : ∀ x, h x ≤ H) (hFirst : ∀ x, |h' x| ≤ H₁)
    (hSecond : ∀ x, |h' x+h'' x| ≤ L) (hThird : ∀ x, |h'' x+h''' x| ≤ L₂) :
    let a' := fun z => ((h' (F.symm z)+h'' (F.symm z))/2)*h (F.symm z)
    ∀ x y, |a' x-a' y| ≤ (((L₂/2)*H+(L/2)*H₁)*H)*|x-y| := by
  intro a' x y
  have hc : Continuous h := continuous_iff_continuousAt.mpr (fun z => (hD z).continuousAt)
  let g := fun z => (h' z+h'' z)/2
  let g' := fun z => (h'' z+h''' z)/2
  have hG (z : ℝ) : HasDerivAt g (g' z) z := ((hD' z).add (hD'' z)).div_const 2
  let b := fun z => (g' (F.symm z)*h (F.symm z)+g (F.symm z)*h' (F.symm z))*h (F.symm z)
  have hD₂ (z : ℝ) : HasDerivAt a' (b z) z :=
    ((hG (F.symm z)).mul (hD (F.symm z))).comp z (hasDerivAt_varianceClockLamperti_inverse hc hp F hF z)
  have hB (z : ℝ) : |b z| ≤ ((L₂/2)*H+(L/2)*H₁)*H := by
    let v := F.symm z
    have hg : |g v| ≤ L/2 := by
      dsimp only [g]
      rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (hSecond v) (by norm_num)
    have hg' : |g' v| ≤ L₂/2 := by
      dsimp only [g']
      rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (hThird v) (by norm_num)
    change |(g' v*h v+g v*h' v)*h v| ≤ _
    rw [abs_mul,abs_of_nonneg (hp v).le]
    refine mul_le_mul ((abs_add_le _ _).trans ?_) (hBound v) (hp v).le (by positivity)
    rw [abs_mul,abs_mul,abs_of_nonneg (hp v).le]
    exact add_le_add (mul_le_mul hg' (hBound v) (hp v).le (by positivity))
      (mul_le_mul hg (hFirst v) (abs_nonneg _) (by positivity))
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hD₂ z).differentiableAt) (fun z _ => by rw [(hD₂ z).deriv,Real.norm_eq_abs]; exact hB z)
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h

/-- The observation weight in Lamperti coordinates has a bounded
first derivative and a uniform first-order Taylor remainder. -/
theorem varianceClockLamperti_weight_taylor_bounds
    {h h' w w' w'' : ℝ → ℝ} (hD : ∀ x, HasDerivAt h (h' x) x) (hp : ∀ x, 0 < h x)
    (F : ℝ ≃o ℝ) (hF : (F : ℝ → ℝ) = lampertiWindowCoordinate (fun z => (h z)^2-1))
    (hwD : ∀ x, HasDerivAt w (w' x) x) (hwD' : ∀ x, HasDerivAt w' (w'' x) x)
    {H H₁ W₁ W₂ : ℝ} (hH : 0 ≤ H) (hH₁ : 0 ≤ H₁) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂)
    (hBound : ∀ x, h x ≤ H) (hFirst : ∀ x, |h' x| ≤ H₁)
    (hwB : ∀ x, |w' x| ≤ W₁) (hwB' : ∀ x, |w'' x| ≤ W₂) :
    let f := fun z => w (F.symm z)
    let f' := fun z => w' (F.symm z)*h (F.symm z)
    Continuous f ∧ Continuous f' ∧ (∀ z, |f' z| ≤ W₁*H) ∧
      (∀ x z, |f x-f z| ≤ W₁*H*|x-z|) ∧
      ∀ x z, |f z-f x-f' x*(z-x)| ≤ ((W₂*H+W₁*H₁)*H)*(z-x)^2 := by
  intro f f'
  let Q := (W₂*H+W₁*H₁)*H
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hc : Continuous h := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  have hInv (z : ℝ) := hasDerivAt_varianceClockLamperti_inverse hc hp F hF z
  have hDf (z : ℝ) : HasDerivAt f (f' z) z := (hwD (F.symm z)).comp z (hInv z)
  let f'' := fun z => (w'' (F.symm z)*h (F.symm z)+w' (F.symm z)*h' (F.symm z))*h (F.symm z)
  have hD₂ (z : ℝ) : HasDerivAt f' (f'' z) z :=
    ((hwD' (F.symm z)).mul (hD (F.symm z))).comp z (hInv z)
  have hB (z : ℝ) : |f' z| ≤ W₁*H := by
    dsimp only [f']
    rw [abs_mul,abs_of_nonneg (hp _).le]
    exact mul_le_mul (hwB _) (hBound _) (hp _).le hW₁
  have hB' (z : ℝ) : |f'' z| ≤ Q := by
    dsimp only [f'',Q]
    rw [abs_mul,abs_of_nonneg (hp _).le]
    refine mul_le_mul ((abs_add_le _ _).trans ?_) (hBound _) (hp _).le (by positivity)
    rw [abs_mul,abs_mul,abs_of_nonneg (hp _).le]
    exact add_le_add (mul_le_mul (hwB' _) (hBound _) (hp _).le hW₂)
      (mul_le_mul (hwB _) (hFirst _) (abs_nonneg _) hW₁)
  have hLip (x y : ℝ) : |f x-f y| ≤ W₁*H*|x-y| := by
    simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hDf z).differentiableAt) (fun z _ => by rw [(hDf z).deriv,Real.norm_eq_abs]; exact hB z)
      (mem_univ y) (mem_univ x)
  have hLip' (x y : ℝ) : |f' x-f' y| ≤ Q*|x-y| := by
    simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hD₂ z).differentiableAt) (fun z _ => by rw [(hD₂ z).deriv,Real.norm_eq_abs]; exact hB' z)
      (mem_univ y) (mem_univ x)
  refine ⟨continuous_iff_continuousAt.mpr (fun z => (hDf z).continuousAt),
    continuous_iff_continuousAt.mpr (fun z => (hD₂ z).continuousAt),hB,hLip,?_⟩
  intro x z
  let r := fun y => f y-f x-f' x*(y-x)
  have hDr (y : ℝ) : HasDerivAt r (f' y-f' x) y := by
    have h : HasDerivAt (fun z => f z-f x-f' x*(id z-x)) (f' y-f' x*1) y :=
      ((hDf y).sub_const (f x)).sub (((hasDerivAt_id y).sub_const x).const_mul (f' x))
    simpa only [r,mul_one,id_eq] using h
  have hHyp (y : ℝ) (hy : y ∈ [[x,z]]) : ‖deriv r y‖ ≤ Q*|z-x| := by
    rw [(hDr y).deriv,Real.norm_eq_abs]
    refine (hLip' y x).trans (mul_le_mul_of_nonneg_left ?_ hQ)
    simpa only [Real.dist_eq,abs_sub_comm x y,abs_sub_comm x z] using Real.dist_left_le_of_mem_uIcc hy
  have he := (convex_uIcc x z).norm_image_sub_le_of_norm_deriv_le (fun y _ => (hDr y).differentiableAt)
    hHyp (left_mem_uIcc) (right_mem_uIcc)
  have h0 : r x = 0 := by simp only [r,sub_self,mul_zero]
  rw [h0,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at he
  exact he.trans_eq (by rw [mul_assoc,← sq,sq_abs])

/-- A bounded positive physical profile and the dissipativity sign
produce exact log-spot Itô paths and a locally C¹,¹ calibrated height. -/
theorem exists_varianceClock_calibration_localC11_for_logSpot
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
    {H H₁ L L₂ B wmin wmax W₁ W₂ : ℝ} (hUpper : ∀ x, h x ≤ H) (hFirst : ∀ x, |h' x| ≤ H₁)
    (hL : ∀ x, |h' x+h'' x| ≤ L) (hL₂ : ∀ x, |h'' x+h''' x| ≤ L₂) (hB : ∀ x, |h x+h' x| ≤ B)
    (hwmin : 0 < wmin) (hwRange : ∀ x, w x ∈ Icc wmin wmax)
    (hwD : ∀ x, HasDerivAt w (w' x) x) (hwD' : ∀ x, HasDerivAt w' (w'' x) x)
    (hwB : ∀ x, |w' x| ≤ W₁) (hwB' : ∀ x, |w'' x| ≤ W₂)
    (g₀ : C(Icc (0 : ℝ) d.T, ℝ)) (hg₀ : ∀ t, 0 < g₀ t) :
    let P := C(Icc (0 : ℝ) d.T, ℝ)
    let ℱc := relativeCompletedFiltration μ ℱ
    ∃ X N : P → Ω → P,
      (∀ u, Measurable (X u) ∧ StronglyAdapted ℱc (fun t ω => X u ω t) ∧
        Measurable (N u) ∧ Martingale (fun t ω => N u ω t) ℱc μ ∧
        d.IsFiniteEnergyItoIntegral hT.le μ ℱc W
          (d.progressiveRealExtension hT.le (fun t ω => h (X u ω t)*(u t*Real.sqrt (V ω t))))
          (fun t ω => N u ω t) ∧
        ∀ᵐ ω ∂μ, ∀ t, X u ω t = x₀ ω+N u ω t-∫ s in (0 : ℝ)..(t : ℝ),
          let r := scalarTimeClamp d.T hT.le s
          (u r*h (X u ω r))^2*V ω r/2) ∧
      ∃ R > 0, ∃ U : P → P,
        (∀ g ∈ Metric.ball g₀ R, (∀ t, 0 < U g t) ∧
          (∀ t, (U g t)^2*varianceClockOccupation μ (fun ω => V ω t) (fun ω => X (U g) ω t) w = g t) ∧
          ∀ v, (∀ t, 0 < v t) →
            (∀ t, (v t)^2*varianceClockOccupation μ (fun ω => V ω t) (fun ω => X v ω t) w = g t) → v = U g) ∧
        (∀ g ∈ Metric.ball g₀ R, HasFDerivAt U (fderiv ℝ U g) g) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ Metric.closedBall g₀ (R/4), ∀ g' ∈ Metric.closedBall g₀ (R/4),
          ‖fderiv ℝ U g'-fderiv ℝ U g‖ ≤ C*‖g'-g‖ := by
  classical
  intro P ℱc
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
  have hW₁ : 0 ≤ W₁ := (abs_nonneg _).trans (hwB 0)
  have hW₂' : 0 ≤ W₂ := (abs_nonneg _).trans (hwB' 0)
  have hADLip := varianceClockLamperti_drift_derivative_lipschitz hD hD' hD'' hp F hF
    hH hH₁ hL₀ hL₂₀ hUpper hFirst hL hL₂
  obtain ⟨hf,hf',hDf,hFLip,hFTaylor⟩ := varianceClockLamperti_weight_taylor_bounds hD hp F hF hwD hwD'
    hH hH₁ hW₁ hW₂' hUpper hFirst hwB hwB'
  have hz₀ := F.continuous.comp_stronglyMeasurable hx₀
  obtain ⟨J,Z,hZ,hCal⟩ := exists_varianceClock_calibration_localC11_from_driver hT μ ℱ W hW hWsq hW₂ hWc
    V hVm hVa hV₀ hv₄ hm hMean hDV hV₂ hV₄ hFourth (fun ω => F (x₀ ω)) hz₀ hDa ha' hSign'
    hf hf' (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hwmin
    hALip hADLip hABound (fun z => hwRange (F.symm z)) hDf hFLip hFTaylor g₀ hg₀
  have hVa' : StronglyAdapted ℱc (fun t ω => V ω t) := fun t => (hVa t).mono (le_relativeCompletedFiltration μ ℱ t)
  obtain ⟨R,hR⟩ := (isCompact_Icc.image F.continuous : IsCompact (F '' Icc (-R₀) R₀)).isBounded.exists_norm_le
  have hF₀ : ∀ᵐ ω ∂μ, |F (x₀ ω)| ≤ R :=
    hxBound.mono (fun ω h => by simpa only [Real.norm_eq_abs] using hR _ ⟨x₀ ω,abs_le.mp h,rfl⟩)
  have ha (x : ℝ) : |(h x+h' x)/2| ≤ B/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hB x) (by norm_num)
  let G : C(ℝ,ℝ) := ⟨F.symm,F.symm.continuous⟩
  let X := fun (u : P) ω => G.comp (Z u ω)
  have hN (u : P) := varianceClock_inverse_solves_logSpot d hT μ ℱc
    (relativeCompletedFiltration_idempotent μ ℱ) W (martingale_relativeCompleted μ ℱ W hW)
    (martingale_relativeCompleted μ ℱ _ hWsq) hW₂ hWc u V (Z u) (J u) hVa' (hZ u).2.2.2.2.1
    hV₀ (hZ u).2.1 (hZ u).2.2.1 hD hD' hC'' hp hUpper ha F hF x₀ hF₀
    (ae_of_all _ (hZ u).2.2.2.2.2)
  choose N hNm hNM hNI hEq using hN
  refine ⟨X,N,fun u => ⟨?_,?_,hNm u,hNM u,hNI u,hEq u⟩,hCal⟩
  · exact ContinuousMap.measurable_iff_eval.mpr (fun t =>
      G.continuous.measurable.comp ((ContinuousMap.measurable_eval t).comp (hZ u).2.2.2.1))
  · exact fun t => G.continuous.comp_stronglyMeasurable ((hZ u).2.2.2.2.1 t)

end DufetelleMath.MathematicalFinance

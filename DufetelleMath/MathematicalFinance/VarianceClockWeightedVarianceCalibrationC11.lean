/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockPhysicalCalibrationC11

/-! Physical weighted realized-variance profiles and locally C¹,¹ calibration. -/

open LSV MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The physical observation weight for weighted realized variance is
`w h²`, with lower and upper contrasts and two bounded derivatives. -/
theorem varianceClock_weightedVarianceProfile_bounds
    {h h' h'' w w' w'' : ℝ → ℝ}
    (hD : ∀ x, HasDerivAt h (h' x) x) (hD' : ∀ x, HasDerivAt h' (h'' x) x)
    (hwD : ∀ x, HasDerivAt w (w' x) x) (hwD' : ∀ x, HasDerivAt w' (w'' x) x)
    {hmin H H₁ H₂ wmin wmax W₁ W₂ : ℝ} (hh : 0 < hmin) (hw : 0 < wmin)
    (hRange : ∀ x, h x ∈ Icc hmin H) (hwRange : ∀ x, w x ∈ Icc wmin wmax)
    (hFirst : ∀ x, |h' x| ≤ H₁) (hSecond : ∀ x, |h'' x| ≤ H₂)
    (hwFirst : ∀ x, |w' x| ≤ W₁) (hwSecond : ∀ x, |w'' x| ≤ W₂) :
    let q := fun x => w x*(h x)^2
    let q' := fun x => w' x*(h x)^2+2*w x*h x*h' x
    let q'' := fun x => w'' x*(h x)^2+4*w' x*h x*h' x+2*w x*(h' x)^2+2*w x*h x*h'' x
    (∀ x, HasDerivAt q (q' x) x) ∧ (∀ x, HasDerivAt q' (q'' x) x) ∧
      (∀ x, q x ∈ Icc (wmin*hmin^2) (wmax*H^2)) ∧
      (∀ x, |q' x| ≤ W₁*H^2+2*wmax*H*H₁) ∧
      ∀ x, |q'' x| ≤ W₂*H^2+4*W₁*H*H₁+2*wmax*H₁^2+2*wmax*H*H₂ := by
  intro q q' q''
  have hH : 0 ≤ H := hh.le.trans ((hRange 0).1.trans (hRange 0).2)
  have hwMax : 0 ≤ wmax := hw.le.trans ((hwRange 0).1.trans (hwRange 0).2)
  have hH₁ : 0 ≤ H₁ := (abs_nonneg _).trans (hFirst 0)
  have hH₂ : 0 ≤ H₂ := (abs_nonneg _).trans (hSecond 0)
  have hW₁ : 0 ≤ W₁ := (abs_nonneg _).trans (hwFirst 0)
  have hW₂ : 0 ≤ W₂ := (abs_nonneg _).trans (hwSecond 0)
  have hLow (x : ℝ) : 0 ≤ h x := hh.le.trans (hRange x).1
  have hwLow (x : ℝ) : 0 ≤ w x := hw.le.trans (hwRange x).1
  have hPow (x : ℝ) : (h x)^2 ≤ H^2 := pow_le_pow_left₀ (hLow x) (hRange x).2 2
  have hPow' (x : ℝ) : (h' x)^2 ≤ H₁^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hFirst x) 2
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x
    convert (hwD x).mul ((hD x).pow 2) using 1
    simp only [q',Pi.pow_apply]
    ring
  · intro x
    have hLeft := (hwD' x).mul ((hD x).pow 2)
    have hRight := (((hwD x).const_mul 2).mul (hD x)).mul (hD' x)
    have h := hLeft.add hRight
    convert h using 1
    simp only [q'',Pi.pow_apply,Pi.mul_apply]
    ring
  · intro x
    refine ⟨mul_le_mul (hwRange x).1 (pow_le_pow_left₀ hh.le (hRange x).1 2) (sq_nonneg _) (hwLow x),?_⟩
    exact mul_le_mul (hwRange x).2 (hPow x) (sq_nonneg _) hwMax
  · intro x
    simp only [q']
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (h x)),abs_of_nonneg (hwLow x),
      abs_of_nonneg (hLow x),abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact add_le_add (mul_le_mul (hwFirst x) (hPow x) (sq_nonneg _) hW₁)
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hwRange x).2 (by norm_num))
        (hRange x).2 (hLow x) (by positivity)) (hFirst x) (abs_nonneg _) (by positivity))
  · intro x
    let A := w'' x*(h x)^2
    let B := 4*w' x*h x*h' x
    let C := 2*w x*(h' x)^2
    let D := 2*w x*h x*h'' x
    have hA : |A| ≤ W₂*H^2 := by
      rw [show A = _ from rfl,abs_mul,abs_of_nonneg (sq_nonneg (h x))]
      exact mul_le_mul (hwSecond x) (hPow x) (sq_nonneg _) hW₂
    have hB : |B| ≤ 4*W₁*H*H₁ := by
      dsimp only [B]
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)),abs_of_nonneg (hLow x)]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hwFirst x) (by norm_num))
        (hRange x).2 (hLow x) (by positivity)) (hFirst x) (abs_nonneg _) (by positivity)
    have hC : |C| ≤ 2*wmax*H₁^2 := by
      dsimp only [C]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hwLow x)) (sq_nonneg _))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hwRange x).2 (by norm_num))
        (hPow' x) (sq_nonneg _) (by positivity)
    have hD : |D| ≤ 2*wmax*H*H₂ := by
      dsimp only [D]
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
        abs_of_nonneg (hwLow x),abs_of_nonneg (hLow x)]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hwRange x).2 (by norm_num))
        (hRange x).2 (hLow x) (by positivity)) (hSecond x) (abs_nonneg _) (by positivity)
    change |A+B+C+D| ≤ _
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hA hB)) hC)) hD)

/-- The weighted realized-variance calibration uses the physical weight
`w` and the squared leverage profile `h²` in its occupation moment. -/
theorem exists_weightedRealizedVariance_calibration_localC11_for_logSpot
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
          (∀ t, (U g t)^2*varianceClockOccupation μ (fun ω => V ω t) (fun ω => X (U g) ω t) (fun x => w x*(h x)^2) = g t) ∧
          ∀ v, (∀ t, 0 < v t) →
            (∀ t, (v t)^2*varianceClockOccupation μ (fun ω => V ω t) (fun ω => X v ω t) (fun x => w x*(h x)^2) = g t) → v = U g) ∧
        (∀ g ∈ Metric.ball g₀ R, HasFDerivAt U (fderiv ℝ U g) g) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ Metric.closedBall g₀ (R/4), ∀ g' ∈ Metric.closedBall g₀ (R/4),
          ‖fderiv ℝ U g'-fderiv ℝ U g‖ ≤ C*‖g'-g‖ := by
  obtain ⟨hqD,hqD',hq,hqB,hqB'⟩ := varianceClock_weightedVarianceProfile_bounds
    hD hD' hwD hwD' hhmin hwmin hRange hwRange hFirst hSecond hwB hwB'
  exact exists_varianceClock_calibration_localC11_for_logSpot d hT μ ℱ W hW hWsq hW₂ hWc V hVm hVa hV₀
    hv₄ hm hMean hDV hV₂ hV₄ hFourth x₀ hx₀ hxBound hD hD' hD'' hp hSign
    (fun x => (hRange x).2) hFirst hL hL₂ hB (mul_pos hwmin (sq_pos_of_pos hhmin)) hq hqD hqD' hqB hqB' g₀ hg₀

end DufetelleMath.MathematicalFinance

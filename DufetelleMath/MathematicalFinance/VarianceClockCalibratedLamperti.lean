/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockPhysicalIto
import DufetelleMath.MathematicalFinance.VarianceClockLamperti
import DufetelleMath.MathematicalFinance.VarianceClockPhysicalCoupling
import DufetelleMath.MathematicalFinance.VarianceClockOccupation

/-! Calibration of a variance clock on a common autonomous factor. -/

open LSV MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The common autonomous factor and unit-clock driver generate an
adapted family of inverse Lamperti paths. The exact causal occupation
bound yields a unique continuous positive calibrated height for this
family. -/
theorem existsUnique_varianceClock_calibration_from_driver
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hWc : ∀ ω, Continuous (W · ω))
    (g : C(Icc (0 : ℝ) d.T, ℝ)) (V : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hVm : Measurable V) (hVa : StronglyAdapted ℱ (fun t ω => V ω t))
    (hV₀ : ∀ ω t, 0 ≤ V ω t) (hV : ∀ t, Integrable (fun ω => V ω t) μ)
    {gmin gmax mmin mmax wmin wmax v₂ Lw : ℝ}
    (hg₀ : 0 < gmin) (hm₀ : 0 < mmin) (hw₀ : 0 < wmin) (hLw : 0 ≤ Lw)
    (hg : ∀ t, g t ∈ Icc gmin gmax)
    (hMean : ∀ t, (∫ ω, V ω t ∂μ) ∈ Icc mmin mmax)
    (hV₂ : ∀ t, MemLp (fun ω => V ω t) 2 μ ∧ Real.sqrt (∫ ω, (V ω t)^2 ∂μ) ≤ v₂)
    (hDV : ∀ t, Tendsto (fun s => ∫ ω, |V ω s-V ω t| ∂μ) (𝓝 t) (𝓝 0))
    (z₀ : Ω → ℝ) (hz₀ : StronglyMeasurable[ℱ ⟨0,le_rfl,hT.le⟩] z₀)
    {a a' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z)
    (hCa' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hBound : ∀ x, |a x| ≤ B)
    (G : C(ℝ,ℝ)) {hPlus : ℝ} (hh : 0 ≤ hPlus)
    (hG : ∀ x y, |G x-G y| ≤ hPlus*|x-y|)
    (w : ℝ → ℝ) (hw : Continuous w) (hWgt : ∀ z, w z ∈ Icc wmin wmax)
    (hWLip : ∀ x y, |w x-w y| ≤ Lw*|x-y|) :
    let P := C(Icc (0 : ℝ) d.T, ℝ)
    let ℱc := relativeCompletedFiltration μ ℱ
    ∃ J Z : P → Ω → P,
      (∀ u, Measurable (J u) ∧ Martingale (fun t ω => J u ω t) ℱc μ ∧
        d.IsFiniteEnergyItoIntegral hT.le μ ℱc W
          (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t))) (fun t ω => J u ω t) ∧
        Measurable (Z u) ∧ StronglyAdapted ℱc (fun t ω => Z u ω t) ∧
        ∀ ω t, Z u ω t = z₀ ω+J u ω t-∫ s in (0 : ℝ)..(t : ℝ),
          (u (scalarTimeClamp d.T hT.le s))^2 * V ω (scalarTimeClamp d.T hT.le s) *
            a (Z u ω (scalarTimeClamp d.T hT.le s))) ∧
      ∃! u : P, (∀ t, 0 < u t) ∧
        ∀ t, (u t)^2 * varianceClockOccupation μ (fun ω => V ω t) (fun ω => G (Z u ω t)) w = g t := by
  classical
  intro P ℱc
  have hChoose (u : P) := exists_varianceClock_transformed_spot d hT μ ℱ W hW hWsq hW₂ hWc
    u V hVm hVa hV₀ hV (fun t => (hMean t).2) z₀ hz₀ hDa hCa' hSign hL hB hLip hBound
  choose J Z hJm hJM hJI hZm hZa hEq using hChoose
  refine ⟨J,Z,fun u => ⟨hJm u,hJM u,hJI u,hZm u,hZa u,hEq u⟩,?_⟩
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let upper := Real.sqrt (gmax/(wmin*mmin))
  let K := 2*hPlus*(2*Real.sqrt mmax+2*upper*B*v₂*Real.sqrt d.T)
  have hm : 0 ≤ mmax := hm₀.le.trans ((hMean t₀).1.trans (hMean t₀).2)
  have hv : 0 ≤ v₂ := (Real.sqrt_nonneg _).trans (hV₂ t₀).2
  have hU : 0 ≤ upper := Real.sqrt_nonneg _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let X := fun (u : P) (t : Icc (0 : ℝ) d.T) ω => G (Z u ω t)
  have hX (u : P) (t : Icc (0 : ℝ) d.T) : Measurable (X u t) :=
    G.continuous.measurable.comp ((ContinuousMap.measurable_eval t).comp (hZm u))
  have hXC (u : P) (ω : Ω) : Continuous (fun t => X u t ω) :=
    G.continuous.comp (Z u ω).continuous
  refine existsUnique_varianceClock_calibration_of_coupling hT.le g (fun t ω => V ω t)
    X w hg₀ hm₀ hw₀ hLw hK hg hV (fun t => ae_of_all _ (fun ω => hV₀ ω t)) hMean hV₂ hDV
    (fun u t => (hX u t).aemeasurable) (fun u => ae_of_all _ (hXC u)) hw hWgt hWLip ?_
  intro u v hur hvr t
  have hRange (s : Icc (0 : ℝ) d.T) : 0 ≤ u s ∧ u s ≤ upper ∧ 0 ≤ v s ∧ v s ≤ upper :=
    ⟨(Real.sqrt_nonneg _).trans (hur s).1,(hur s).2,(Real.sqrt_nonneg _).trans (hvr s).1,(hvr s).2⟩
  have hVa' : StronglyAdapted ℱc (fun t ω => V ω t) :=
    fun t => (hVa t).mono (le_relativeCompletedFiltration μ ℱ t)
  have hVi (s : Icc (0 : ℝ) d.T) : Integrable (fun ω => (V ω s)^2) μ :=
    (memLp_two_iff_integrable_sq (hV s).aestronglyMeasurable).mp (hV₂ s).1
  have hBudget (s : Icc (0 : ℝ) d.T) : (∫ ω, (V ω s)^2 ∂μ) ≤ v₂^2 := by
    rw [← Real.sq_sqrt (integral_nonneg (fun ω => sq_nonneg (V ω s)))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hV₂ s).2 _
  obtain ⟨hD,hBD⟩ := varianceClock_transformed_coupling_L2 hT μ ℱc W
    (martingale_relativeCompleted μ ℱ W hW) (martingale_relativeCompleted μ ℱ _ hWsq) hW₂
    u v V hVa' hV₀ hV hm hv (fun s => (hMean s).2) hVi hBudget
    (J u) (J v) (Z u) (Z v) (hJm u) (hJm v) (hZm u) (hZm v) (hJM u) (hJM v)
    (hJI u) (hJI v) hDa hCa' hSign G hh hU hB hG hRange hBound z₀ (hEq u) (hEq v) t
  let f := fun ω => X u t ω-X v t ω
  let D := fun ω => ‖scalarStoppedPath t (G.comp (Z u ω)-G.comp (Z v ω))‖
  have hFm : AEStronglyMeasurable f μ := ((hX u t).sub (hX v t)).aestronglyMeasurable
  have hPoint (ω : Ω) : ‖f ω‖ ≤ D ω := by
    have h := (scalarStoppedPath t (G.comp (Z u ω)-G.comp (Z v ω))).norm_coe_le_norm t
    simpa only [f,X,D,scalarStoppedPath_apply,min_self,ContinuousMap.sub_apply,
      ContinuousMap.comp_apply] using h
  refine ⟨hD.mono' hFm (ae_of_all _ hPoint),?_⟩
  have hNorm : lpNorm f 2 μ = Real.sqrt (∫ ω, (f ω)^2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hFm]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [← one_div, Real.sqrt_eq_rpow]
  change Real.sqrt (∫ ω, (f ω)^2 ∂μ) ≤ _
  rw [← hNorm]
  change lpNorm f 2 μ ≤ K*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),
    (u (scalarTimeClamp d.T hT.le s)-v (scalarTimeClamp d.T hT.le s))^2)
  refine (lpNorm_mono_real hD hPoint).trans (hBD.trans ?_)
  dsimp only [K]
  gcongr
  exact t.2.2

/-- The bounded positive spatial profile in Theorem 50.1 supplies the
inverse coordinate and dissipative drift of the common-driver
calibration. The resulting height calibrates the inverse images
of the actual transformed Itô paths. -/
theorem existsUnique_varianceClock_calibration_of_profile
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hWc : ∀ ω, Continuous (W · ω))
    (g : C(Icc (0 : ℝ) d.T, ℝ)) (V : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hVm : Measurable V) (hVa : StronglyAdapted ℱ (fun t ω => V ω t))
    (hV₀ : ∀ ω t, 0 ≤ V ω t) (hV : ∀ t, Integrable (fun ω => V ω t) μ)
    {gmin gmax mmin mmax wmin wmax v₂ Lw : ℝ}
    (hg₀ : 0 < gmin) (hm₀ : 0 < mmin) (hw₀ : 0 < wmin) (hLw : 0 ≤ Lw)
    (hg : ∀ t, g t ∈ Icc gmin gmax)
    (hMean : ∀ t, (∫ ω, V ω t ∂μ) ∈ Icc mmin mmax)
    (hV₂ : ∀ t, MemLp (fun ω => V ω t) 2 μ ∧ Real.sqrt (∫ ω, (V ω t)^2 ∂μ) ≤ v₂)
    (hDV : ∀ t, Tendsto (fun s => ∫ ω, |V ω s-V ω t| ∂μ) (𝓝 t) (𝓝 0))
    (x₀ : Ω → ℝ) (hx₀ : StronglyMeasurable[ℱ ⟨0,le_rfl,hT.le⟩] x₀)
    {h h' h'' : ℝ → ℝ} (hD : ∀ x, HasDerivAt h (h' x) x)
    (hD' : ∀ x, HasDerivAt h' (h'' x) x) (hC'' : Continuous h'') (hp : ∀ x, 0 < h x)
    (hSign : ∀ x, 0 ≤ h' x+h'' x) {upper L B : ℝ} (hUpper : ∀ x, h x ≤ upper)
    (hL : ∀ x, |h' x+h'' x| ≤ L) (hB : ∀ x, |h x+h' x| ≤ B)
    (w : ℝ → ℝ) (hw : Continuous w) (hWgt : ∀ z, w z ∈ Icc wmin wmax)
    (hWLip : ∀ x y, |w x-w y| ≤ Lw*|x-y|) :
    let P := C(Icc (0 : ℝ) d.T, ℝ)
    let ℱc := relativeCompletedFiltration μ ℱ
    ∃ (F : ℝ ≃o ℝ) (J Z : P → Ω → P),
      (F : ℝ → ℝ) = lampertiWindowCoordinate (fun z => (h z)^2-1) ∧
      (∀ u, Measurable (J u) ∧ Martingale (fun t ω => J u ω t) ℱc μ ∧
        d.IsFiniteEnergyItoIntegral hT.le μ ℱc W
          (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t))) (fun t ω => J u ω t) ∧
        Measurable (Z u) ∧ StronglyAdapted ℱc (fun t ω => Z u ω t) ∧
        ∀ ω t, Z u ω t = F (x₀ ω)+J u ω t-∫ s in (0 : ℝ)..(t : ℝ),
          let r := scalarTimeClamp d.T hT.le s
          let x := F.symm (Z u ω r)
          (u r)^2*V ω r*((h x+h' x)/2)) ∧
      ∃! u : P, (∀ t, 0 < u t) ∧
        ∀ t, (u t)^2 * varianceClockOccupation μ (fun ω => V ω t)
          (fun ω => F.symm (Z u ω t)) w = g t := by
  intro P ℱc
  have hc : Continuous h := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  obtain ⟨F,hF,hLip⟩ := exists_varianceClockLamperti_orderIso hc hp hUpper
  obtain ⟨hDa,hCa',hSign',hLipa,hBound⟩ :=
    varianceClockLamperti_drift_profile hD hD' hC'' hp F hF hSign hUpper hL hB
  have hU : 0 ≤ upper := (hp 0).le.trans (hUpper 0)
  have hL₀ : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let G : C(ℝ,ℝ) := ⟨F.symm,F.symm.continuous⟩
  have hz₀ := F.continuous.comp_stronglyMeasurable hx₀
  obtain ⟨J,Z,hZ,hCal⟩ := existsUnique_varianceClock_calibration_from_driver
    d hT μ ℱ W hW hWsq hW₂ hWc g V hVm hVa hV₀ hV hg₀ hm₀ hw₀ hLw hg hMean hV₂ hDV
    (fun ω => F (x₀ ω)) hz₀ hDa hCa' hSign' (by positivity) (by positivity) hLipa hBound
    G hU hLip w hw hWgt hWLip
  exact ⟨F,J,Z,hF,hZ,hCal⟩

/-- The common-driver calibration gives a physical log-spot family,
with a genuine Itô certificate at each height and a unique positive
continuous height matching the target occupied variance. -/
theorem existsUnique_varianceClock_calibration_for_logSpot
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hWc : ∀ ω, Continuous (W · ω))
    (g : C(Icc (0 : ℝ) d.T, ℝ)) (V : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hVm : Measurable V) (hVa : StronglyAdapted ℱ (fun t ω => V ω t))
    (hV₀ : ∀ ω t, 0 ≤ V ω t) (hV : ∀ t, Integrable (fun ω => V ω t) μ)
    {gmin gmax mmin mmax wmin wmax v₂ Lw : ℝ}
    (hg₀ : 0 < gmin) (hm₀ : 0 < mmin) (hw₀ : 0 < wmin) (hLw : 0 ≤ Lw)
    (hg : ∀ t, g t ∈ Icc gmin gmax)
    (hMean : ∀ t, (∫ ω, V ω t ∂μ) ∈ Icc mmin mmax)
    (hV₂ : ∀ t, MemLp (fun ω => V ω t) 2 μ ∧ Real.sqrt (∫ ω, (V ω t)^2 ∂μ) ≤ v₂)
    (hDV : ∀ t, Tendsto (fun s => ∫ ω, |V ω s-V ω t| ∂μ) (𝓝 t) (𝓝 0))
    (x₀ : Ω → ℝ) (hx₀ : StronglyMeasurable[ℱ ⟨0,le_rfl,hT.le⟩] x₀)
    {R₀ : ℝ} (hxBound : ∀ᵐ ω ∂μ, |x₀ ω| ≤ R₀)
    {h h' h'' : ℝ → ℝ} (hD : ∀ x, HasDerivAt h (h' x) x)
    (hD' : ∀ x, HasDerivAt h' (h'' x) x) (hC'' : Continuous h'') (hp : ∀ x, 0 < h x)
    (hSign : ∀ x, 0 ≤ h' x+h'' x) {upper L B : ℝ} (hUpper : ∀ x, h x ≤ upper)
    (hL : ∀ x, |h' x+h'' x| ≤ L) (hB : ∀ x, |h x+h' x| ≤ B)
    (w : ℝ → ℝ) (hw : Continuous w) (hWgt : ∀ z, w z ∈ Icc wmin wmax)
    (hWLip : ∀ x y, |w x-w y| ≤ Lw*|x-y|) :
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
      ∃! u : P, (∀ t, 0 < u t) ∧
        ∀ t, (u t)^2 * varianceClockOccupation μ (fun ω => V ω t) (fun ω => X u ω t) w = g t := by
  classical
  intro P ℱc
  obtain ⟨F,J,Z,hF,hZ,hCal⟩ := existsUnique_varianceClock_calibration_of_profile
    d hT μ ℱ W hW hWsq hW₂ hWc g V hVm hVa hV₀ hV hg₀ hm₀ hw₀ hLw hg hMean hV₂ hDV
    x₀ hx₀ hD hD' hC'' hp hSign hUpper hL hB w hw hWgt hWLip
  let G : C(ℝ,ℝ) := ⟨F.symm,F.symm.continuous⟩
  let X := fun (u : P) ω => G.comp (Z u ω)
  obtain ⟨R,hR⟩ := (isCompact_Icc.image F.continuous : IsCompact (F '' Icc (-R₀) R₀)).isBounded.exists_norm_le
  have hF₀ : ∀ᵐ ω ∂μ, |F (x₀ ω)| ≤ R :=
    hxBound.mono (fun ω h => by simpa only [Real.norm_eq_abs] using hR _ ⟨x₀ ω,abs_le.mp h,rfl⟩)
  have hVa' : StronglyAdapted ℱc (fun t ω => V ω t) :=
    fun t => (hVa t).mono (le_relativeCompletedFiltration μ ℱ t)
  have ha (x : ℝ) : |(h x+h' x)/2| ≤ B/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hB x) (by norm_num)
  have hN (u : P) := varianceClock_inverse_solves_logSpot d hT μ ℱc
    (relativeCompletedFiltration_idempotent μ ℱ) W (martingale_relativeCompleted μ ℱ W hW)
    (martingale_relativeCompleted μ ℱ _ hWsq) hW₂ hWc u V (Z u) (J u) hVa' (hZ u).2.2.2.2.1
    hV₀ (hZ u).2.1 (hZ u).2.2.1 hD hD' hC'' hp hUpper ha F hF x₀ hF₀
    (ae_of_all _ (hZ u).2.2.2.2.2)
  choose N hNm hNM hNI hEq using hN
  refine ⟨X,N,fun u => ⟨?_,?_,hNm u,hNM u,hNI u,hEq u⟩,hCal⟩
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact G.continuous.measurable.comp ((ContinuousMap.measurable_eval t).comp (hZ u).2.2.2.1)
  · exact fun t => G.continuous.comp_stronglyMeasurable ((hZ u).2.2.2.2.1 t)

end DufetelleMath.MathematicalFinance

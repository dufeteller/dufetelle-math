/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LampertiIntegralFlow
import Foundations.Probability.DoobL2Continuous
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod

/-! Causal stability of the Lamperti variance-clock forcing. -/

open MeasureTheory Set ProbabilityTheory Filter
open scoped Interval ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem continuous_memLp_two_restrict_Ioc {f : ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp f 2 (volume.restrict (Ioc 0 t)) := by
  let μ := volume.restrict (Ioc 0 t)
  have : IsFiniteMeasure μ := by
    constructor
    simp [μ, Real.volume_Ioc]
  obtain ⟨x, _, hMax⟩ := (isCompact_Icc : IsCompact (Icc 0 t)).exists_isMaxOn
    ⟨0, le_rfl, ht⟩ hf.norm.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable ‖f x‖
  exact (ae_restrict_iff' measurableSet_Ioc).mpr
    (ae_of_all _ (fun r hr => hMax ⟨hr.1.le, hr.2⟩))

/-- Calendar Cauchy--Schwarz on the prefix of two continuous paths. -/
theorem integral_clock_mul_abs_le {f V : ℝ → ℝ} (hf : Continuous f) (hV : Continuous V)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, |f s| * |V s|) ≤
      Real.sqrt (∫ s in (0 : ℝ)..t, (f s)^2) *
        Real.sqrt (∫ s in (0 : ℝ)..t, (V s)^2) := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume.restrict (Ioc 0 t)) Real.HolderConjugate.two_two
    (ae_of_all _ (fun s => abs_nonneg (f s))) (ae_of_all _ (fun s => abs_nonneg (V s)))
    (by simpa using continuous_memLp_two_restrict_Ioc hf.abs ht)
    (by simpa using continuous_memLp_two_restrict_Ioc hV.abs ht)
  simpa only [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using h

/-- The occupation drift part of the difference input in (50.1)
has the coefficient `2 * upper * bound` before Hölder in probability. -/
theorem abs_varianceClock_driftInput_le {u v V a Z : ℝ → ℝ} {upper bound t : ℝ}
    (ht : 0 ≤ t) (hu : Continuous u) (hv : Continuous v)
    (hV : Continuous V) (ha : Continuous a) (hZ : Continuous Z)
    (hRange : ∀ s ∈ Icc 0 t, 0 ≤ u s ∧ u s ≤ upper ∧ 0 ≤ v s ∧ v s ≤ upper)
    (haBound : ∀ z, |a z| ≤ bound) :
    |∫ s in (0 : ℝ)..t, ((u s)^2-(v s)^2)*V s*a (Z s)| ≤
      2*upper*bound*Real.sqrt (∫ s in (0 : ℝ)..t, (u s-v s)^2) *
        Real.sqrt (∫ s in (0 : ℝ)..t, (V s)^2) := by
  have hU₀ : 0 ≤ upper := (hRange 0 ⟨le_rfl,ht⟩).1.trans (hRange 0 ⟨le_rfl,ht⟩).2.1
  have hA₀ : 0 ≤ bound := (abs_nonneg (a 0)).trans (haBound 0)
  let D := fun s => ((u s)^2-(v s)^2)*V s*a (Z s)
  let E := fun s => |u s-v s| * |V s|
  let C := 2*upper*bound
  have hC : 0 ≤ C := by positivity
  have hD : Continuous D := ((((hu.pow 2).sub (hv.pow 2)).mul hV).mul (ha.comp hZ))
  have hE : Continuous E := (hu.sub hv).abs.mul hV.abs
  have hAB (s : ℝ) (hs : s ∈ Icc 0 t) : |D s| ≤ C * E s := by
    obtain ⟨hu₀,hu₁,hv₀,hv₁⟩ := hRange s hs
    have hSum : |u s+v s| ≤ 2*upper := by
      rw [abs_of_nonneg (add_nonneg hu₀ hv₀)]
      linarith only [hu₁,hv₁]
    dsimp only [D,E,C]
    rw [show (u s)^2-(v s)^2 = (u s+v s)*(u s-v s) by ring,abs_mul,abs_mul,abs_mul]
    calc
      _ = (|u s+v s| * |a (Z s)|) * (|u s-v s| * |V s|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hSum (haBound (Z s)) (abs_nonneg _) (by positivity)) (by positivity)
  calc
    _ ≤ ∫ s in (0 : ℝ)..t, |D s| := intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ s in (0 : ℝ)..t, C*E s := intervalIntegral.integral_mono_on ht
      (hD.abs.intervalIntegrable _ _) ((continuous_const.mul hE).intervalIntegrable _ _) hAB
    _ = C*(∫ s in (0 : ℝ)..t, E s) := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      change C*(∫ s in (0 : ℝ)..t, E s) ≤ C*
        Real.sqrt (∫ s in (0 : ℝ)..t, (u s-v s)^2)*Real.sqrt (∫ s in (0 : ℝ)..t, (V s)^2)
      rw [mul_assoc C]
      exact mul_le_mul_of_nonneg_left (integral_clock_mul_abs_le (hu.sub hv) hV ht) hC

/-- Deterministic causal estimate for two Lamperti equations from
(50.1), before bounding the martingale supremum and the integrated
factor square in probability. -/
theorem abs_varianceClock_coupling_le_on {u v V a a' X Z J₁ J₂ : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hV : Continuous V)
    (hDa : ∀ z, HasDerivAt a (a' z) z) (hCa' : Continuous a')
    (hX : Continuous X) (hZ : Continuous Z) (hJ₁ : Continuous J₁) (hJ₂ : Continuous J₂)
    (hNonneg : ∀ z, 0 ≤ a' z) (hV₀ : ∀ s, 0 ≤ V s)
    {t upper bound B : ℝ} (ht : 0 ≤ t)
    (hEq₁ : ∀ s ∈ Icc 0 t, X s = J₁ s-(∫ r in (0 : ℝ)..s, ((u r)^2*V r)*a (X r)))
    (hEq₂ : ∀ s ∈ Icc 0 t, Z s = J₂ s-(∫ r in (0 : ℝ)..s, ((v r)^2*V r)*a (Z r)))
    (hRange : ∀ s ∈ Icc 0 t, 0 ≤ u s ∧ u s ≤ upper ∧ 0 ≤ v s ∧ v s ≤ upper)
    (hBound : ∀ z, |a z| ≤ bound) (hInput : ∀ s ∈ Icc 0 t, |J₁ s-J₂ s| ≤ B) :
    ∀ time ∈ Icc 0 t, |X time-Z time| ≤ 2*(B + 2*upper*bound*
      Real.sqrt (∫ r in (0 : ℝ)..t, (u r-v r)^2) *
      Real.sqrt (∫ r in (0 : ℝ)..t, (V r)^2)) := by
  intro time htime
  have hCa : Continuous a := continuous_iff_continuousAt.mpr (fun z => (hDa z).continuousAt)
  have hU₀ : 0 ≤ upper := (hRange 0 ⟨le_rfl,ht⟩).1.trans (hRange 0 ⟨le_rfl,ht⟩).2.1
  have hA₀ : 0 ≤ bound := (abs_nonneg (a 0)).trans (hBound 0)
  apply abs_sub_lampertiPaths_le_on hDa hCa' hX hZ
    ((hu.pow 2).mul hV) ((hv.pow 2).mul hV) hJ₁ hJ₂ hNonneg
    (fun r => mul_nonneg (sq_nonneg _) (hV₀ r)) htime.1
    (fun s hs => hEq₁ s ⟨hs.1,hs.2.trans htime.2⟩)
    (fun s hs => hEq₂ s ⟨hs.1,hs.2.trans htime.2⟩)
  intro s hsLocal
  have hs : s ∈ Icc (0 : ℝ) t := ⟨hsLocal.1, hsLocal.2.trans htime.2⟩
  have hRangeₛ (r : ℝ) (hr : r ∈ Icc 0 s) := hRange r ⟨hr.1, hr.2.trans hs.2⟩
  have hDrift := abs_varianceClock_driftInput_le hs.1 hu hv hV hCa hZ hRangeₛ hBound
  have hEqual : (∫ r in (0 : ℝ)..s, ((u r)^2*V r - (v r)^2*V r)*a (Z r)) =
      ∫ r in (0 : ℝ)..s, ((u r)^2-(v r)^2)*V r*a (Z r) :=
    intervalIntegral.integral_congr (fun r _ => by ring)
  have hNS : ∀ {f : ℝ → ℝ}, Continuous f → (∫ r in (0 : ℝ)..s, (f r)^2) ≤
      ∫ r in (0 : ℝ)..t, (f r)^2 := by
    intro f hf
    have hC := hf.pow 2
    have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hC.intervalIntegrable 0 s) (hC.intervalIntegrable s t)
    have hPos := intervalIntegral.integral_nonneg_of_forall (μ := volume) hs.2 (fun r => sq_nonneg (f r))
    simp only [Pi.pow_apply] at hAdd
    linarith only [hAdd,hPos]
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [hEqual]
  calc
    _ ≤ |J₁ s-J₂ s|+|∫ r in (0 : ℝ)..s, ((u r)^2-(v r)^2)*V r*a (Z r)| := by
      rw [sub_eq_add_neg,← abs_neg (∫ r in (0 : ℝ)..s, ((u r)^2-(v r)^2)*V r*a (Z r))]
      exact abs_add_le _ _
    _ ≤ B + 2*upper*bound*Real.sqrt (∫ r in (0 : ℝ)..s, (u r-v r)^2) *
        Real.sqrt (∫ r in (0 : ℝ)..s, (V r)^2) := add_le_add (hInput s hs) hDrift
    _ ≤ _ := by
      gcongr
      · exact hNS (hu.sub hv)
      · exact hNS hV

theorem abs_varianceClock_coupling_le {u v V a a' X Z J₁ J₂ : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hV : Continuous V)
    (hDa : ∀ z, HasDerivAt a (a' z) z) (hCa' : Continuous a')
    (hX : Continuous X) (hZ : Continuous Z) (hJ₁ : Continuous J₁) (hJ₂ : Continuous J₂)
    (hNonneg : ∀ z, 0 ≤ a' z) (hV₀ : ∀ s, 0 ≤ V s)
    (hEq₁ : ∀ s ≥ 0, X s = J₁ s-(∫ r in (0 : ℝ)..s, ((u r)^2*V r)*a (X r)))
    (hEq₂ : ∀ s ≥ 0, Z s = J₂ s-(∫ r in (0 : ℝ)..s, ((v r)^2*V r)*a (Z r)))
    {t upper bound B : ℝ} (ht : 0 ≤ t)
    (hRange : ∀ s ∈ Icc 0 t, 0 ≤ u s ∧ u s ≤ upper ∧ 0 ≤ v s ∧ v s ≤ upper)
    (hBound : ∀ z, |a z| ≤ bound) (hInput : ∀ s ∈ Icc 0 t, |J₁ s-J₂ s| ≤ B) :
    ∀ time ∈ Icc 0 t, |X time-Z time| ≤ 2*(B + 2*upper*bound*
      Real.sqrt (∫ r in (0 : ℝ)..t, (u r-v r)^2) *
      Real.sqrt (∫ r in (0 : ℝ)..t, (V r)^2)) :=
  abs_varianceClock_coupling_le_on hu hv hV hDa hCa' hX hZ hJ₁ hJ₂ hNonneg hV₀ ht
    (fun s hs => hEq₁ s hs.1) (fun s hs => hEq₂ s hs.1) hRange hBound hInput

private theorem lpNorm_two_eq_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (h : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = Real.sqrt (∫ ω, (f ω)^2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) h]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← one_div, Real.sqrt_eq_rpow]

/-- The continuous martingale maximal inequality supplies the
factor two in the square-root energy bound for the noise. -/
theorem varianceClock_noise_maximal_L2 {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    [MeasurableSpace C(ι,ℝ)] [BorelSpace C(ι,ℝ)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (N : Ω → C(ι,ℝ)) (hN : Measurable N)
    (hM : Martingale (fun t ω => N ω t) ℱ μ)
    (last : ι) (hLast : ∀ t, t ≤ last) (hTerminal : MemLp (fun ω => N ω last) 2 μ)
    (grid : ℕ → ℕ → ι) (size : ℕ → ℕ) (hGrid : ∀ n, Monotone (grid n))
    (hEnd : ∀ n, grid n (size n) = last)
    (hApprox : ∀ t, ∃ k : ℕ → ℕ, (∀ n, k n ≤ size n) ∧
      Tendsto (fun n => grid n (k n)) atTop (𝓝 t))
    {C : ℝ} (hEnergy : (∫ ω, (N ω last)^2 ∂μ) ≤ C) :
    MemLp (fun ω => ‖N ω‖) 2 μ ∧ lpNorm (fun ω => ‖N ω‖) 2 μ ≤ 2 * Real.sqrt C := by
  obtain ⟨hSq, hBound⟩ := LSV.continuous_martingale_square_maximal_of_terminal_memLp
    μ ℱ N hN hM last hLast hTerminal grid size hGrid hEnd hApprox
  have hMeas := hN.norm.aestronglyMeasurable (μ := μ)
  refine ⟨?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq hMeas).mpr hSq
  · rw [lpNorm_two_eq_sqrt_integral_sq hMeas]
    calc
      _ ≤ Real.sqrt (4 * C) :=
        Real.sqrt_le_sqrt (hBound.trans (mul_le_mul_of_nonneg_left hEnergy (by norm_num)))
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]

/-- Fubini transfers a uniform quadratic moment of the factor to the
square root of its integrated squared path, with the factor `sqrt t`. -/
theorem varianceClock_factor_occupation_L2 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {V : ℝ → Ω → ℝ} {t v₂ : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v₂)
    (hi : Integrable (fun p : ℝ × Ω => (V p.1 p.2)^2)
      ((volume.restrict (Ioc 0 t)).prod μ))
    (hBudget : ∀ s ∈ Ioc 0 t, (∫ ω, (V s ω)^2 ∂μ) ≤ v₂^2) :
    let Q := fun ω => Real.sqrt (∫ s in (0 : ℝ)..t, (V s ω)^2)
    MemLp Q 2 μ ∧ lpNorm Q 2 μ ≤ Real.sqrt t*v₂ := by
  intro Q
  let ν := volume.restrict (Ioc 0 t)
  let P := fun ω => ∫ s, (V s ω)^2 ∂ν
  have hP : Integrable P μ := hi.integral_prod_right
  have hP₀ (ω : Ω) : 0 ≤ P ω := integral_nonneg (fun s => sq_nonneg (V s ω))
  have hQS (ω : Ω) : Q ω = Real.sqrt (P ω) := by
    simp only [Q, P, ν, intervalIntegral.integral_of_le ht]
  have hQ₂ : (fun ω => (Q ω)^2) = P := funext (fun ω => by rw [hQS, Real.sq_sqrt (hP₀ ω)])
  have hMeas : AEStronglyMeasurable Q μ := by
    rw [show Q = _ from funext hQS]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hP.aestronglyMeasurable
  have hI : (∫ ω, P ω ∂μ) ≤ t*v₂^2 := by
    have hSwap : (∫ ω, P ω ∂μ) = ∫ s, (∫ ω, (V s ω)^2 ∂μ) ∂ν :=
      (integral_prod_symm (fun p : ℝ × Ω => (V p.1 p.2)^2) hi).symm.trans (integral_prod _ hi)
    rw [hSwap]
    have hCompare : ∀ᵐ s ∂ν, (∫ ω, (V s ω)^2 ∂μ) ≤ v₂^2 :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hBudget)
    calc
      _ ≤ ∫ _ : ℝ, v₂^2 ∂ν := integral_mono_ae hi.integral_prod_left (integrable_const _) hCompare
      _ = _ := by simp [ν, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal ht]
  refine ⟨(memLp_two_iff_integrable_sq hMeas).mpr (by rwa [hQ₂]), ?_⟩
  rw [lpNorm_two_eq_sqrt_integral_sq hMeas, hQ₂, ← Real.sqrt_sq hv, ← Real.sqrt_mul ht]
  exact Real.sqrt_le_sqrt hI

/-- Transfer an almost-sure dissipative comparison to an arbitrary
probability Lᵖ budget. The two inputs typically represent the noise
supremum and the integrated occupation of the factor. -/
theorem varianceClock_coupling_lp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {D N Q : Ω → ℝ} (hD : AEStronglyMeasurable D μ) (hN : MemLp N p μ) (hQ : MemLp Q p μ)
    {hPlus c Bn Bq : ℝ} (hh : 0 ≤ hPlus) (hc : 0 ≤ c)
    (hNoise : lpNorm N p μ ≤ Bn) (hFactor : lpNorm Q p μ ≤ Bq)
    (hPath : ∀ᵐ ω ∂μ, |D ω| ≤ 2*hPlus*(N ω+c*Q ω)) :
    MemLp D p μ ∧ lpNorm D p μ ≤ 2*hPlus*(Bn+c*Bq) := by
  let H : Ω → ℝ := (2*hPlus) • (N+c • Q)
  have hHQ := hQ.const_smul c
  have hH : MemLp H p μ := (hN.add hHQ).const_smul (2*hPlus)
  have hBound : ∀ᵐ ω ∂μ, ‖D ω‖ ≤ H ω := by
    simpa only [Real.norm_eq_abs, H, Pi.smul_apply, Pi.add_apply, smul_eq_mul] using hPath
  have hDL : lpNorm D p μ ≤ lpNorm H p μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact (ENNReal.toReal_le_toReal (hH.mono' hD hBound).eLpNorm_ne_top hH.eLpNorm_ne_top).mpr
      (eLpNorm_mono_ae_real hD hBound)
  refine ⟨hH.mono' hD hBound, hDL.trans ?_⟩
  have hScale (r : ℝ) (h : 0 ≤ r) (f : Ω → ℝ) :
      lpNorm (r • f) p μ = r * lpNorm f p μ := by
    simpa only [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg h] using
      (lpNorm_const_smul (p := p) r f μ)
  change lpNorm ((2*hPlus) • (N+c • Q)) p μ ≤ _
  rw [hScale _ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (lpNorm_add_le hN hp).trans
  rw [hScale _ hc]
  exact add_le_add hNoise (mul_le_mul_of_nonneg_left hFactor hc)

/-- Pass the deterministic coupling bound to L² using separate
budgets for the martingale supremum and the square-integrated factor.
The coefficient is the one in (50.1). -/
theorem varianceClock_coupling_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D N Q : Ω → ℝ} (hD : AEStronglyMeasurable D μ) (hN : MemLp N 2 μ) (hQ : MemLp Q 2 μ)
    {hPlus uPlus aBound mPlus v₂ T E : ℝ} (hh : 0 ≤ hPlus) (hu : 0 ≤ uPlus)
    (ha : 0 ≤ aBound) (hm : 0 ≤ mPlus)
    (hNoise : lpNorm N 2 μ ≤ 2*Real.sqrt (mPlus*E))
    (hFactor : lpNorm Q 2 μ ≤ Real.sqrt T*v₂)
    (hPath : ∀ᵐ ω ∂μ, |D ω| ≤ 2*hPlus*(N ω+2*uPlus*aBound*Real.sqrt E*Q ω)) :
    MemLp D 2 μ ∧ lpNorm D 2 μ ≤
      2*hPlus*(2*Real.sqrt mPlus+2*uPlus*aBound*v₂*Real.sqrt T)*Real.sqrt E := by
  let c := 2*uPlus*aBound*Real.sqrt E
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  obtain ⟨hInt,hBound⟩ := varianceClock_coupling_lp (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hD hN hQ hh hc hNoise hFactor hPath
  refine ⟨hInt,hBound.trans_eq ?_⟩
  rw [Real.sqrt_mul hm]
  dsimp only [c]
  ring

end DufetelleMath.MathematicalFinance

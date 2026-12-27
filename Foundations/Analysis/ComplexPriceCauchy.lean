/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Cauchy bounds for complex prices and their integrable superpositions. -/

open Asymptotics Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

set_option maxHeartbeats 1700000 in
/-- The exact Cauchy quadratic remainder on the concentric half-disc.
The bound depends only on the uniform terminal price bound on the
boundary of the complex parameter disc. -/
theorem norm_cauchy_linear_remainder_le_halfDisc
    (f : ℂ → ℂ) {r : ℝ≥0} (hr : 0 < r) {P : ℝ} (hP₀ : 0 ≤ P)
    (hf : DiffContOnCl ℂ f (ball 0 r))
    (hP : ∀ w ∈ sphere 0 r, ‖f w‖ ≤ P)
    {z : ℂ} (hz : ‖z‖ ≤ (r:ℝ)/2) :
    ‖f z-f 0-deriv f 0*z‖ ≤ 2*P*‖z‖^2/(r:ℝ)^2 := by
  have hr' : 0 < (r:ℝ) := hr
  let ρ := ‖z‖/(r:ℝ)
  have hρ₀ : 0 ≤ ρ := div_nonneg (norm_nonneg _) hr'.le
  have hρ₁ : ρ ≤ 1/2 :=
    (div_le_iff₀ hr').2 (by linarith only [hz])
  have hρ : ρ < 1 := hρ₁.trans_lt (by norm_num)
  have hIn : z ∈ eball (0:ℂ) (r:ℝ≥0∞) := by
    rw [mem_eball_zero_iff,enorm_lt_coe]
    exact hz.trans_lt (half_lt_self hr')
  obtain hSeries := hf.hasFPowerSeriesOnBall hr
  let term := fun n => cauchyPowerSeries f 0 r n (fun _ => z)
  have hTerm (n : ℕ) : term n = (iteratedDeriv n f 0)*z^n/(n.factorial:ℂ) := by
    have h := hSeries.factorial_smul z n
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin] at h
    rw [nsmul_eq_mul,smul_eq_mul] at h
    change (n.factorial:ℂ)*term n = z^n*iteratedDeriv n f 0 at h
    exact (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero n)).2 (by simpa [mul_comm] using h)
  have hSum : HasSum term (f z) := by
    simpa only [zero_add,term] using hSeries.hasSum hIn
  have hMajor (n : ℕ) : ‖term n‖ ≤ P*ρ^n := by
    have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr' hf hP
    have hFac : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [hTerm,norm_div,norm_mul,norm_pow,Complex.norm_natCast]
    calc
      _ ≤ (((n.factorial:ℝ)*P/(r:ℝ)^n)*‖z‖^n)/(n.factorial:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hFac.le
      _ = _ := by
        dsimp only [ρ]
        rw [div_pow]
        field_simp [hr'.ne',hFac.ne']
  have he : f z - f 0 - deriv f 0*z = ∑' n, term (n+2) := by
    have h := hSum.summable.sum_add_tsum_nat_add 2
    rw [hSum.tsum_eq,Finset.sum_range_succ,Finset.sum_range_one,hTerm 0,hTerm 1] at h
    simp only [iteratedDeriv_zero,iteratedDeriv_one,Nat.factorial_zero,Nat.factorial_one,
      Nat.cast_one,pow_zero,pow_one,mul_one,div_one] at h
    rw [← h]
    ring
  have hG : Summable (fun n => P*ρ^2*ρ^n) :=
    (summable_geometric_of_lt_one hρ₀ hρ).mul_left _
  have hBT (n : ℕ) : ‖term (n+2)‖ ≤ P*ρ^2*ρ^n := by
    simpa only [pow_add,mul_assoc,mul_left_comm,mul_comm] using hMajor (n+2)
  have hN : Summable (fun n => ‖term (n+2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hBT hG
  rw [he]
  calc
    _ ≤ ∑' n, ‖term (n+2)‖ := norm_tsum_le_tsum_norm hN
    _ ≤ ∑' n, P*ρ^2*ρ^n := hN.tsum_le_tsum hBT hG
    _ = P*ρ^2*(1-ρ)⁻¹ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one hρ₀ hρ]
    _ ≤ P*ρ^2*2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← one_div]
      exact (div_le_iff₀ (by linarith : 0 < 1-ρ)).2 (by linarith only [hρ₁])
    _ = _ := by dsimp only [ρ]; rw [div_pow]; ring

/-- The same Cauchy constant bounds increments in all directions of a
complex normed market space, using the Fréchet derivative at the centre. -/
theorem norm_frechet_cauchy_linear_remainder_le_halfBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (a : E) {r : ℝ≥0} (hr : 0 < r) {P : ℝ} (hP₀ : 0 ≤ P)
    (hf : DiffContOnCl ℂ f (ball a r)) (hP : ∀ w ∈ sphere a r, ‖f w‖ ≤ P)
    {h : E} (hh : ‖h‖ ≤ (r : ℝ)/2) :
    ‖f (a+h)-f a-fderiv ℂ f a h‖ ≤ 2*P*‖h‖^2/(r : ℝ)^2 := by
  by_cases h₀ : h = 0
  · simp [h₀]
  let z : ℂ := (‖h‖ : ℝ)
  let v := z⁻¹ • h
  let L : ℂ → E := fun t => a+t • v
  have hz : z ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h₀)
  have hzN : ‖z‖ = ‖h‖ := by simp [z]
  have hNv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖z‖⁻¹ * ‖h‖ by simp [v, norm_smul], hzN,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₀)]
  have hLdist (t : ℂ) : dist (L t) a = ‖t‖ := by
    rw [dist_eq_norm, show L t-a = t • v by simp [L], norm_smul, hNv, mul_one]
  have hL0 : L 0 = a := by simp [L]
  have hLv : z • v = h := by simp [v, smul_smul, hz]
  have hLz : L z = a+h := by rw [show L z = a+z • v from rfl, hLv]
  have hdL : ∀ t, HasDerivAt L v t := fun t => by
    simpa only [L, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add a
  have hcL : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hMap : MapsTo L (ball (0 : ℂ) r) (ball a r) :=
    fun t ht => by rwa [mem_ball,hLdist, ← dist_zero_right, ← mem_ball]
  have hMapCl : MapsTo L (closure (ball (0 : ℂ) r)) (closure (ball a r)) := by
    have hr' : (r : ℝ) ≠ 0 := (show 0 < (r : ℝ) from hr).ne'
    rw [closure_ball 0 hr', closure_ball a hr']
    intro t ht
    rwa [mem_closedBall,hLdist,← dist_zero_right,← mem_closedBall]
  have hg : DiffContOnCl ℂ (f ∘ L) (ball 0 r) :=
    ⟨hf.differentiableOn.comp (fun t _ => (hdL t).differentiableAt.differentiableWithinAt) hMap,
      hf.continuousOn.comp hcL.continuousOn hMapCl⟩
  have hD : deriv (f ∘ L) 0 = fderiv ℂ f a v := by
    have ha := hf.differentiableOn.differentiableAt (ball_mem_nhds a (show 0 < (r : ℝ) from hr))
    exact (ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hdL 0) hL0.symm).deriv
  have hLin : fderiv ℂ f a v * z = fderiv ℂ f a h := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, hLv]
  have hB := norm_cauchy_linear_remainder_le_halfDisc (f ∘ L) hr hP₀ hg
    (fun t ht => hP (L t) (by rwa [mem_sphere,hLdist,← dist_zero_right,← mem_sphere]))
    (hzN.trans_le hh)
  simpa only [Function.comp_apply,hLz,hL0,hD,hLin,hzN] using hB

set_option maxHeartbeats 1200000 in
/-- A common complex disc and an integrable boundary envelope allow
a superposition of prices to be differentiated at the centre, with
the integrated sharp geometric tail budget on the half-disc. -/
theorem integral_cauchy_linear_remainder_and_deriv
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℂ → ℂ)
    {r : ℝ≥0} (hr : 0 < r) (P : Ω → ℝ)
    (hP : Integrable P μ) (hP₀ : ∀ᵐ ω ∂μ, 0 ≤ P ω)
    (hf : ∀ᵐ ω ∂μ, DiffContOnCl ℂ (f ω) (ball 0 r) ∧
      ∀ z ∈ sphere 0 r, ‖f ω z‖ ≤ P ω)
    (hfI : ∀ z : ℂ, ‖z‖ ≤ (r:ℝ)/2 → Integrable (fun ω => f ω z) μ)
    (hdI : Integrable (fun ω => deriv (f ω) 0) μ) :
    let V := fun z => ∫ ω, f ω z ∂μ
    let D := ∫ ω, deriv (f ω) 0 ∂μ
    HasDerivAt V D 0 ∧
      ∀ z : ℂ, ‖z‖ ≤ (r:ℝ)/2 → ‖V z-V 0-D*z‖ ≤
        2*(∫ ω, P ω ∂μ)*‖z‖^2/(r:ℝ)^2 := by
  intro V D
  have hr' : 0 < (r:ℝ) := hr
  have hB (z : ℂ) (hz : ‖z‖ ≤ (r:ℝ)/2) :
      ‖V z-V 0-D*z‖ ≤ 2*(∫ ω, P ω ∂μ)*‖z‖^2/(r:ℝ)^2 := by
    have i0 := hfI 0 (by simp; positivity)
    have hD : Integrable (fun ω => deriv (f ω) 0 * z) μ := hdI.mul_const z
    have hV : V z - V 0 - D*z = ∫ ω, f ω z - f ω 0 - deriv (f ω) 0*z ∂μ := by
      dsimp only [V,D]
      have iSub : Integrable (fun ω => f ω z-f ω 0) μ := (hfI z hz).sub i0
      rw [← integral_mul_const,← integral_sub (hfI z hz) i0,← integral_sub iSub hD]
    let c := 2*‖z‖^2/(r:ℝ)^2
    have hc (ω : Ω) (hω₀ : 0 ≤ P ω)
        (hω : DiffContOnCl ℂ (f ω) (ball 0 r) ∧ ∀ w ∈ sphere 0 r, ‖f ω w‖ ≤ P ω) :
        ‖f ω z-f ω 0-deriv (f ω) 0*z‖ ≤ c*P ω := by
      refine (norm_cauchy_linear_remainder_le_halfDisc (f ω) hr hω₀ hω.1 hω.2 hz).trans_eq ?_
      dsimp only [c]
      ring
    rw [hV]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hI := (((hfI z hz).sub i0).sub hD).norm
    have hDom : ∀ᵐ ω ∂μ, ‖f ω z-f ω 0-deriv (f ω) 0*z‖ ≤ c*P ω := by
      filter_upwards [hP₀,hf] with ω hω₀ hω
      exact hc ω hω₀ hω
    refine (integral_mono_ae hI (hP.const_mul c) hDom).trans_eq ?_
    rw [integral_const_mul]
    dsimp only [c]
    ring
  refine ⟨?_,hB⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun z => V z - V 0 - z*D) =O[𝓝 (0:ℂ)] (fun z => z^2) := by
    refine IsBigO.of_bound (2*(∫ ω, P ω ∂μ)/(r:ℝ)^2) ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0 < (r:ℝ)/2 by positivity)] with z hz
    have hzlt : ‖z‖ < (r:ℝ)/2 := by simpa only [mem_ball,dist_zero_right] using hz
    have hz' : ‖z‖ ≤ (r:ℝ)/2 := hzlt.le
    have h := hB z hz'
    rw [norm_pow,mul_comm z D]
    exact h.trans_eq (by ring)
  simpa only [zero_add,smul_eq_mul] using hO.trans_isLittleO (isLittleO_pow_id (by norm_num))

set_option maxHeartbeats 1900000 in
/-- Measurable complex price sections with a common disc and an
integrable boundary envelope admit a power series after integration.
Its coefficients are the integrals of the individual Cauchy coefficients. -/
theorem hasFPowerSeriesOnBall_integral_of_cauchy_envelope
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℂ → ℂ)
    {r : ℝ≥0} (hr : 0 < r) (P : Ω → ℝ) (hP : Integrable P μ)
    (hf : ∀ᵐ ω ∂μ, DiffContOnCl ℂ (f ω) (ball 0 r) ∧
      ∀ z ∈ sphere 0 r, ‖f ω z‖ ≤ P ω)
    (hMeas : ∀ n : ℕ, AEStronglyMeasurable (fun ω => iteratedDeriv n (f ω) 0) μ) :
    let a := fun n => ∫ ω, iteratedDeriv n (f ω) 0/(n.factorial:ℂ) ∂μ
    HasFPowerSeriesOnBall (fun z => ∫ ω, f ω z ∂μ) (FormalMultilinearSeries.ofScalars ℂ a) 0 r := by
  intro a
  let A := fun n ω => iteratedDeriv n (f ω) 0/(n.factorial:ℂ)
  have hr' : 0 < (r:ℝ) := hr
  have hRP (n : ℕ) : 0 < (r:ℝ)^n := pow_pos hr' _
  have hDom (n : ℕ) : ∀ᵐ ω ∂μ, ‖A n ω‖ ≤ P ω/(r:ℝ)^n := by
    filter_upwards [hf] with ω hω
    have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr' hω.1 hω.2
    have hFac : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hCancel := div_le_div_of_nonneg_right h hFac.le
    dsimp only [A]
    rw [norm_div,Complex.norm_natCast]
    refine hCancel.trans_eq ?_
    rw [mul_div_assoc,mul_div_cancel_left₀ _ hFac.ne']
  have hAI (n : ℕ) : Integrable (A n) μ := by
    apply (hP.div_const _).mono' _ (hDom n)
    simpa only [A,div_eq_mul_inv] using (hMeas n).mul_const ((n.factorial:ℂ)⁻¹)
  have hAB (n : ℕ) : ‖a n‖ * (r:ℝ)^n ≤ ∫ ω, P ω ∂μ := by
    refine (le_div_iff₀ (hRP n)).mp ?_
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono_ae (hAI n).norm (hP.div_const _) (hDom n)).trans_eq (integral_div _ _)
  refine ⟨(FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_bound (∫ ω, P ω ∂μ)
    (fun n => by simpa only [FormalMultilinearSeries.ofScalars_norm] using hAB n),
    ENNReal.coe_pos.mpr hr,?_⟩
  intro z hz
  have hz' : ‖z‖ < (r:ℝ) := by
    rw [mem_eball_zero_iff,enorm_lt_coe] at hz
    exact NNReal.coe_lt_coe.mpr hz
  let R := ‖z‖/(r:ℝ)
  have hR₀ : 0 ≤ R := div_nonneg (norm_nonneg _) hr'.le
  have hR₁ : R < 1 := (div_lt_one hr').2 hz'
  let F := fun n ω => A n ω*z^n
  have hFI (n : ℕ) : Integrable (F n) μ := (hAI n).mul_const _
  have hFB (n : ℕ) : (∫ ω, ‖F n ω‖ ∂μ) ≤ (∫ ω, P ω ∂μ)*R^n := by
    have h : ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ P ω*R^n := (hDom n).mono fun ω hω => by
      rw [show ‖F n ω‖ = ‖A n ω‖*‖z‖^n by simp [F,norm_pow]]
      refine (mul_le_mul_of_nonneg_right hω (by positivity)).trans_eq ?_
      dsimp only [R]
      rw [div_pow]
      ring
    exact (integral_mono_ae (hFI n).norm (hP.mul_const _) h).trans_eq (integral_mul_const _ _)
  have hFS : Summable (fun n => ∫ ω, ‖F n ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hFB
      ((summable_geometric_of_lt_one hR₀ hR₁).mul_left _)
  have hS := hasSum_integral_of_summable_integral_norm hFI hFS
  have he : (∫ ω, ∑' n, F n ω ∂μ) = ∫ ω, f ω (0+z) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf] with ω hω
    have hSeries := hω.1.hasFPowerSeriesOnBall hr
    have he (n : ℕ) : F n ω = cauchyPowerSeries (f ω) 0 r n (fun _ => z) := by
      have h := hSeries.factorial_smul z n
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,Finset.prod_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,smul_eq_mul] at h
      dsimp only [F,A]
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff (show (n.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n)).2
      calc
        _ = z^n*iteratedDeriv n (f ω) 0 := by field_simp
        _ = _ := by rw [← h,mul_comm]
    simp_rw [he]
    exact (hSeries.hasSum hz).tsum_eq
  have hCoe (n : ℕ) : (∫ ω, F n ω ∂μ) = a n*z^n := integral_mul_const _ _
  rw [he] at hS
  simpa only [← hCoe,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using hS

end DufetelleMath.Analysis

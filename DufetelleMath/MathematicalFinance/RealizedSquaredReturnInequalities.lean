/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.CondVar
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Moment envelopes for squared log returns and bounded factor variance. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace ProbabilityTheory

namespace DufetelleMath.MathematicalFinance

/-- Exact second moment of a centered martingale increment with a
random accumulated-variance drift and a deterministic mean drift. -/
theorem norm_sq_realizedReturn_decomposition {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N A m : H) (hN : ⟪N,m⟫_ℝ = 0) (hA : ⟪A,m⟫_ℝ = 0) :
    ‖N - (1 / 2 : ℝ) • (A + m)‖^2 =
      ‖N‖^2 + ‖m‖^2 / 4 + ‖A‖^2 / 4 - ⟪N,A⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    inner_add_left,inner_add_right,real_inner_self_eq_norm_sq, hN,hA,
    show ⟪m,N⟫_ℝ = 0 from (real_inner_comm _ _).trans hN,
    show ⟪m,A⟫_ℝ = 0 from (real_inner_comm _ _).trans hA]
  rw [real_inner_comm A N]
  simp only [starRingEnd_apply,star_trivial]
  ring

/-- The square-integrable martingale and accumulated variance yield the
two price envelope endpoints of Proposition 26.1. -/
theorem norm_sq_realizedReturn_envelope {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N A m : H) {U D : ℝ} (hN : ⟪N,m⟫_ℝ = 0) (hA : ⟪A,m⟫_ℝ = 0)
    (hU : ‖N‖^2 = U) (hm : ‖m‖^2 = U^2) (hD : ‖A‖ ≤ D) :
    U + U^2 / 4 - Real.sqrt U * D ≤ ‖N - (1 / 2 : ℝ) • (A + m)‖^2 ∧
      ‖N - (1 / 2 : ℝ) • (A + m)‖^2 ≤ U + U^2 / 4 + Real.sqrt U * D + D^2 / 4 := by
  have hx : ‖N‖ = Real.sqrt U := by rw [← hU,Real.sqrt_sq (norm_nonneg N)]
  have hC : |⟪N,A⟫_ℝ| ≤ Real.sqrt U * D := by
    rw [← Real.norm_eq_abs, ← hx]
    exact (norm_inner_le_norm N A).trans (mul_le_mul_of_nonneg_left hD (norm_nonneg N))
  have hQ : ‖A‖^2 ≤ D^2 := pow_le_pow_left₀ (norm_nonneg A) hD 2
  have hb := abs_le.mp hC
  rw [norm_sq_realizedReturn_decomposition N A m hN hA,hU,hm]
  constructor
  · linarith only [hb.2,sq_nonneg ‖A‖]
  · linarith only [hb.1,hQ]

/-- The normalized variance bound from the first two moments and an
interval constraint. This holds for every admissible conditional mean. -/
theorem normalized_conditionalVariance_le_of_interval {l L M S : ℝ}
    (hl : 0 < l) (hL : l ≤ L) (hM : 0 < M) (hS : S ≤ (L+l)*M-L*l) :
    S / M^2 - 1 ≤ (L-l)^2 / (4*L*l) := by
  have hL₀ : 0 < L := hl.trans_le hL
  have h : ((L-l)^2 / (4*L*l)) - (((L+l)*M-L*l) / M^2 - 1) =
      ((L+l)*M-2*L*l)^2 / (4*L*l*M^2) := by
    field_simp
    ring
  have hp : 0 ≤ ((L+l)*M-2*L*l)^2 / (4*L*l*M^2) := by positivity
  exact (sub_le_sub_right (div_le_div_of_nonneg_right hS (sq_nonneg _)) _).trans
    (sub_nonneg.mp (h.symm ▸ hp))

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem inner_L2_const (f : Lp ℝ 2 μ) (u : ℝ) :
    ⟪f,Lp.const 2 μ u⟫_ℝ = u * ∫ x, f x ∂μ := by
  rw [L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (c := u)] with x hx
  change (Lp.const 2 μ u) x = u at hx
  rw [Real.inner_apply,hx]
  exact mul_comm _ _

/-- Probability-space version of the square-return envelope, with
the accumulated variance centered by its exact expectation. -/
theorem integral_sq_realizedReturn_envelope (N A : Lp ℝ 2 μ)
    (U D : ℝ) (hN : ∫ x, N x ∂μ = 0) (hA : ∫ x, A x ∂μ = U)
    (hU : ‖N‖^2 = U) (hD : ‖A - Lp.const 2 μ U‖ ≤ D) :
    let R := ∫ x, (N x - A x / 2)^2 ∂μ
    U + U^2 / 4 - Real.sqrt U * D ≤ R ∧
      R ≤ U + U^2 / 4 + Real.sqrt U * D + D^2 / 4 := by
  intro R
  let m : Lp ℝ 2 μ := Lp.const 2 μ U
  let B := A - m
  have h₁ : ⟪N,m⟫_ℝ = 0 := by simpa only [m,hN,mul_zero] using inner_L2_const N U
  have h₂ : ⟪B,m⟫_ℝ = 0 := by
    have hc : ∫ x, m x ∂μ = U := by
      rw [integral_congr_ae (Lp.coeFn_const (p := 2) (μ := μ) (c := U))]
      change (∫ _ : Ω, U ∂μ) = U
      simp [measureReal_def]
    change ⟪A - m,m⟫_ℝ = 0
    rw [inner_sub_left,inner_L2_const A U,inner_L2_const m U,hA,hc,sub_self]
  have hm : ‖m‖^2 = U^2 := by
    change ‖Lp.const 2 μ U‖^2 = _
    rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num)]
    simp [measureReal_def,Real.norm_eq_abs,sq_abs]
  have eq : ‖N - (1 / 2 : ℝ) • (B + m)‖^2 = R := by
    rw [show B + m = A from sub_add_cancel A m,← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub N ((1 / 2 : ℝ) • A),Lp.coeFn_smul (1/2 : ℝ) A] with x hx hy
    rw [hx,Pi.sub_apply,hy,Pi.smul_apply,Real.inner_apply,smul_eq_mul,pow_two]
    ring
  rw [← eq]
  exact norm_sq_realizedReturn_envelope N B m h₁ h₂ hU hm hD

/-- The normalized squared deviation on a probability space depends
only on the first and second moments. -/
theorem integral_sq_normalizedFactor_sub_one_eq
    (V : Ω → ℝ) (hv : MemLp V 2 μ) (hM : 0 < ∫ x, V x ∂μ) :
    let M := ∫ x, V x ∂μ
    (∫ x, (V x / M - 1)^2 ∂μ) = (∫ x, V x^2 ∂μ) / M^2 - 1 := by
  intro M
  change 0 < M at hM
  have hi := hv.integrable one_le_two
  have hv₂ := hv.integrable_sq
  have eq (x : Ω) : (V x / M - 1)^2 = (M^2)⁻¹ * V x^2 - (2 / M) * V x + 1 := by
    field_simp
    ring
  simp_rw [eq]
  rw [integral_add (f := fun x => (M^2)⁻¹ * V x^2 - (2 / M) * V x) (g := fun _ => 1)
    ((hv₂.const_mul _).sub (hi.const_mul _)) (integrable_const 1),
    integral_sub (hv₂.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  change (M^2)⁻¹ * (∫ x, V x^2 ∂μ) - (2 / M) * M + 1 = _
  field_simp
  ring

/-- The bounded-factor part of Proposition 26.1 applies to an actual
conditional probability law represented by its probability measure. -/
theorem integral_sq_normalizedFactor_sub_one_le_of_bounds
    (V : Ω → ℝ) (hV : AEMeasurable V μ) {l L : ℝ} (hl : 0 < l) (hL : l ≤ L)
    (hb : ∀ᵐ x ∂μ, l ≤ V x ∧ V x ≤ L) :
    let M := ∫ x, V x ∂μ
    (∫ x, (V x / M - 1)^2 ∂μ) ≤ (L-l)^2 / (4*L*l) := by
  intro M
  have hv : MemLp V 2 μ := memLp_of_bounded hb hV.aestronglyMeasurable 2
  have hi := memLp_one_iff_integrable.mp (hv.mono_exponent one_le_two)
  have hv₂ := hv.integrable_sq
  have hlM : l ≤ M := by
    have h := integral_mono_ae (integrable_const l) hi (hb.mono fun _ h => h.1)
    simpa [M,measureReal_def] using h
  have hM := hl.trans_le hlM
  have eS : (∫ x, V x ^ 2 ∂μ) ≤ (L+l)*M-L*l := by
    have h := integral_mono_ae hv₂ ((hi.const_mul (L+l)).sub (integrable_const (L*l)))
      (hb.mono fun x hx => by
        have hr := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
        change V x^2 ≤ (L+l)*V x-L*l
        nlinarith only [hr])
    change (∫ x, V x ^ 2 ∂μ) ≤ ∫ x, (L+l)*V x-L*l ∂μ at h
    rw [integral_sub (hi.const_mul (L+l)) (integrable_const (L*l)),integral_const_mul] at h
    simpa [M,measureReal_def] using h
  have ep := integral_sq_normalizedFactor_sub_one_eq V hv hM
  rw [ep]
  exact normalized_conditionalVariance_le_of_interval hl hL hM eS

/-- When the ratio of factor variance to its conditional mean has
conditional expectation one, the instantaneous variance separates into
the variance of the calibrated level and the remaining factor term. -/
theorem variance_calibratedLevel_mul_factorRatio {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (a W : Ω → ℝ) (ha : StronglyMeasurable[m] a) (hW : Integrable W μ)
    (hmean : μ[W | m] =ᵐ[μ] fun _ => 1) (hL2 : MemLp (fun x => a x * W x) 2 μ) :
    Var[fun x => a x * W x; μ] = Var[a; μ] + ∫ x, a x ^ 2 * (W x - 1)^2 ∂μ := by
  let c := fun x => a x * W x
  have hL : MemLp c 2 μ := hL2
  have ha' : μ[c | m] =ᵐ[μ] a := by
    have h := condExp_mul_of_stronglyMeasurable_left (m := m) ha (hL.integrable one_le_two) hW
    exact h.trans (hmean.mono fun x hx => by simp [hx])
  have hI : (∫ x, (Var[c; μ | m]) x ∂μ) = ∫ x, a x ^ 2 * (W x - 1)^2 ∂μ := by
    rw [ProbabilityTheory.condVar,integral_condExp hm]
    apply integral_congr_ae
    filter_upwards [ha'] with x hx
    change (c x - (μ[c | m]) x)^2 = _
    rw [hx]
    dsimp only [c]
    ring
  calc
    Var[c; μ] = (∫ x, (Var[c; μ | m]) x ∂μ) + Var[μ[c | m]; μ] :=
      (integral_condVar_add_variance_condExp hm hL).symm
    _ = _ := by rw [hI,variance_congr ha',add_comm]

/-- Instantaneous calibrated variance is bounded by the price-only
variance budget and the normalized-factor budget. -/
theorem variance_calibratedLevel_mul_factorRatio_le
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (a W : Ω → ℝ) (ha : StronglyMeasurable[m] a) (hW : MemLp W 2 μ)
    (hmean : μ[W | m] =ᵐ[μ] fun _ => 1) (hL2 : MemLp (fun x => a x * W x) 2 μ)
    {A d v : ℝ}
    (hBound : ∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ A*(1+d))
    (haVar : Var[a; μ] ≤ (A*d)^2) (hWVar : (∫ x, (W x - 1)^2 ∂μ) ≤ v) :
    Var[fun x => a x * W x; μ] ≤ A^2 * (d^2 + (1+d)^2*v) := by
  rw [variance_calibratedLevel_mul_factorRatio (m₀ := m₀) (μ := μ) hm a W ha
    (hW.integrable one_le_two) hmean hL2]
  let B := A*(1+d)
  have hi : Integrable (fun x => (W x - 1)^2) μ := (hW.sub (memLp_const 1)).integrable_sq
  have hb : Integrable (fun x => (a x)^2*(W x - 1)^2) μ := by
    apply (hi.const_mul (B^2)).mono'
    · exact ((ha.mono hm).aestronglyMeasurable.pow 2).mul hi.aestronglyMeasurable
    · filter_upwards [hBound] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 2) (sq_nonneg _)
  have hw : (∫ x, (a x)^2*(W x - 1)^2 ∂μ) ≤ B^2 * ∫ x, (W x - 1)^2 ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae hb (hi.const_mul _)
    filter_upwards [hBound] with x hx
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 2) (sq_nonneg _)
  calc
    _ ≤ (A*d)^2 + B^2*v := add_le_add haVar
      (hw.trans (mul_le_mul_of_nonneg_left hWVar (sq_nonneg _)))
    _ = _ := by dsimp only [B]; ring

omit [IsProbabilityMeasure μ] in
/-- Conditional normalization of a positive factor gives the calibrated
ratio's conditional mean on the original sigma-algebra. -/
theorem condExp_div_condExp_eq_one_of_positive
    {m : MeasurableSpace Ω} (V : Ω → ℝ) (hV : Integrable V μ)
    (hM : ∀ᵐ x ∂μ, 0 < (μ[V | m]) x)
    (hQ : Integrable (fun x => V x / (μ[V | m]) x) μ) :
    μ[(fun x => V x / (μ[V | m]) x) | m] =ᵐ[μ] fun _ => 1 := by
  let M := μ[V | m]
  have hi : StronglyMeasurable[m] (fun x => (M x)⁻¹) :=
    (stronglyMeasurable_condExp (m := m) (f := V) (μ := μ)).measurable.inv.stronglyMeasurable
  have hc : Integrable (fun x => (M x)⁻¹ * V x) μ := by simpa only [div_eq_mul_inv,mul_comm] using hQ
  simp_rw [div_eq_mul_inv,mul_comm (V _)]
  refine (condExp_mul_of_stronglyMeasurable_left (m := m) hi hc hV).trans ?_
  filter_upwards [hM] with x hx
  exact inv_mul_cancel₀ hx.ne'

/-- Reciprocal-square Jensen bound on each actual factor fibre. -/
theorem inv_sq_integral_le_integral_inv_sq_of_positive (V : Ω → ℝ)
    (hV : Integrable V μ) (hv : ∀ᵐ x ∂μ, 0 < V x)
    (hI : Integrable (fun x => ((V x)^2)⁻¹) μ)
    (hM : 0 < ∫ x, V x ∂μ) :
    ((∫ x, V x ∂μ)^2)⁻¹ ≤ ∫ x, ((V x)^2)⁻¹ ∂μ := by
  let M := ∫ x, V x ∂μ
  have hM' : 0 < M := hM
  let a := 3 / M^2
  let b := 2 / M^3
  have h : (∫ x, a - b * V x ∂μ) ≤ ∫ x, ((V x)^2)⁻¹ ∂μ := by
    apply integral_mono_ae ((integrable_const a).sub (hV.const_mul b)) hI
    filter_upwards [hv] with x hx
    change a - b * V x ≤ ((V x)^2)⁻¹
    have eq : ((V x)^2)⁻¹ - (a - b * V x) =
        (V x-M)^2 * (2*V x + M) / (M^3 * (V x)^2) := by
      dsimp only [a,b]
      field_simp
      ring
    exact sub_nonneg.mp (eq.symm ▸ (by positivity :
      0 ≤ (V x-M)^2 * (2*V x + M) / (M^3 * (V x)^2)))
  rw [integral_sub (integrable_const a) (hV.const_mul b), integral_const_mul] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  have he : a - b * M = (M^2)⁻¹ := by
    dsimp only [a,b]
    field_simp
    ring
  change (M^2)⁻¹ ≤ _
  exact he ▸ h

/-- The unbounded-factor variance on one fibre is controlled by
the direct centered and reciprocal second moments. -/
theorem integral_sq_normalizedFactor_sub_one_le_of_inverse_moment
    (V : Ω → ℝ) (r : ℝ) (hV : MemLp V 2 μ) (hv : ∀ᵐ x ∂μ, 0 < V x)
    (hI : Integrable (fun x => ((V x)^2)⁻¹) μ)
    (hM : 0 < ∫ x, V x ∂μ) :
    let M := ∫ x, V x ∂μ
    (∫ x, (V x/M - 1)^2 ∂μ) ≤
      (∫ x, (V x - r)^2 ∂μ) * (∫ x, ((V x)^2)⁻¹ ∂μ) := by
  intro M
  change 0 < M at hM
  have hi := hV.integrable one_le_two
  have hR : Integrable (fun x => (V x - r)^2) μ := (hV.sub (memLp_const r)).integrable_sq
  have hA : Integrable (fun x => (V x-M)^2) μ := (hV.sub (memLp_const M)).integrable_sq
  have hc : (∫ x, (V x-M)^2 ∂μ) ≤ ∫ x, (V x - r)^2 ∂μ := by
    apply sub_nonneg.mp
    rw [← integral_sub hR hA]
    have e (x : Ω) : (V x - r)^2 - (V x-M)^2 =
        (2*(M-r)) * V x + (r^2 - M^2) := by ring
    simp_rw [e]
    rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    change 0 ≤ 2*(M-r)*M + (r^2-M^2)
    nlinarith only [sq_nonneg (M-r)]
  have hInv := inv_sq_integral_le_integral_inv_sq_of_positive V hi hv hI hM
  have he (x : Ω) : (V x/M - 1)^2 = (V x-M)^2 * (M^2)⁻¹ := by
    field_simp
  simp_rw [he]
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    (mul_le_mul_of_nonneg_left hInv (integral_nonneg fun _ => sq_nonneg _))

/-- Center an L² random variable by its expectation on the probability space. -/
noncomputable def realizedVarianceCenter : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ContinuousLinearMap.id ℝ _ -
    (Lp.constL 2 μ ℝ).comp (innerSL ℝ (Lp.const 2 μ 1))

theorem realizedVarianceCenter_apply (f : Lp ℝ 2 μ) :
    realizedVarianceCenter f = f - Lp.const 2 μ (∫ x, f x ∂μ) := by
  change f - Lp.const 2 μ ⟪Lp.const 2 μ 1,f⟫_ℝ = _
  rw [real_inner_comm, inner_L2_const,one_mul]

/-- The standard deviation of accumulated variance is bounded by the
time integral of the instantaneous standard deviations. -/
theorem norm_centered_integratedVariance_le {T : Type*} [MeasurableSpace T] {ν : Measure T}
    (c : T → Lp ℝ 2 μ) (hc : Integrable c ν) :
    ‖realizedVarianceCenter (∫ t, c t ∂ν)‖ ≤ ∫ t, ‖realizedVarianceCenter (c t)‖ ∂ν := by
  rw [← realizedVarianceCenter.integral_comp_comm hc]
  exact norm_integral_le_integral_norm _

omit [IsProbabilityMeasure μ] in
/-- The product of two nonnegative conditional moments is bounded in L¹
by the unconditional L² moments. This is the outer bound for the two
second moments of the direct and inverse factor in Proposition 26.1. -/
theorem integral_nonnegative_conditionalMomentProduct_le
    (m : MeasurableSpace Ω) (f g : Ω → ℝ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (μ[f | m]) x * (μ[g | m]) x ∂μ) ≤
      Real.sqrt ((∫ x, (f x)^2 ∂μ) * (∫ x, (g x)^2 ∂μ)) := by
  let A := μ[f | m]
  let B := μ[g | m]
  have ho := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (condExp_nonneg (m := m) hf₀) (condExp_nonneg (m := m) hg₀)
    (by simpa using hf.condExp (m := m) one_le_two)
    (by simpa using hg.condExp (m := m) one_le_two)
  have h (v : Ω → ℝ) (hv : MemLp v 2 μ) :
      (∫ x, ((μ[v | m]) x)^2 ∂μ) ≤ ∫ x, (v x)^2 ∂μ := by
    have hh : Integrable (fun x => ‖v x‖^2) μ := hv.integrable_norm_pow (by norm_num)
    have e := integral_norm_condExp_rpow_le (m0 := m₀) (m := m) (p := 2) one_le_two
      (by simpa only [Real.rpow_two] using hh)
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using e
  have hA := Real.sqrt_le_sqrt (h f hf)
  have hB := Real.sqrt_le_sqrt (h g hg)
  have h' : (∫ x, A x * B x ∂μ) ≤
      Real.sqrt (∫ x, (A x)^2 ∂μ) * Real.sqrt (∫ x, (B x)^2 ∂μ) := by
    simpa only [Real.rpow_two,Real.sqrt_eq_rpow,A,B] using ho
  have hnonneg : 0 ≤ ∫ x, (f x)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [Real.sqrt_mul hnonneg]
  exact h'.trans (mul_le_mul hA hB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end

end DufetelleMath.MathematicalFinance

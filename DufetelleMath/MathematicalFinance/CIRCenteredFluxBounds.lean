/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryCenteredEnergy
import DufetelleMath.MathematicalFinance.CIRPriceLocalization

/-! Weighted bounds for the CIR scalar lift and the horizontal rank-one current. -/

open MeasureTheory ProbabilityTheory
open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The scalar marginal lift uses the full horizontal current of a
factor-constant profile. The remainder has the shape `m - 1`. -/
theorem cirMarginalLift_flux_split (ν rate a c D l lx y : ℝ) (hν : ν ≠ 0) :
    cirCenteredHorizontalFlux ν rate a c D 0 0 (fun _ => l) (fun _ => 0) (fun _ => lx) y =
      (a/2*lx+D*l) + (rate*y/ν-1)*(a/2*lx+(D-c*ν)*l) := by
  simp only [cirCenteredHorizontalFlux, sub_zero, mul_zero]
  field_simp [hν]
  ring

/-- The centered factor profile from the scalar lift has exact squared
flux norm at both levels of the stationary CIR argument. -/
theorem integral_gammaMeasure_marginalLiftKernel_moments {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) :
    let m (y : ℝ) := rate*y/ν
    let K (y : ℝ) := (m y-1)^2/m y
    Integrable K (gammaMeasure ν rate) ∧ (∫ y, K y ∂gammaMeasure ν rate) = 1/(ν-1) ∧
      Integrable (fun y => (1+y)*K y) (gammaMeasure ν rate) ∧
      (∫ y, (1+y)*K y ∂gammaMeasure ν rate) = 1/(ν-1)+1/rate := by
  intro m K
  let μ := gammaMeasure ν rate
  have hν₀ : 0 < ν := by linarith
  let : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hν₀ hr
  let : NullSingletonClass μ := by unfold μ gammaMeasure; infer_instance
  have hmpos : ∀ᵐ y ∂μ, 0 < m y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate, μ.ae_ne (0 : ℝ)] with y hy hy₀
    exact div_pos (mul_pos hr (lt_of_le_of_ne hy hy₀.symm)) hν₀
  obtain ⟨hm, hm₂, hi⟩ := DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr
  change (∫ y, m y ∂μ) = 1 at hm
  change (∫ y, (m y)^2 ∂μ) = 1+1/ν at hm₂
  change (∫ y, (m y)⁻¹ ∂μ) = ν/(ν-1) at hi
  have im : Integrable m μ := by
    by_contra h
    rw [integral_undef h] at hm
    norm_num at hm
  have im₂ : Integrable (fun y => (m y)^2) μ := by
    by_contra h
    rw [integral_undef h] at hm₂
    exact (show 0 < 1+1/ν by positivity).ne' hm₂.symm
  have ii : Integrable (fun y => (m y)⁻¹) μ := by
    by_contra h
    rw [integral_undef h] at hi
    exact (div_pos hν₀ (sub_pos.mpr hν)).ne' hi.symm
  let b (y : ℝ) := (m y)⁻¹ - 2 + m y
  let c (y : ℝ) := (m y)^2 - 2*m y + 1
  have hB : K =ᵐ[μ] b := hmpos.mono fun y hy => by
    dsimp [K, b]
    field_simp [hy.ne']
    ring
  have hC : (fun y => y*K y) =ᵐ[μ] fun y => (ν/rate)*c y := by
    filter_upwards [hmpos] with y hy
    have hyEq : y = (ν/rate)*m y := by dsimp only [m]; field_simp
    calc
      _ = (ν/rate)*(m y*K y) := by rw [← mul_assoc, ← hyEq]
      _ = _ := by dsimp only [K, c]; field_simp [hy.ne']; ring
  have ib : Integrable b μ := (ii.sub (integrable_const 2)).add im
  have ic : Integrable c μ := (im₂.sub (im.const_mul 2)).add (integrable_const 1)
  have hb : (∫ y, b y ∂μ) = 1/(ν-1) := by
    change (∫ y, ((m y)⁻¹ - 2) + m y ∂μ) = _
    have eq := integral_add (ii.sub (integrable_const 2)) im
    simp only [Pi.sub_apply] at eq
    rw [eq, integral_sub ii (integrable_const 2), hi, hm, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    field_simp [ne_of_gt (sub_pos.mpr hν)]
    ring
  have hc : (∫ y, c y ∂μ) = 1/ν := by
    change (∫ y, ((m y)^2-2*m y)+1 ∂μ) = _
    have eq := integral_add (im₂.sub (im.const_mul 2)) (integrable_const 1)
    simp only [Pi.sub_apply] at eq
    rw [eq, integral_sub im₂ (im.const_mul 2), integral_const_mul, hm, hm₂, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    ring
  have iK : Integrable K μ := ib.congr hB.symm
  have iYK : Integrable (fun y => y*K y) μ := (ic.const_mul _).congr hC.symm
  have h1 : (fun y => (1+y)*K y) = fun y => K y + y*K y := by funext y; ring
  refine ⟨iK, (integral_congr_ae hB).trans hb, h1 ▸ iK.add iYK, ?_⟩
  rw [h1]
  have eq := integral_add iK iYK
  rw [eq, integral_congr_ae hB, integral_congr_ae hC, hb, integral_const_mul, hc]
  field_simp

/-- The source after lifting the scalar marginal has zero reference
mean in the price channel. -/
theorem integral_cirMarginalLift_centered_source_eq_zero {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (a c D l lx : ℝ) (F : ℝ → ℝ)
    (hF : Integrable F (gammaMeasure ν rate)) :
    (∫ y, F y - (∫ z, F z ∂gammaMeasure ν rate) +
      (rate*y/ν-1)*(a/2*lx+(D-c*ν)*l) ∂gammaMeasure ν rate) = 0 := by
  let μ := gammaMeasure ν rate
  let m (y : ℝ) := rate*y/ν
  let avg := ∫ z, F z ∂μ
  let b := a/2*lx+(D-c*ν)*l
  change (∫ y, F y-avg+(m y-1)*b ∂μ) = 0
  let : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hm := (DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr).1
  change (∫ y, m y ∂μ) = 1 at hm
  have im : Integrable m μ := by
    by_contra h
    rw [integral_undef h] at hm
    norm_num at hm
  have h := integral_add (hF.sub (integrable_const avg)) ((im.sub (integrable_const 1)).mul_const b)
  simp only [Pi.sub_apply] at h
  rw [h, integral_sub hF (integrable_const avg), integral_mul_const,
    integral_sub im (integrable_const 1), hm]
  simp [avg, μ, integral_const, probReal_univ]

/-- The correction has the exact price-current cost at the two weights
when the scalar marginal is restored. -/
theorem cirMarginalLift_centered_source_budget {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (a c D l lx : ℝ) :
    let μ := gammaMeasure ν rate
    let m (y : ℝ) := rate*y/ν
    let b := a/2*lx+(D-c*ν)*l
    let F (y : ℝ) := (m y-1)*b
    Integrable (fun y => (F y)^2/m y) μ ∧
      (∫ y, (F y)^2/m y ∂μ) = (1/(ν-1))*b^2 ∧
      Integrable (fun y => (1+y)*((F y)^2/m y)) μ ∧
      (∫ y, (1+y)*((F y)^2/m y) ∂μ) = (1/(ν-1)+1/rate)*b^2 := by
  intro μ m b F
  obtain ⟨iA, hA, iB, hB⟩ := integral_gammaMeasure_marginalLiftKernel_moments hν hr
  have eA : (fun y => (F y)^2/m y) = fun y => ((m y-1)^2/m y)*b^2 := by
    funext y
    dsimp only [F]
    ring
  have eB : (fun y => (1+y)*((F y)^2/m y)) = fun y => ((1+y)*((m y-1)^2/m y))*b^2 := by
    funext y
    rw [congrFun eA y]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eA]
    exact iA.mul_const _
  · rw [eA, integral_mul_const, hA]
  · rw [eB]
    exact iB.mul_const _
  · rw [eB, integral_mul_const, hB]

/-- The zeroth-order horizontal rank-one part of the centered CIR flux. -/
noncomputable def cirHorizontalRankOneKernel (ν rate D c y : ℝ) : ℝ :=
  D*(rate*y/ν)+c*(ν-rate*y)/2

/-- Separate the horizontal first-moment derivative and rank-one mass
correction from the local horizontal current. -/
theorem cirCenteredHorizontalFlux_sub_local (ν rate a c D k kx : ℝ)
    (u uy ux : ℝ → ℝ) (y : ℝ) :
    cirCenteredHorizontalFlux ν rate a c D k kx u uy ux y -
      cirCenteredHorizontalFlux ν rate a c D 0 0 u uy ux y =
      -(a/2*(rate*y/ν)*kx+cirHorizontalRankOneKernel ν rate D c y*k) := by
  simp only [cirCenteredHorizontalFlux, cirHorizontalRankOneKernel, sub_zero, mul_zero]
  ring

private theorem abs_cirHorizontalRankOneKernel_le {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (D c y : ℝ) (hy : 0 ≤ y) :
    |cirHorizontalRankOneKernel ν rate D c y| ≤ (|D|+|c| *ν/2)*(1+rate*y/ν) := by
  let m := rate*y/ν
  have hm : 0 ≤ m := div_nonneg (mul_nonneg hr.le hy) hν.le
  have hνm : ν-rate*y = ν*(1-m) := by dsimp only [m]; field_simp
  have hA : |1-m| ≤ 1+m := by simpa [abs_of_nonneg hm] using abs_sub (1 : ℝ) m
  have hC : |c|/2*ν*|1-m| ≤ |c| *ν/2*(1+m) := by
    rw [div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  calc
    _ ≤ |D*m| + |c*(ν-rate*y)/2| := abs_add_le ..
    _ = |D| *m + |c|/2*ν*|1-m| := by
      rw [hνm]
      simp only [abs_mul, abs_div, abs_of_nonneg hm, abs_of_pos hν, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ ≤ |D| *(1+m)+|c| *ν/2*(1+m) :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) hC
    _ = _ := by ring

/-- The physical kernel divided by the square root of normalized variance
is square-integrable at both energy levels, with explicit constants. -/
theorem cirHorizontalRankOneKernel_energy_bound {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (D c : ℝ) (heavy : Bool) :
    let μ := gammaMeasure ν rate
    let m (y : ℝ) := rate*y/ν
    let σ (y : ℝ) := if heavy then 1+y else 1
    let C := (|D|+|c| *ν/2)^2
    let moment := ν/(ν-1)+3+(if heavy then (ν/rate)*(4+1/ν) else 0)
    Integrable (fun y => σ y*(cirHorizontalRankOneKernel ν rate D c y)^2/m y) μ ∧
      (∫ y, σ y*(cirHorizontalRankOneKernel ν rate D c y)^2/m y ∂μ) ≤ C*moment := by
  intro μ m σ C moment
  have hν₀ : 0 < ν := by linarith
  let : NullSingletonClass μ := by unfold μ gammaMeasure; infer_instance
  have hy : ∀ᵐ y ∂μ, 0 < y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate, μ.ae_ne (0 : ℝ)] with y hy hy₀
    exact lt_of_le_of_ne hy hy₀.symm
  have iBound : Integrable (fun y => σ y*((1+m y)^2/m y)) μ := by
    obtain ⟨h₀, -, h₁, -⟩ := integral_gammaMeasure_rankOneKernel_moments hν hr
    cases heavy
    · simpa [σ] using h₀
    · exact h₁
  have hInt : (∫ y, σ y*((1+m y)^2/m y) ∂μ) = moment := by
    obtain ⟨-, h₀, -, h₁⟩ := integral_gammaMeasure_rankOneKernel_moments hν hr
    cases heavy
    · simpa [σ, moment] using h₀
    · exact h₁
  let K y := σ y*(cirHorizontalRankOneKernel ν rate D c y)^2/m y
  let J y := C*(σ y*((1+m y)^2/m y))
  have hKmeas : Measurable K := by
    unfold K σ m cirHorizontalRankOneKernel
    cases heavy <;> simp <;> fun_prop
  have hBounds : ∀ᵐ y ∂μ, 0 ≤ K y ∧ K y ≤ J y := by
    filter_upwards [hy] with y hy₀
    have hm : 0 < m y := div_pos (mul_pos hr hy₀) hν₀
    have hσ : 0 ≤ σ y := by by_cases hh : heavy <;> simp [σ, hh]; positivity
    have hb := pow_le_pow_left₀ (abs_nonneg _) (abs_cirHorizontalRankOneKernel_le hν₀ hr D c y hy₀.le) 2
    rw [sq_abs, mul_pow] at hb
    constructor
    · exact div_nonneg (mul_nonneg hσ (sq_nonneg _)) hm.le
    · calc
        _ ≤ σ y*(C*(1+m y)^2)/m y :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hσ) hm.le
        _ = _ := by unfold J; ring
  have hJ : Integrable J μ := iBound.const_mul C
  have hK : Integrable K μ := hJ.mono' hKmeas.aestronglyMeasurable (hBounds.mono fun _ h => by
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2)
  refine ⟨hK, (integral_mono_ae hK hJ (hBounds.mono fun _ => And.right)).trans_eq ?_⟩
  rw [show J = fun y => C*(σ y*((1+m y)^2/m y)) from rfl, integral_const_mul, hInt]

/-- Testing the horizontal rank-one mass term costs any prescribed
fraction of the normalized horizontal gradient energy. -/
theorem cirHorizontalRankOneKernel_pairing_young {ν rate ε : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (hε : 0 < ε)
    (D c k : ℝ) (heavy : Bool) (v : ℝ → ℝ)
    (hv : AEStronglyMeasurable v (gammaMeasure ν rate))
    (hV : Integrable (fun y => (if heavy then 1+y else 1)*(rate*y/ν)*(v y)^2) (gammaMeasure ν rate)) :
    let μ := gammaMeasure ν rate
    let σ (y : ℝ) := if heavy then 1+y else 1
    let M := ν/(ν-1)+3+(if heavy then (ν/rate)*(4+1/ν) else 0)
    let J := (|D|+|c| *ν/2)^2*M
    Integrable (fun y => σ y*v y*(cirHorizontalRankOneKernel ν rate D c y*k)) μ ∧
      |∫ y, σ y*v y*(cirHorizontalRankOneKernel ν rate D c y*k) ∂μ| ≤
        ε*(∫ y, σ y*(rate*y/ν)*(v y)^2 ∂μ)+J*k^2/(4*ε) := by
  intro μ σ M J
  let m y := rate*y/ν
  let W y := σ y*m y
  let G y := (cirHorizontalRankOneKernel ν rate D c y*k)/m y
  let K y := σ y*(cirHorizontalRankOneKernel ν rate D c y)^2/m y
  have hν₀ : 0 < ν := by linarith
  let : NullSingletonClass μ := by unfold μ gammaMeasure; infer_instance
  have hY : ∀ᵐ y ∂μ, 0 < y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate, μ.ae_ne (0 : ℝ)] with y hy hy₀
    exact lt_of_le_of_ne hy hy₀.symm
  have hm : ∀ᵐ y ∂μ, 0 < m y := hY.mono fun y hy => div_pos (mul_pos hr hy) hν₀
  have hσ : ∀ᵐ y ∂μ, 0 ≤ σ y := hY.mono fun y hy => by
    by_cases h : heavy <;> simp [σ, h]
    positivity
  have hW : Measurable W := by unfold W σ m; cases heavy <;> simp <;> fun_prop
  have hG : Measurable G := by unfold G m cirHorizontalRankOneKernel; fun_prop
  have hW₀ : ∀ᵐ y ∂μ, 0 ≤ W y := hσ.mp (hm.mono (fun y hy hs => mul_nonneg hs hy.le))
  obtain ⟨iK, hK⟩ := cirHorizontalRankOneKernel_energy_bound hν hr D c heavy
  have hsq : (fun y => W y*(G y)^2) =ᵐ[μ] fun y => K y*k^2 := by
    filter_upwards [hm] with y hy
    dsimp only [W,G,K]
    field_simp [hy.ne']
  have heq : (fun y => W y*v y*G y) =ᵐ[μ] fun y => σ y*v y*(cirHorizontalRankOneKernel ν rate D c y*k) := by
    filter_upwards [hm] with y hy
    dsimp only [W,G]
    field_simp [hy.ne']
  obtain ⟨hp, hCS⟩ := DufetelleMath.MeasureTheory.integrable_weighted_pairing_and_integral_sq_le μ W v G
    hW.aestronglyMeasurable hv hG.aestronglyMeasurable hW₀ hV ((iK.mul_const _).congr hsq.symm)
  refine ⟨hp.congr heq, ?_⟩
  let U := ∫ y, W y*(v y)^2 ∂μ
  let P := ∫ y, W y*v y*G y ∂μ
  have hU₀ : 0 ≤ U := integral_nonneg_of_ae (hW₀.mono fun _ hz => mul_nonneg hz (sq_nonneg _))
  have hK₀ : 0 ≤ ∫ y, K y ∂μ := integral_nonneg_of_ae ((hσ.and hm).mono fun _ ⟨hs, hy⟩ =>
    div_nonneg (mul_nonneg hs (sq_nonneg _)) hy.le)
  have hJ₀ : 0 ≤ J := hK₀.trans hK
  have hP₂ : P^2 ≤ U*(J*k^2) := by
    rw [integral_congr_ae hsq, integral_mul_const] at hCS
    exact hCS.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK (sq_nonneg k)) hU₀)
  have hB₀ : 0 ≤ ε*U+J*k^2/(4*ε) := by positivity
  have hP : |P| ≤ ε*U + J*k^2/(4*ε) := by
    have he : 0 < 4*ε := by positivity
    have hdisc : U*(J*k^2) ≤ (ε*U+J*k^2/(4*ε))^2 := by
      have hb : ε*U*(J*k^2/(4*ε))*4 = U*(J*k^2) := by field_simp [hε.ne']
      nlinarith only [sq_nonneg (ε*U-J*k^2/(4*ε)), hb]
    exact (abs_le_of_sq_le_sq (hP₂.trans hdisc) hB₀)
  rw [← integral_congr_ae heq]
  exact hP

/-- The moment in the stationary rank-one current is controlled by
both the mass and the normalized horizontal derivative energies. -/
theorem gammaMeasure_normalizedFactor_projection {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f (gammaMeasure ν rate)) :
    let μ := gammaMeasure ν rate
    let m y := rate*y/ν
    (Integrable (fun y => (f y)^2) μ →
      Integrable (fun y => m y*f y) μ ∧
        (∫ y, m y*f y ∂μ)^2 ≤ (1+1/ν)*(∫ y, (f y)^2 ∂μ)) ∧
    (Integrable (fun y => m y*(f y)^2) μ →
      Integrable (fun y => m y*f y) μ ∧
        (∫ y, m y*f y ∂μ)^2 ≤ ∫ y, m y*(f y)^2 ∂μ) := by
  intro μ m
  have hν₀ : 0 < ν := by linarith
  have hm : Measurable m := by unfold m; fun_prop
  have hm₀ : ∀ᵐ y ∂μ, 0 ≤ m y := (ae_nonneg_gammaMeasure ν rate).mono fun y hy =>
    div_nonneg (mul_nonneg hr.le hy) hν₀.le
  obtain ⟨hM₁, hM₂, -⟩ := DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr
  change (∫ y, m y ∂μ) = 1 at hM₁
  change (∫ y, (m y)^2 ∂μ) = 1+1/ν at hM₂
  have i₁ : Integrable m μ := by
    by_contra hi
    rw [integral_undef hi] at hM₁
    norm_num at hM₁
  have i₂ : Integrable (fun y => (m y)^2) μ := by
    by_contra hi
    rw [integral_undef hi] at hM₂
    exact (show 0 < 1+1/ν by positivity).ne' hM₂.symm
  constructor
  · intro hi
    have hW : ∀ᵐ (_ : ℝ) ∂μ, 0 ≤ (1 : ℝ) := ae_of_all _ (fun _ => zero_le_one)
    have h := DufetelleMath.MeasureTheory.integrable_weighted_pairing_and_integral_sq_le μ (fun _ => 1) m f
      aestronglyMeasurable_const hm.aestronglyMeasurable hf hW
      (by simpa only [one_mul] using i₂) (by simpa only [one_mul] using hi)
    simpa only [one_mul, hM₂] using h
  · intro hi
    have h := DufetelleMath.MeasureTheory.integrable_weighted_pairing_and_integral_sq_le μ m (fun _ => 1) f
      hm.aestronglyMeasurable aestronglyMeasurable_const hf hm₀
      (by simpa only [one_pow, mul_one] using i₁) hi
    simpa only [one_pow, mul_one, hM₁, one_mul] using h

/-- The crossed positive-factor current adds a price transport in the
first gamma moment. Integration in price controls this with its mass. -/
theorem abs_cirLocalized_rankOne_transport_energy_le
    {ν : ℝ} (hν : 0 < ν) (j : ℝ) (c k : ℝ → ℝ)
    (hc : ContDiff ℝ 1 c) (hk : ContDiff ℝ 1 k) (hSupp : HasCompactSupport k)
    {C : ℝ} (hC : ∀ x, |c x| + |deriv c x| ≤ C) :
    |∫ x, cirPriceBandWeight j x * (c x*ν) * k x * deriv k x| ≤
      (C*ν)/2 * ∫ x, cirPriceBandWeight j x*(k x)^2 := by
  simpa only [mul_zero, div_zero, zero_div, add_zero, zero_add, sub_zero] using
    (abs_cirLocalized_transport_energy_le (ν := ν) (rate := 1) (y := 0) hν one_pos le_rfl j
      (fun _ => 0) c contDiff_const hc (CD := 0) (fun _ => by simp) hC k hk hSupp)

end DufetelleMath.MathematicalFinance

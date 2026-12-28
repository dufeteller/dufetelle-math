/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Centering
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The optimal loss from removing a weighted mean, and its integrated moment bounds. -/

open MeasureTheory

namespace DufetelleMath.MathematicalFinance

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

section ProbabilityFibre

variable [IsProbabilityMeasure μ]

/-- The score `J - 1/w` attains the constant `J - 1` for the
removed weighted mean when `w` has mean one. -/
theorem centered_inverse_weight_sharpness
    (w : Ω → ℝ) (hwpos : ∀ᵐ y ∂μ, 0 < w y)
    (hw : Integrable w μ) (hiw : Integrable (fun y => (w y)⁻¹) μ)
    (hwone : (∫ y, w y ∂μ) = 1) :
    let J := ∫ y, (w y)⁻¹ ∂μ
    let z (y : Ω) := J - (w y)⁻¹
    let d := ∫ y, w y * z y ∂μ
    (∫ y, z y ∂μ) = 0 ∧ d = J - 1 ∧
      (∫ y, w y * (z y - d)^2 ∂μ) = J - 1 ∧
      Integrable z μ ∧ Integrable (fun y => w y * z y) μ ∧
      Integrable (fun y => w y * (z y - d)^2) μ := by
  intro J z d
  have iz : Integrable z μ := (integrable_const J).sub hiw
  have hz : (∫ y, z y ∂μ) = 0 := by
    rw [show z = (fun y => J - (w y)⁻¹) from rfl, integral_sub (integrable_const J) hiw]
    simp [J]
  have hprod : (fun y => w y * z y) =ᵐ[μ] (fun y => J * w y - 1) := by
    filter_upwards [hwpos] with y hy
    dsimp only [z]
    field_simp [hy.ne']
  have ip : Integrable (fun y => w y * z y) μ :=
    ((hw.const_mul J).sub (integrable_const 1)).congr hprod.symm
  have hd : d = J-1 := by
    change (∫ y, w y * z y ∂μ) = _
    rw [integral_congr_ae hprod, integral_sub (hw.const_mul J) (integrable_const 1),
      integral_const_mul, hwone]
    simp
  have hvar : (fun y => w y * (z y - d)^2) =ᵐ[μ] (fun y => (w y)⁻¹ - 2 + w y) := by
    filter_upwards [hwpos] with y hy
    rw [← LSV.inverse_weight_identity (w y) hy.ne', hd]
    dsimp only [z]
    ring
  have iv : Integrable (fun y => w y * (z y - d)^2) μ :=
    ((hiw.sub (integrable_const 2)).add hw).congr hvar.symm
  refine ⟨hz, hd, ?_, iz, ip, iv⟩
  have hsub : Integrable (fun y => (w y)⁻¹ - 2) μ := hiw.sub (integrable_const 2)
  rw [integral_congr_ae hvar, integral_add hsub hw, integral_sub hiw (integrable_const 2), hwone]
  simp [J]
  ring

/-- For a fibre with inverse-weight mean above one, any smaller constant
fails on the explicit inverse-weight score. -/
theorem centered_inverse_weight_smaller_constant_fails
    (w : Ω → ℝ) (hwpos : ∀ᵐ y ∂μ, 0 < w y)
    (hw : Integrable w μ) (hiw : Integrable (fun y => (w y)⁻¹) μ)
    (hwone : (∫ y, w y ∂μ) = 1)
    (hJ : 1 < ∫ y, (w y)⁻¹ ∂μ) {K : ℝ} (hK : K < (∫ y, (w y)⁻¹ ∂μ)-1) :
    let J := ∫ y, (w y)⁻¹ ∂μ
    let z (y : Ω) := J - (w y)⁻¹
    let d := ∫ y, w y * z y ∂μ
    K * (∫ y, w y * (z y - d)^2 ∂μ) < d^2 := by
  intro J z d
  obtain ⟨_, hd, hV, _, _, _⟩ := centered_inverse_weight_sharpness w hwpos hw hiw hwone
  change d = J-1 at hd
  change (∫ y, w y * (z y - d)^2 ∂μ) = J-1 at hV
  rw [hV, hd, pow_two]
  exact mul_lt_mul_of_pos_right hK (sub_pos.mpr hJ)

end ProbabilityFibre

/-- The scalar defect bound gives an integrated pairing against a test
function whose square is integrable with the inverse-moment weight. -/
theorem abs_integral_pairing_le_of_sq_le_mul
    (d J V g : Ω → ℝ)
    (hJ : ∀ᵐ x ∂μ, 0 ≤ J x) (hV : ∀ᵐ x ∂μ, 0 ≤ V x)
    (hd : ∀ᵐ x ∂μ, (d x)^2 ≤ J x * V x)
    (hVi : Integrable V μ) (hJi : Integrable (fun x => J x * (g x)^2) μ)
    (hgm : AEStronglyMeasurable (fun x => d x * g x) μ) :
    |∫ x, d x * g x ∂μ| ≤ Real.sqrt (∫ x, V x ∂μ) *
      Real.sqrt (∫ x, J x * (g x)^2 ∂μ) := by
  let A (x : Ω) := Real.sqrt (V x)
  let B (x : Ω) := Real.sqrt (J x * (g x)^2)
  have hAsq : (fun x => (A x)^2) =ᵐ[μ] V := hV.mono fun x hx => Real.sq_sqrt hx
  have hBsq : (fun x => (B x)^2) =ᵐ[μ] (fun x => J x * (g x)^2) :=
    hJ.mono fun x hx => Real.sq_sqrt (mul_nonneg hx (sq_nonneg _))
  have hA : MemLp A 2 μ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hVi.aestronglyMeasurable)).mpr (hVi.congr hAsq.symm)
  have hB : MemLp B 2 μ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hJi.aestronglyMeasurable)).mpr (hJi.congr hBsq.symm)
  have hAB : Integrable (fun x => A x * B x) μ := hA.integrable_mul hB
  have hpt : ∀ᵐ x ∂μ, |d x * g x| ≤ A x * B x := by
    filter_upwards [hJ, hV, hd] with x hxj hxv hxd
    rw [abs_mul]
    calc
      |d x| * |g x| ≤ Real.sqrt (J x * V x) * |g x| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hxd
      _ = _ := by
        dsimp only [A, B]
        rw [Real.sqrt_mul hxj, Real.sqrt_mul hxj, Real.sqrt_sq_eq_abs, mul_left_comm]
        ac_rfl
  have hgi := hAB.mono' hgm (by simpa only [Real.norm_eq_abs] using hpt)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ fun x => Real.sqrt_nonneg (V x))
    (ae_of_all μ fun x => Real.sqrt_nonneg (J x * (g x)^2))
    (by simpa only [ENNReal.ofReal_ofNat] using hA)
    (by simpa only [ENNReal.ofReal_ofNat] using hB)
  have hcs' : (∫ x, A x * B x ∂μ) ≤
      Real.sqrt (∫ x, (A x)^2 ∂μ) * Real.sqrt (∫ x, (B x)^2 ∂μ) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hcs
  calc
    _ ≤ ∫ x, |d x * g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, A x * B x ∂μ := integral_mono_ae hgi.abs hAB hpt
    _ ≤ _ := by
      simpa only [integral_congr_ae hAsq, integral_congr_ae hBsq] using hcs'

/-- The power integrability required by Hölder for a nonnegative function. -/
private theorem memLp_of_integrable_rpow {f : Ω → ℝ} {p : ℝ}
    (hp : 0 < p) (hf : AEStronglyMeasurable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hi : Integrable (fun x => f x ^ p) μ) : MemLp f (ENNReal.ofReal p) μ := by
  refine (integrable_norm_rpow_iff hf (by simp [hp]) ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp.le]
  apply hi.congr
  filter_upwards [hn] with x hx
  rw [Real.norm_of_nonneg hx]

/-- The fibre defect belongs to `L^(2r/(r+1))` with the exact constant
from Hölder, when the inverse-moment loss has a finite `r`th moment. -/
theorem centered_defect_holder_loss
    (d J V : Ω → ℝ) {r : ℝ} (hr : 1 ≤ r)
    (hdm : AEStronglyMeasurable d μ) (hJm : AEStronglyMeasurable J μ)
    (hJ : ∀ᵐ x ∂μ, 0 ≤ J x) (hV : ∀ᵐ x ∂μ, 0 ≤ V x)
    (hd : ∀ᵐ x ∂μ, (d x)^2 ≤ J x * V x)
    (hJi : Integrable (fun x => J x ^ r) μ) (hVi : Integrable V μ) :
    Integrable (fun x => |d x| ^ (2 * r / (r + 1))) μ ∧
      (∫ x, |d x| ^ (2 * r / (r + 1)) ∂μ) ^ ((r + 1) / r) ≤
        (∫ x, J x ^ r ∂μ) ^ (1 / r) * (∫ x, V x ∂μ) := by
  let p := r + 1
  let q := (r + 1) / r
  let θ := r / (r + 1)
  have hrp : 0 < r := zero_lt_one.trans_le hr
  have hp : 1 < p := by dsimp [p]; linarith
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr <| by
    simp [p, q]
  have hθ : 0 ≤ θ := div_nonneg hrp.le (zero_lt_one.trans hp).le
  have hθp : θ * p = r := div_mul_cancel₀ r (zero_lt_one.trans hp).ne'
  have hθq : θ * q = 1 := by dsimp [θ, q]; field_simp
  have hpq' : (1 / p) * q = 1 / r := by dsimp [p, q]; field_simp
  have hqq : (1 / q) * q = 1 := div_mul_cancel₀ 1 hpq.symm.ne_zero
  let A (x : Ω) := J x ^ θ
  let B (x : Ω) := V x ^ θ
  let D (x : Ω) := |d x| ^ (2 * r / (r + 1))
  have hAn : ∀ᵐ x ∂μ, 0 ≤ A x := hJ.mono fun x hx => Real.rpow_nonneg hx _
  have hBn : ∀ᵐ x ∂μ, 0 ≤ B x := hV.mono fun x hx => Real.rpow_nonneg hx _
  have hAp : (fun x => A x ^ p) =ᵐ[μ] (fun x => J x ^ r) := by
    filter_upwards [hJ] with x hx
    dsimp only [A]
    rw [← Real.rpow_mul hx, hθp]
  have hBq : (fun x => B x ^ q) =ᵐ[μ] V := by
    filter_upwards [hV] with x hx
    dsimp only [B]
    rw [← Real.rpow_mul hx, hθq, Real.rpow_one]
  have hpow : Continuous (fun x : ℝ => x ^ θ) :=
    continuous_id.rpow_const fun _ => Or.inr hθ
  have hA := memLp_of_integrable_rpow (zero_lt_one.trans hp)
    (hpow.comp_aestronglyMeasurable hJm) hAn (hJi.congr hAp.symm)
  have hB := memLp_of_integrable_rpow hpq.symm.pos
    (hpow.comp_aestronglyMeasurable hVi.aestronglyMeasurable) hBn (hVi.congr hBq.symm)
  let := hpq.ennrealOfReal
  have hAB : Integrable (fun x => A x * B x) μ := hA.integrable_mul hB
  have hDn (x : Ω) : 0 ≤ D x := Real.rpow_nonneg (abs_nonneg _) _
  have hDAB : ∀ᵐ x ∂μ, D x ≤ A x * B x := by
    filter_upwards [hJ, hV, hd] with x hxj hxv hxd
    have h := Real.rpow_le_rpow (sq_nonneg (d x)) hxd hθ
    rw [Real.mul_rpow hxj hxv] at h
    rw [← sq_abs (d x), ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)] at h
    have hDexp : 2 * θ = 2 * r / (r + 1) := by dsimp only [θ]; ring
    simpa only [D, A, B, hDexp] using h
  have hD : Integrable D μ := hAB.mono_nonneg
    ((continuous_abs.rpow_const fun _ => Or.inr (by positivity : 0 ≤ 2 * r / (r + 1)))
      |>.comp_aestronglyMeasurable hdm) (ae_of_all μ hDn) hDAB
  have hbound := (integral_mono_ae hD hAB hDAB).trans
    (integral_mul_le_Lp_mul_Lq_of_nonneg hpq hAn hBn hA hB)
  rw [integral_congr_ae hAp, integral_congr_ae hBq] at hbound
  have hDint : 0 ≤ ∫ x, D x ∂μ := integral_nonneg hDn
  have hJint : 0 ≤ ∫ x, J x ^ r ∂μ :=
    integral_nonneg_of_ae (hJ.mono fun x hx => Real.rpow_nonneg hx _)
  have hVint : 0 ≤ ∫ x, V x ∂μ := integral_nonneg_of_ae hV
  refine ⟨hD, ?_⟩
  have h := Real.rpow_le_rpow hDint hbound hpq.symm.pos.le
  rw [Real.mul_rpow (Real.rpow_nonneg hJint _) (Real.rpow_nonneg hVint _),
    ← Real.rpow_mul hJint, ← Real.rpow_mul hVint, hpq', hqq, Real.rpow_one] at h
  exact h

private theorem conditional_nonnegative_power_bound [IsFiniteMeasure μ]
    (m : MeasurableSpace Ω) {f : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hfm : AEStronglyMeasurable[m₀] f μ) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hf : Integrable (fun x => f x ^ p) μ) :
    let F := μ[f | m]
    Integrable (fun x => F x ^ p) μ ∧ (∫ x, F x ^ p ∂μ) ≤ ∫ x, f x ^ p ∂μ := by
  intro F
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hF₀ : ∀ᵐ x ∂μ, 0 ≤ F x := condExp_nonneg hf₀
  have hfEq : (fun x => f x ^ p) =ᵐ[μ] (fun x => ‖f x‖ ^ p) :=
    hf₀.mono fun x hx => by simp only [Real.norm_of_nonneg hx]
  have hFEq : (fun x => F x ^ p) =ᵐ[μ] (fun x => ‖F x‖ ^ p) :=
    hF₀.mono fun x hx => by simp only [Real.norm_of_nonneg hx]
  have hF := (memLp_of_integrable_rpow (m₀ := m₀) hp₀ hfm hf₀ hf).condExp (m0 := m₀) (m := m)
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have h := hF.integrable_norm_rpow (by simp [hp₀]) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp₀.le] at h
  refine ⟨h.congr hFEq.symm, ?_⟩
  rw [integral_congr_ae hFEq, integral_congr_ae hfEq]
  exact integral_norm_condExp_rpow_le (m0 := m₀) (m := m) hp (hf.congr hfEq)

/-- The product of the conditional direct and reciprocal moments has
its `r`th integral bounded by two unconditional power moments. -/
theorem integral_conditional_inverse_moment_product_le [IsFiniteMeasure μ]
    (m : MeasurableSpace Ω) (v : Ω → ℝ) {r l l' : ℝ}
    (hr : 1 ≤ r) (hl : l.HolderConjugate l') (hv : ∀ᵐ x ∂μ, 0 < v x)
    (hvm : AEStronglyMeasurable[m₀] v μ) (him : AEStronglyMeasurable[m₀] (fun x => (v x)⁻¹) μ)
    (hvi : Integrable (fun x => v x ^ (r * l)) μ)
    (hii : Integrable (fun x => (v x)⁻¹ ^ (r * l')) μ) :
    let M := μ[v | m]
    let N := μ[(fun x => (v x)⁻¹) | m]
    Integrable (fun x => (M x * N x) ^ r) μ ∧
      (∫ x, (M x * N x) ^ r ∂μ) ≤ (∫ x, v x ^ (r * l) ∂μ) ^ (1 / l) *
        (∫ x, (v x)⁻¹ ^ (r * l') ∂μ) ^ (1 / l') := by
  intro M N
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hrl : 1 ≤ r * l := one_le_mul_of_one_le_of_one_le hr hl.lt.le
  have hrl' : 1 ≤ r * l' := one_le_mul_of_one_le_of_one_le hr hl.symm.lt.le
  have hv₀ : ∀ᵐ x ∂μ, 0 ≤ v x := hv.mono fun x hx => hx.le
  have hi₀ : ∀ᵐ x ∂μ, 0 ≤ (v x)⁻¹ := hv₀.mono fun x hx => inv_nonneg.mpr hx
  have hM₀ : ∀ᵐ x ∂μ, 0 ≤ M x := condExp_nonneg hv₀
  have hN₀ : ∀ᵐ x ∂μ, 0 ≤ N x := condExp_nonneg hi₀
  obtain ⟨hMp, hMJ⟩ := conditional_nonnegative_power_bound (m₀ := m₀) m hrl hvm hv₀ hvi
  obtain ⟨hNp, hNJ⟩ := conditional_nonnegative_power_bound (m₀ := m₀) m hrl' him hi₀ hii
  let A (x : Ω) := M x ^ r
  let B (x : Ω) := N x ^ r
  have hpow : Continuous (fun x : ℝ => x ^ r) :=
    continuous_id.rpow_const fun _ => Or.inr hr₀
  have hA₀ : ∀ᵐ x ∂μ, 0 ≤ A x := hM₀.mono fun x hx => Real.rpow_nonneg hx _
  have hB₀ : ∀ᵐ x ∂μ, 0 ≤ B x := hN₀.mono fun x hx => Real.rpow_nonneg hx _
  have hAP : (fun x => A x ^ l) =ᵐ[μ] (fun x => M x ^ (r * l)) :=
    hM₀.mono fun x hx => (Real.rpow_mul hx _ _).symm
  have hBP : (fun x => B x ^ l') =ᵐ[μ] (fun x => N x ^ (r * l')) :=
    hN₀.mono fun x hx => (Real.rpow_mul hx _ _).symm
  have hMm : AEStronglyMeasurable[m₀] M μ := integrable_condExp.aestronglyMeasurable
  have hNm : AEStronglyMeasurable[m₀] N μ := integrable_condExp.aestronglyMeasurable
  have hA := memLp_of_integrable_rpow (m₀ := m₀) hl.pos
    (hpow.comp_aestronglyMeasurable hMm) hA₀ (hMp.congr hAP.symm)
  have hB := memLp_of_integrable_rpow (m₀ := m₀) hl.symm.pos
    (hpow.comp_aestronglyMeasurable hNm) hB₀ (hNp.congr hBP.symm)
  have hPr : (fun x => (M x * N x) ^ r) =ᵐ[μ] (fun x => A x * B x) := by
    filter_upwards [hM₀, hN₀] with x hx hy using Real.mul_rpow hx hy
  let := hl.ennrealOfReal
  refine ⟨(hA.integrable_mul hB).congr hPr.symm, ?_⟩
  have hb := integral_mul_le_Lp_mul_Lq_of_nonneg hl hA₀ hB₀ hA hB
  rw [integral_congr_ae hAP, integral_congr_ae hBP] at hb
  rw [integral_congr_ae hPr]
  refine hb.trans (mul_le_mul ?_ ?_ ?_ ?_)
  · exact Real.rpow_le_rpow (integral_nonneg_of_ae (hM₀.mono fun x hx =>
      Real.rpow_nonneg hx _)) hMJ (by positivity [hl.pos])
  · exact Real.rpow_le_rpow (integral_nonneg_of_ae (hN₀.mono fun x hx =>
      Real.rpow_nonneg hx _)) hNJ (by positivity [hl.symm.pos])
  · exact Real.rpow_nonneg (integral_nonneg_of_ae (hN₀.mono fun x hx =>
      Real.rpow_nonneg hx _)) _
  · exact Real.rpow_nonneg (integral_nonneg_of_ae (hv₀.mono fun x hx =>
      Real.rpow_nonneg hx _)) _

end DufetelleMath.MathematicalFinance

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Relative fibre mass balances for the weak flux remainders of §18. -/

open MeasureTheory

namespace DufetelleMath.MathematicalFinance

/-- The diagonal remainder is the discrepancy of the two total mass
ratios times the change of the normalized flux field. -/
theorem fibreDiagonalFlux_defect_eq (U W K K' : ℝ) :
    U*K' - K - (W*K'-K + (U-W)*K) = (U-W)*(K'-K) := by ring

/-- The crossed remainder has the geometric mass ratio and an exact
square-root square term. -/
theorem fibreCrossedFlux_defect_eq (U W H H' : ℝ) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    U*H' - H - (Real.sqrt U*Real.sqrt W*H'-H + (U-W)*H/2) =
      Real.sqrt U*(Real.sqrt U-Real.sqrt W)*(H'-H) + (Real.sqrt U-Real.sqrt W)^2*H/2 := by
  let s := Real.sqrt U
  let t := Real.sqrt W
  rw [← Real.sq_sqrt hU, ← Real.sq_sqrt hW]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg U), Real.sqrt_sq (Real.sqrt_nonneg W)]
  ring

/-- At a CIR product reference the weighted crossed remainder takes the
same normalized fields as the diagonal remainder. -/
theorem fibreCIRCrossedFlux_defect_eq (U W K K' : ℝ) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    Real.sqrt U*Real.sqrt W*K' - K - (W*K'-K + (U-W)*K/2) =
      Real.sqrt W*(Real.sqrt U-Real.sqrt W)*(K'-K) - (Real.sqrt U-Real.sqrt W)^2*K/2 := by
  rw [← Real.sq_sqrt hU, ← Real.sq_sqrt hW]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg U), Real.sqrt_sq (Real.sqrt_nonneg W)]
  ring

private theorem abs_sqrt_sub_one_le (U : ℝ) (hU : 0 ≤ U) : |Real.sqrt U - 1| ≤ |U-1| := by
  let s := Real.sqrt U
  have hs : s^2 = U := Real.sq_sqrt hU
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hD : 0 < s+1 := by positivity
  have he : s-1 = (U-1)/(s+1) := (eq_div_iff hD.ne').mpr (by nlinarith only [hs])
  change |s-1| ≤ _
  rw [he,abs_div,abs_of_pos hD]
  exact div_le_self (abs_nonneg _) (by linarith)

private theorem abs_geometricMean_sub_one_le {U W z : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hzU : |U-1| ≤ z) (hzW : |W-1| ≤ z) : |Real.sqrt U * Real.sqrt W-1| ≤ z := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      x ≤ Real.sqrt x * Real.sqrt y ∧ Real.sqrt x * Real.sqrt y ≤ y := by
    have hm := Real.sqrt_le_sqrt hxy
    constructor
    · calc
        x = Real.sqrt x * Real.sqrt x := by rw [← pow_two, Real.sq_sqrt hx]
        _ ≤ _ := mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg x)
    · calc
        _ ≤ Real.sqrt y * Real.sqrt y := mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg y)
        _ = y := by rw [← pow_two, Real.sq_sqrt (hx.trans hxy)]
  rcases le_total U W with he | he
  · obtain ⟨hlo,hhi⟩ := h U W hU he
    exact abs_le.mpr ⟨by linarith only [hlo,(abs_le.mp hzU).1],by linarith only [hhi,(abs_le.mp hzW).2]⟩
  · obtain ⟨hlo,hhi⟩ := h W U hW he
    rw [mul_comm (Real.sqrt U)]
    exact abs_le.mpr ⟨by linarith only [hlo,(abs_le.mp hzW).1],by linarith only [hhi,(abs_le.mp hzU).2]⟩

private theorem normalizedFieldDifference_le {D s G z e : ℝ}
    (hD : 0 ≤ D) (hDsup : D ≤ 2*G) (hG : 0 ≤ G)
    (hrel : |s-1| ≤ z) (hScaled : s*D ≤ e+G*|s-1|) : D ≤ e+3*G*z := by
  calc
    D = s*D + (1-s)*D := by ring
    _ ≤ (e+G*|s-1|) + |s-1| *(2*G) := by
      refine add_le_add hScaled (mul_le_mul ?_ hDsup hD (abs_nonneg _))
      have h := neg_le_abs (s-1)
      linarith only [h]
    _ = e+3*G*|s-1| := by ring
    _ ≤ _ := add_le_add (le_refl e) (mul_le_mul_of_nonneg_left hrel (show 0 ≤ 3*G by positivity))

/-- The normalized diagonal and crossed density changes are controlled by
the fibre mass displacement and the two original relative mass changes. -/
theorem normalizedMarkedFibreDifferences_le {U W z zi G DK DH : ℝ}
    (hU : 0 ≤ U) (hW : 0 ≤ W) (hG : 0 ≤ G)
    (hDK : 0 ≤ DK) (hDH : 0 ≤ DH) (hDKsup : DK ≤ 2*G) (hDHsup : DH ≤ 2*G)
    (hzU : |U-1| ≤ z) (hzW : |W-1| ≤ z)
    (hK : W*DK ≤ zi+G*|W-1|)
    (hH : (Real.sqrt U*Real.sqrt W)*DH ≤ zi/2+G*|Real.sqrt U*Real.sqrt W-1|) :
    DK ≤ zi+3*G*z ∧ DH ≤ zi/2+3*G*z :=
  ⟨normalizedFieldDifference_le hDK hDKsup hG hzW hK,
    normalizedFieldDifference_le hDH hDHsup hG (abs_geometricMean_sub_one_le hU hW hzU hzW) hH⟩

private theorem sqrt_mul_abs_sqrt_sub_le {U W : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W) :
    Real.sqrt U * |Real.sqrt U-Real.sqrt W| ≤ |U-W| := by
  have h := mul_le_mul_of_nonneg_right (show Real.sqrt U ≤ Real.sqrt U+Real.sqrt W from
    le_add_of_nonneg_right (Real.sqrt_nonneg W))
    (abs_nonneg (Real.sqrt U-Real.sqrt W))
  have hEq : (Real.sqrt U+Real.sqrt W)*|Real.sqrt U-Real.sqrt W| = |U-W| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg U) (Real.sqrt_nonneg W)),← abs_mul]
    congr 1
    linear_combination Real.sq_sqrt hU - Real.sq_sqrt hW
  exact h.trans_eq hEq

/-- Once the linear terms are subtracted, the diagonal, crossed and CIR
weighted crossed defects obey the §18 fibre budgets. All inputs `DK`,
`DH` are the L¹ sizes of the normalized marked density changes. -/
theorem markedFibreFluxRemainder_bounds {U W z zi G DK DH : ℝ}
    (hU : 0 ≤ U) (hW : 0 ≤ W) (hG : 0 ≤ G)
    (hDK : 0 ≤ DK) (hDH : 0 ≤ DH)
    (hzU : |U-1| ≤ z) (hzW : |W-1| ≤ z) (hzUW : |U-W| ≤ z)
    (hDKz : DK ≤ zi+3*G*z) (hDHz : DH ≤ zi/2+3*G*z) :
    |U-W| *DK ≤ z*(zi+3*G*z) ∧
    Real.sqrt U*|Real.sqrt U-Real.sqrt W| *DH + (Real.sqrt U-Real.sqrt W)^2*G/2 ≤ z*(zi/2+5*G*z) ∧
    Real.sqrt W*|Real.sqrt U-Real.sqrt W| *DK + (Real.sqrt U-Real.sqrt W)^2*G/2 ≤ z*(zi+5*G*z) := by
  have hz : 0 ≤ z := (abs_nonneg _).trans hzU
  have h₁ : Real.sqrt U*|Real.sqrt U-Real.sqrt W| ≤ z := (sqrt_mul_abs_sqrt_sub_le hU hW).trans hzUW
  have h₂ : Real.sqrt W*|Real.sqrt U-Real.sqrt W| ≤ z := by
    simpa only [abs_sub_comm U W,abs_sub_comm (Real.sqrt W) (Real.sqrt U)] using
      (sqrt_mul_abs_sqrt_sub_le hW hU).trans (by simpa only [abs_sub_comm W U] using hzUW)
  have hs : |Real.sqrt U-Real.sqrt W| ≤ 2*z := by
    have h := abs_sub_le (Real.sqrt U) 1 (Real.sqrt W)
    rw [abs_sub_comm 1 (Real.sqrt W)] at h
    linarith only [h,(abs_sqrt_sub_one_le U hU).trans hzU,(abs_sqrt_sub_one_le W hW).trans hzW]
  have hs₂ : (Real.sqrt U-Real.sqrt W)^2 ≤ (2*z)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hf : (Real.sqrt U-Real.sqrt W)^2 * G/2 ≤ 2*G*z^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hs₂ hG]
  exact ⟨mul_le_mul hzUW hDKz hDK hz, (add_le_add (mul_le_mul h₁ hDHz hDH hz) hf).trans_eq (by ring),
    (add_le_add (mul_le_mul h₂ hDKz hDK hz) hf).trans_eq (by ring)⟩

/-- The scaled L¹ distance of two marked fields splits into the
unnormalized field difference and the change of normalization. -/
theorem integral_abs_normalizedMarkedFieldDiff_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (v f g : Ω → ℝ) {s : ℝ} (hs : 0 < s)
    (hf : Integrable (fun x => v x*f x) μ) (hg : Integrable (fun x => v x*g x) μ) :
    s*(∫ x, |v x*g x/s - v x*f x| ∂μ) ≤
      (∫ x, |v x*(g x-f x)| ∂μ) + |s-1| *(∫ x, |v x*f x| ∂μ) := by
  let F := fun x => v x*f x
  let G := fun x => v x*g x
  have hF₁ : Integrable (fun x => |F x|) μ := hf.abs
  have hDiff₁ : Integrable (fun x => |v x*(g x-f x)|) μ := by
    convert (hg.sub hf).abs using 1
    funext x
    exact congrArg abs (mul_sub _ _ _)
  change s*(∫ x, |G x/s - F x| ∂μ) ≤ _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hDiff₁ (hF₁.const_mul _)]
  refine integral_mono_ae (((hg.div_const s).sub hf).abs.const_mul s) (hDiff₁.add (hF₁.const_mul _))
    (ae_of_all _ fun x => ?_)
  change s*|G x/s-F x| ≤ |v x*(g x-f x)| + |s-1| *|F x|
  calc
    _ = |s*(G x/s-F x)| := by rw [abs_mul,abs_of_pos hs]
    _ = |G x - s*F x| := by rw [mul_sub,mul_div_cancel₀ _ hs.ne']
    _ = |v x*(g x-f x) - (s-1)*F x| := by congr 1; dsimp only [G,F]; ring
    _ ≤ _ := (abs_sub _ _).trans_eq (by rw [abs_mul (s-1) (F x)])

/-- Positive posterior factor densities give a finite geometric mass
bound for the square-root-weighted marked fields. -/
theorem integral_sqrt_mul_density_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (v p : Ω → ℝ) (hv : ∀ᵐ x ∂μ, 0 ≤ v x) (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hP : Integrable p μ) (hV : Integrable (fun x => v x*p x) μ) :
    Integrable (fun x => Real.sqrt (v x)*p x) μ ∧
      (∫ x, Real.sqrt (v x)*p x ∂μ) ≤
        Real.sqrt (∫ x, p x ∂μ)*Real.sqrt (∫ x, v x*p x ∂μ) := by
  let a := fun x => Real.sqrt (p x)
  let b := fun x => Real.sqrt (v x*p x)
  have ha : MemLp a 2 μ := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hP.aestronglyMeasurable)).mpr
    exact hP.congr (hp.mono fun x hx => (Real.sq_sqrt hx).symm)
  have hb : MemLp b 2 μ := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hV.aestronglyMeasurable)).mpr
    refine hV.congr ?_
    filter_upwards [hv,hp] with x hx hp
    exact (Real.sq_sqrt (mul_nonneg hx hp)).symm
  have hab : (a*b) =ᵐ[μ] fun x => Real.sqrt (v x)*p x := by
    filter_upwards [hv,hp] with x hv hp
    change Real.sqrt (p x)*Real.sqrt (v x*p x) = _
    rw [Real.sqrt_mul hv, show Real.sqrt (p x) * (Real.sqrt (v x) * Real.sqrt (p x)) =
      Real.sqrt (v x)*(Real.sqrt (p x))^2 by ring, Real.sq_sqrt hp]
  refine ⟨(memLp_one_iff_integrable.mp (ha.mul hb)).congr hab,?_⟩
  have h₀a : 0 ≤ᵐ[μ] a := ae_of_all _ fun _ => Real.sqrt_nonneg _
  have h₀b : 0 ≤ᵐ[μ] b := ae_of_all _ fun _ => Real.sqrt_nonneg _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two h₀a h₀b
    (by simpa using ha) (by simpa using hb)
  have hIa : (∫ x, (a x)^2 ∂μ) = ∫ x, p x ∂μ := integral_congr_ae (hp.mono fun x hp => Real.sq_sqrt hp)
  have hIb : (∫ x, (b x)^2 ∂μ) = ∫ x, v x*p x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hv,hp] with x hv hp
    exact Real.sq_sqrt (mul_nonneg hv hp)
  have h' : (∫ x, a x*b x ∂μ) ≤ Real.sqrt (∫ x, (a x)^2 ∂μ)*Real.sqrt (∫ x, (b x)^2 ∂μ) := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h
  change (∫ x, (a*b) x ∂μ) ≤ _ at h'
  rwa [integral_congr_ae hab,hIa,hIb] at h'

private theorem integral_abs_le_of_integrable_dominating {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, |f x| ≤ g x) :
    Integrable f μ ∧ (∫ x, |f x| ∂μ) ≤ ∫ x, g x ∂μ := by
  have hfI : Integrable f μ := hg.mono' hf (by simpa only [Real.norm_eq_abs] using h)
  exact ⟨hfI,integral_mono_ae hfI.abs hg h⟩

/-- For a normalized reference fibre, the change of each moment and the
discrepancy between the two mass ratios are controlled by the same weighted
L¹ displacement. The two moment integrals of the reference are one. -/
theorem normalizedFibre_mass_ratios_le_displacement {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (v p p' : Ω → ℝ) (hv : ∀ᵐ x ∂μ, 0 ≤ v x)
    (hp : Integrable p μ) (hp' : Integrable p' μ)
    (hm : Integrable (fun x => v x*p x) μ) (hm' : Integrable (fun x => v x*p' x) μ)
    (hP : (∫ x, p x ∂μ) = 1) (hM : (∫ x, v x*p x ∂μ) = 1) :
    let U := ∫ x, p' x ∂μ
    let W := ∫ x, v x*p' x ∂μ
    let z := ∫ x, (1+v x)*|p' x-p x| ∂μ
    |U-1| ≤ z ∧ |W-1| ≤ z ∧ |U-W| ≤ z := by
  intro U W z
  let δ := fun x => p' x-p x
  let r := fun x => v x*p' x-v x*p x
  have hr : Integrable r μ := hm'.sub hm
  have hδ : Integrable δ μ := hp'.sub hp
  have hEq (x : Ω) : r x = v x*δ x := by dsimp only [r,δ]; ring
  have hZ : Integrable (fun x => (1+v x)*|δ x|) μ := by
    apply (hδ.abs.add hr.abs).congr
    filter_upwards [hv] with x hx
    change |δ x| + |r x| = (1+v x)*|δ x|
    rw [hEq,abs_mul,abs_of_nonneg hx,add_mul,one_mul]
  have hDmat : (∫ x, δ x ∂μ) = U-1 := by
    rw [integral_sub (f := p') (g := p) hp' hp,hP]
  have hRmat : (∫ x, r x ∂μ) = W-1 := by
    rw [integral_sub (f := fun x => v x*p' x) (g := fun x => v x*p x) hm' hm,hM]
  have hDiff : (∫ x, δ x-r x ∂μ) = U-W := by
    rw [integral_sub (f := δ) (g := r) hδ hr,hDmat,hRmat]
    ring
  have habs (f : Ω → ℝ) : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  constructor
  · rw [← hDmat]
    refine (habs δ).trans (integral_mono_ae hδ.abs hZ ?_)
    filter_upwards [hv] with x hx
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  constructor
  · rw [← hRmat]
    refine (habs r).trans (integral_mono_ae hr.abs hZ ?_)
    filter_upwards [hv] with x hx
    rw [hEq,abs_mul,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · rw [← hDiff]
    refine (habs (δ-r)).trans (integral_mono_ae (hδ.sub hr).abs hZ ?_)
    filter_upwards [hv] with x hx
    change |δ x-r x| ≤ (1+v x)*|δ x|
    refine (abs_sub _ _).trans_eq ?_
    rw [hEq,abs_mul,abs_of_nonneg hx,add_mul,one_mul]

private theorem integrable_weightedMark_and_integral_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (weight density mark : Ω → ℝ) {G : ℝ}
    (hw : AEMeasurable weight μ) (hm : AEMeasurable mark μ)
    (hwp : Integrable (fun x => weight x*density x) μ) (hw₀ : ∀ᵐ x ∂μ, 0 ≤ weight x)
    (hdom : ∀ᵐ x ∂μ, |mark x| ≤ G*density x) :
    Integrable (fun x => weight x*mark x) μ ∧
      (∫ x, |weight x*mark x| ∂μ) ≤ G*(∫ x, weight x*density x ∂μ) := by
  have he := integral_abs_le_of_integrable_dominating (hw.mul hm).aestronglyMeasurable (hwp.const_mul G)
    (by
      filter_upwards [hw₀,hdom] with x hx hm
      change |weight x*mark x| ≤ G*(weight x*density x)
      rw [abs_mul,abs_of_nonneg hx,mul_left_comm]
      exact mul_le_mul_of_nonneg_left hm hx)
  rwa [integral_const_mul] at he

private theorem integral_abs_div_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → ℝ) {q : ℝ} (hq : 0 < q) :
    (∫ x, |f x/q| ∂μ) = (∫ x, |f x| ∂μ)/q := by
  simp_rw [abs_div,abs_of_pos hq,integral_div]

private theorem integral_abs_sub_le_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, |f x-g x| ∂μ) ≤ (∫ x, |f x| ∂μ) + ∫ x, |g x| ∂μ := by
  rw [← integral_add (f := fun x => |f x|) (g := fun x => |g x|) hf.abs hg.abs]
  exact integral_mono_ae (hf.sub hg).abs (hf.abs.add hg.abs) (ae_of_all _ fun x => abs_sub _ _)

private theorem integral_abs_scaledSub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (a b : ℝ) :
    (∫ x, |a*f x-b*g x| ∂μ) ≤ |a| *(∫ x, |f x| ∂μ) + |b| *(∫ x, |g x| ∂μ) := by
  have h := integral_abs_sub_le_sum (hf.const_mul a) (hg.const_mul b)
  simpa only [abs_mul, integral_const_mul] using h

private theorem integral_abs_scaledChange_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (s : ℝ) :
    (∫ x, |s*g x-f x| ∂μ) ≤ (∫ x, |g x-f x| ∂μ) + |s-1| *(∫ x, |g x| ∂μ) := by
  have h := integral_abs_scaledSub_le (hg.sub hf) hg 1 (-(s-1))
  simp only [abs_one, one_mul, abs_neg] at h
  have hEq (x : Ω) : g x-f x - (-(s-1))*g x = s*g x-f x := by ring
  simpa only [hEq, Pi.sub_apply] using h

/-- The L¹ bounds for the normalized diagonal and crossed fields and the
three exact weak flux defects on a physical reference fibre. Both reference
masses are one. Marks may have either sign, and the factor may be unbounded. -/
theorem normalizedMarkedFibreFlux_integral_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (v p p' f f' : Ω → ℝ) (G : ℝ)
    (hvMeas : AEMeasurable v μ) (hfMeas : AEMeasurable f μ) (hf'Meas : AEMeasurable f' μ)
    (hv : ∀ᵐ x ∂μ, 0 ≤ v x) (hp₀ : ∀ᵐ x ∂μ, 0 ≤ p x) (hp'₀ : ∀ᵐ x ∂μ, 0 ≤ p' x)
    (hp : Integrable p μ) (hp' : Integrable p' μ)
    (hm : Integrable (fun x => v x*p x) μ) (hm' : Integrable (fun x => v x*p' x) μ)
    (hP : (∫ x, p x ∂μ) = 1) (hM : (∫ x, v x*p x ∂μ) = 1)
    (hU : 0 < ∫ x, p' x ∂μ) (hW : 0 < ∫ x, v x*p' x ∂μ) (hG : 0 ≤ G)
    (hMark : ∀ᵐ x ∂μ, |f x| ≤ G*p x) (hMark' : ∀ᵐ x ∂μ, |f' x| ≤ G*p' x)
    (hDelta : Integrable (fun x => (1+v x)*|f' x-f x|) μ) :
    let U := ∫ x, p' x ∂μ
    let W := ∫ x, v x*p' x ∂μ
    let z := ∫ x, (1+v x)*|p' x-p x| ∂μ
    let zi := ∫ x, (1+v x)*|f' x-f x| ∂μ
    let k := fun x => v x*f x
    let k' := fun x => v x*f' x/W
    let h := fun x => Real.sqrt (v x)*f x
    let h' := fun x => Real.sqrt (v x)*f' x/(Real.sqrt U*Real.sqrt W)
    let diagonal := fun x => U*k' x-k x-(W*k' x-k x+(U-W)*k x)
    let crossed := fun x => U*h' x-h x-(Real.sqrt U*Real.sqrt W*h' x-h x+(U-W)*h x/2)
    let cir := fun x => Real.sqrt U*Real.sqrt W*k' x-k x-(W*k' x-k x+(U-W)*k x/2)
    (∫ x, |k' x-k x| ∂μ) ≤ zi+3*G*z ∧ (∫ x, |h' x-h x| ∂μ) ≤ zi/2+3*G*z ∧
      (∫ x, |diagonal x| ∂μ) ≤ z*(zi+3*G*z) ∧ (∫ x, |crossed x| ∂μ) ≤ z*(zi/2+5*G*z) ∧
      (∫ x, |cir x| ∂μ) ≤ z*(zi+5*G*z) ∧
      (∫ x, |U*k' x-k x| ∂μ) ≤ zi+4*G*z ∧ (∫ x, |U*h' x-h x| ∂μ) ≤ zi/2+4*G*z ∧
      (∫ x, |Real.sqrt U*Real.sqrt W*k' x-k x| ∂μ) ≤ zi+4*G*z := by
  intro U W z zi k k' h h' diagonal crossed cir
  let S := Real.sqrt U*Real.sqrt W
  have hS : 0 < S := mul_pos (Real.sqrt_pos.mpr hU) (Real.sqrt_pos.mpr hW)
  obtain ⟨hk, hkMass⟩ := integrable_weightedMark_and_integral_abs_le v p f hvMeas hfMeas hm hv hMark
  obtain ⟨hkRaw, hkRawMass⟩ := integrable_weightedMark_and_integral_abs_le v p' f' hvMeas hf'Meas hm' hv hMark'
  obtain ⟨hGeom, hGeomMass⟩ := integral_sqrt_mul_density_le μ v p hv hp₀ hp hm
  obtain ⟨hGeom', hGeom'Mass⟩ := integral_sqrt_mul_density_le μ v p' hv hp'₀ hp' hm'
  have hSqrtMeas : AEMeasurable (fun x => Real.sqrt (v x)) μ :=
    Real.continuous_sqrt.measurable.comp_aemeasurable hvMeas
  have hSqrt₀ : ∀ᵐ x ∂μ, 0 ≤ Real.sqrt (v x) := ae_of_all _ fun _ => Real.sqrt_nonneg _
  obtain ⟨hh,hhMass⟩ := integrable_weightedMark_and_integral_abs_le _ p f hSqrtMeas hfMeas hGeom hSqrt₀ hMark
  obtain ⟨hhRaw,hhRawMass⟩ := integrable_weightedMark_and_integral_abs_le _ p' f' hSqrtMeas hf'Meas hGeom' hSqrt₀ hMark'
  have hk' : Integrable k' μ := hkRaw.div_const W
  have hh' : Integrable h' μ := hhRaw.div_const S
  have hk₁ : (∫ x, |k x| ∂μ) ≤ G := by simpa only [hM,mul_one] using hkMass
  have hh₁ : (∫ x, |h x| ∂μ) ≤ G := by
    rw [hP,hM,Real.sqrt_one,mul_one] at hGeomMass
    exact hhMass.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hGeomMass hG)
  have hk'₁ : (∫ x, |k' x| ∂μ) ≤ G := by
    change (∫ x, |v x*f' x/W| ∂μ) ≤ G
    rw [integral_abs_div_eq _ hW,div_le_iff₀ hW]
    exact hkRawMass
  have hh'₁ : (∫ x, |h' x| ∂μ) ≤ G := by
    change (∫ x, |Real.sqrt (v x)*f' x/S| ∂μ) ≤ G
    rw [integral_abs_div_eq _ hS,div_le_iff₀ hS]
    exact hhRawMass.trans (mul_le_mul_of_nonneg_left hGeom'Mass hG)
  have hRawK : (∫ x, |v x*(f' x-f x)| ∂μ) ≤ zi := by
    refine (integral_abs_le_of_integrable_dominating (hvMeas.mul (hf'Meas.sub hfMeas)).aestronglyMeasurable
      hDelta ?_).2
    filter_upwards [hv] with x hx
    change |v x * (f' x - f x)| ≤ _
    rw [abs_mul,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hRawH : (∫ x, |Real.sqrt (v x)*(f' x-f x)| ∂μ) ≤ zi/2 := by
    change _ ≤ (∫ x, (1+v x)*|f' x-f x| ∂μ)/2
    rw [← integral_div]
    refine (integral_abs_le_of_integrable_dominating (hSqrtMeas.mul (hf'Meas.sub hfMeas)).aestronglyMeasurable
      (hDelta.div_const 2) ?_).2
    filter_upwards [hv] with x hx
    change |Real.sqrt (v x) * (f' x - f x)| ≤ _
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := Real.sq_sqrt hx
    have hle : Real.sqrt (v x) ≤ (1+v x)/2 := by nlinarith only [h,sq_nonneg (Real.sqrt (v x)-1)]
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hKsc := integral_abs_normalizedMarkedFieldDiff_le μ v f f' hW hk hkRaw
  have hHsc := integral_abs_normalizedMarkedFieldDiff_le μ (fun x => Real.sqrt (v x)) f f' hS hh hhRaw
  have hK : W*(∫ x, |k' x-k x| ∂μ) ≤ zi+G*|W-1| :=
    hKsc.trans ((add_le_add hRawK (mul_le_mul_of_nonneg_left hk₁ (abs_nonneg _))).trans_eq (by ring))
  have hH : S*(∫ x, |h' x-h x| ∂μ) ≤ zi/2+G*|S-1| :=
    hHsc.trans ((add_le_add hRawH (mul_le_mul_of_nonneg_left hh₁ (abs_nonneg _))).trans_eq (by ring))
  have hKsup : (∫ x, |k' x-k x| ∂μ) ≤ 2*G :=
    (integral_abs_sub_le_sum hk' hk).trans ((add_le_add hk'₁ hk₁).trans_eq (by ring))
  have hHsup : (∫ x, |h' x-h x| ∂μ) ≤ 2*G :=
    (integral_abs_sub_le_sum hh' hh).trans ((add_le_add hh'₁ hh₁).trans_eq (by ring))
  obtain ⟨hzU,hzW,hzUW⟩ := normalizedFibre_mass_ratios_le_displacement μ v p p' hv hp hp' hm hm' hP hM
  have hDK₀ : 0 ≤ ∫ x, |k' x-k x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  have hDH₀ : 0 ≤ ∫ x, |h' x-h x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨hDK,hDH⟩ := normalizedMarkedFibreDifferences_le hU.le hW.le hG hDK₀ hDH₀
    hKsup hHsup hzU hzW hK hH
  obtain ⟨hDiagonal,hCrossed,hCIR⟩ := markedFibreFluxRemainder_bounds hU.le hW.le hG
    hDK₀ hDH₀ hzU hzW hzUW hDK hDH
  refine ⟨hDK,hDH,?_,?_,?_,?_,?_,?_⟩
  · simp_rw [show ∀ x, diagonal x = (U-W)*(k' x-k x) from
      fun x => fibreDiagonalFlux_defect_eq U W (k x) (k' x), abs_mul, integral_const_mul]
    exact hDiagonal
  · let D := Real.sqrt U-Real.sqrt W
    have hEq (x : Ω) : crossed x = Real.sqrt U*D*(h' x-h x) - (-(D^2/2))*h x := by
      calc
        crossed x = Real.sqrt U*D*(h' x-h x) + D^2*h x/2 :=
          fibreCrossedFlux_defect_eq U W (h x) (h' x) hU.le hW.le
        _ = _ := by ring
    simp_rw [hEq]
    have hBound := integral_abs_scaledSub_le (hh'.sub hh) hh (Real.sqrt U*D) (-(D^2/2))
    have hCoefficient : 0 ≤ D^2/2 := by positivity
    rw [abs_mul (Real.sqrt U),abs_of_nonneg (Real.sqrt_nonneg _),abs_neg,abs_of_nonneg hCoefficient] at hBound
    refine hBound.trans ?_
    calc
      _ ≤ Real.sqrt U*|D| *(∫ x, |h' x-h x| ∂μ) + (D^2/2)*G :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hh₁ hCoefficient)
      _ ≤ _ := by convert hCrossed using 1; ring
  · let D := Real.sqrt U-Real.sqrt W
    have hEq (x : Ω) : cir x = Real.sqrt W*D*(k' x-k x) - (D^2/2)*k x := by
      calc
        cir x = Real.sqrt W*D*(k' x-k x) - D^2*k x/2 :=
          fibreCIRCrossedFlux_defect_eq U W (k x) (k' x) hU.le hW.le
        _ = _ := by ring
    simp_rw [hEq]
    have hBound := integral_abs_scaledSub_le (hk'.sub hk) hk (Real.sqrt W*D) (D^2/2)
    have hCoefficient : 0 ≤ D^2/2 := by positivity
    rw [abs_mul (Real.sqrt W),abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg hCoefficient] at hBound
    refine hBound.trans ?_
    calc
      _ ≤ Real.sqrt W*|D| *(∫ x, |k' x-k x| ∂μ) + (D^2/2)*G :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hk₁ hCoefficient)
      _ ≤ _ := by convert hCIR using 1; ring
  · refine (integral_abs_scaledChange_le hk hk' U).trans ?_
    calc
      _ ≤ zi+3*G*z+z*G := add_le_add hDK (mul_le_mul hzU hk'₁ (integral_nonneg fun _ => abs_nonneg _) ((abs_nonneg _).trans hzU))
      _ = _ := by ring
  · refine (integral_abs_scaledChange_le hh hh' U).trans ?_
    calc
      _ ≤ zi/2+3*G*z+z*G := add_le_add hDH (mul_le_mul hzU hh'₁ (integral_nonneg fun _ => abs_nonneg _) ((abs_nonneg _).trans hzU))
      _ = _ := by ring
  · have hzS : |S-1| ≤ z := abs_geometricMean_sub_one_le hU.le hW.le hzU hzW
    refine (integral_abs_scaledChange_le hk hk' S).trans ?_
    calc
      _ ≤ zi+3*G*z+z*G := add_le_add hDK (mul_le_mul hzS hk'₁ (integral_nonneg fun _ => abs_nonneg _) ((abs_nonneg _).trans hzS))
      _ = _ := by ring

end DufetelleMath.MathematicalFinance

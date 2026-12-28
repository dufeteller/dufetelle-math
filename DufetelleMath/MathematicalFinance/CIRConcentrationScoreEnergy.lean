/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConcentrationScaling
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.L2Space

/-! Upper energy bounds for the concentration score in physical coordinates. -/

open MeasureTheory

namespace DufetelleMath.MathematicalFinance

/-- The derivative of the concentrated score with respect to the price
coordinate, including the derivative of the reference density. -/
theorem hasDerivAt_cirConcentration_scorePrice {q ϕ : ℝ → ℝ}
    {x x₀ ℓ dq dϕ amplitude b : ℝ} (hq : HasDerivAt q dq x) (hpos : 0 < q x)
    (hϕ : HasDerivAt ϕ dϕ ((x-x₀)/ℓ)) :
    HasDerivAt (fun z => amplitude*b*ϕ ((z-x₀)/ℓ)/q z)
      (amplitude*b/q x*(dϕ/ℓ-(dq/q x)*ϕ ((x-x₀)/ℓ))) x := by
  have h := ((hasDerivAt_translated_dilated_profile hϕ).const_mul (amplitude*b)).div hq hpos.ne'
  convert h using 1
  field_simp

/-- Time differentiation of the amplitude displays the parabolic scaling
and the lower-order derivative of the reference marginal separately. -/
theorem hasDerivAt_cirConcentration_scoreTime {q χ : ℝ → ℝ}
    {t t₀ ℓ dq dχ c b profile : ℝ} (hq : HasDerivAt q dq t) (hpos : 0 < q t)
    (hχ : HasDerivAt χ dχ ((t-t₀)/ℓ^2)) :
    HasDerivAt (fun s => c*b*profile*χ ((s-t₀)/ℓ^2)/q s)
      (c*b*profile/q t*(dχ/ℓ^2-(dq/q t)*χ ((t-t₀)/ℓ^2))) t := by
  have h := ((hasDerivAt_translated_dilated_profile hχ).const_mul (c*b*profile)).div hq hpos.ne'
  convert h using 1
  field_simp

/-- In the transported time derivative the second inverse power of the
price width occurs only in the leading term. All other terms contain
at most one inverse power. -/
theorem cirConcentration_transportedScoreRate_eq (c b q dx dt D ℓ χ dχ ϕ dϕ : ℝ) (hq : 0 < q) :
    q*(c*b*ϕ/q*(dχ/ℓ^2-(dt/q)*χ) - D*(c*χ*b/q*(dϕ/ℓ-(dx/q)*ϕ))) =
      c*b*(dχ/ℓ^2)*ϕ - c*χ*b*(D*dϕ/ℓ+(dt/q-D*(dx/q))*ϕ) := by
  field_simp
  ring

/-- The concentrated score has a pointwise upper bound in the physical
energy. The only enhanced energy is the horizontal derivative of its
profile. Bounds on `1/q` and `qₓ/q` are required only where the profile
and its derivatives are supported. -/
theorem cirConcentration_scoreSpatialEnergy_le {q Q X χ b db ϕ dϕ m η : ℝ}
    (hq : 0 < q) (hQ : 1/q ≤ Q) (hX : |X| ≤ η) (hm : 0 ≤ m) :
    q*((χ*b*ϕ/q)^2 + m*(χ*b/q*(dϕ-X*ϕ))^2 + (χ*db*ϕ/q)^2) ≤
      (χ^2*Q)*((b^2+db^2+2*m*b^2*η^2)*ϕ^2+2*m*b^2*dϕ^2) := by
  have hQ₀ : 0 ≤ Q := (div_pos zero_lt_one hq).le.trans hQ
  have hAbs : X^2 ≤ η^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hX 2
  have hYoung : (dϕ-X*ϕ)^2 ≤ 2*dϕ^2+2*η^2*ϕ^2 := by
    have h := mul_le_mul_of_nonneg_right hAbs (sq_nonneg ϕ)
    nlinarith only [h,sq_nonneg (dϕ+X*ϕ)]
  have hExpr (z : ℝ) :
      q*((χ*b*ϕ/q)^2+m*(χ*b/q*z)^2+(χ*db*ϕ/q)^2) =
        χ^2*(1/q)*((b^2+db^2)*ϕ^2+m*b^2*z^2) := by
    field_simp
    ring
  rw [hExpr]
  have hLead := mul_le_mul_of_nonneg_left hYoung (mul_nonneg hm (sq_nonneg b))
  have hNonneg : 0 ≤ (b^2+db^2)*ϕ^2+m*b^2*(dϕ-X*ϕ)^2 := by positivity
  calc
    _ ≤ χ^2*Q*((b^2+db^2)*ϕ^2+m*b^2*(dϕ-X*ϕ)^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (sq_nonneg χ)) hNonneg
    _ ≤ χ^2*Q*((b^2+db^2)*ϕ^2+m*b^2*(2*dϕ^2+2*η^2*ϕ^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hLead) (mul_nonneg (sq_nonneg _) hQ₀)
    _ = _ := by ring

/-- Spatial energy of the concentrated score, integrated in the actual
reference density on a price slice. Bounds on the density and its price
score are only needed on the support of the localized price profiles. -/
theorem cirConcentration_scoreSpatialEnergy_integral_le {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (q X ϕ ϕ' : ℝ → ℝ) (m b db : Y → ℝ)
    (x₀ χ Q S : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hq : ∀ x, 0 < q x)
    (hMeasQ : Measurable q) (hMeasX : Measurable X)
    (hMeasϕ : Measurable ϕ) (hMeasϕ' : Measurable ϕ')
    (hϕ : Integrable (fun x => (ϕ x)^2)) (hϕ' : Integrable (fun x => (ϕ' x)^2))
    (hb : Integrable (fun y => (b y)^2) ν) (hdb : Integrable (fun y => (db y)^2) ν)
    (hmb : Integrable (fun y => m y*(b y)^2) ν) (hm : ∀ᵐ y ∂ν, 0 ≤ m y)
    (hBound : ∀ x, ϕ ((x-x₀)/ℓ) ≠ 0 ∨ ϕ' ((x-x₀)/ℓ) ≠ 0 → 1/q x ≤ Q ∧ |X x| ≤ S) :
    let A := ∫ x, (ϕ x)^2
    let A' := ∫ x, (ϕ' x)^2
    let M := ∫ y, m y*(b y)^2 ∂ν
    let B := ∫ y, (b y)^2 ∂ν
    let H := ∫ y, (db y)^2 ∂ν
    let energy := fun x => ∫ y,
      q x*((χ*b y*ϕ ((x-x₀)/ℓ)/q x)^2 + m y*((χ*b y/q x)*(ϕ' ((x-x₀)/ℓ)/ℓ-X x*ϕ ((x-x₀)/ℓ)))^2)
        + q x*(χ*db y*ϕ ((x-x₀)/ℓ)/q x)^2 ∂ν
    Integrable energy ∧ (∫ x, energy x) ≤ χ^2*Q*(ℓ*A*(B+H+2*M*S^2)+(2*A'/ℓ)*M) := by
  intro A A' M B H energy
  let d := fun x => ϕ ((x-x₀)/ℓ)
  let e := fun x => ϕ' ((x-x₀)/ℓ)/ℓ
  -- Separate the factor moments before estimating the price integral.
  have he (x : ℝ) : energy x =
      χ^2*(1/q x)*((B+H)*(d x)^2+M*(e x-X x*d x)^2) := by
    have hPoint (y : Y) :
        q x*((χ*b y*d x/q x)^2 + m y*(χ*b y/q x*(e x-X x*d x))^2) +
          q x*(χ*db y*d x/q x)^2 = χ^2*(1/q x)*
            (((b y)^2+(db y)^2)*(d x)^2+m y*(b y)^2*(e x-X x*d x)^2) := by
      field_simp [(hq x).ne']
      ring
    change (∫ y, q x*((χ*b y*d x/q x)^2 + m y*(χ*b y/q x*(e x-X x*d x))^2) +
      q x*(χ*db y*d x/q x)^2 ∂ν) = _
    simp_rw [hPoint]
    rw [integral_const_mul,integral_add (f := fun y => ((b y)^2+(db y)^2)*(d x)^2)
      (g := fun y => m y*(b y)^2*(e x-X x*d x)^2) ((hb.add hdb).mul_const _) (hmb.mul_const _),
      integral_mul_const,integral_mul_const,integral_add (f := fun y => (b y)^2) (g := fun y => (db y)^2) hb hdb]
  have hM : 0 ≤ M := integral_nonneg_of_ae (hm.mono fun y hy => mul_nonneg hy (sq_nonneg _))
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hH : 0 ≤ H := integral_nonneg fun _ => sq_nonneg _
  let upper := fun x => χ^2*Q*((B+H+2*M*S^2)*(d x)^2+2*M*(e x)^2)
  have hUpper (x : ℝ) : energy x ≤ upper x := by
    rw [he]
    by_cases h : d x ≠ 0 ∨ ϕ' ((x-x₀)/ℓ) ≠ 0
    · have hLocal := hBound x h
      have hQ : 0 ≤ Q := (div_pos zero_lt_one (hq x)).le.trans hLocal.1
      have hSq : (X x)^2 ≤ S^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hLocal.2 2
      have hSq' : (e x-X x*d x)^2 ≤ 2*(e x)^2+2*S^2*(d x)^2 := by
        nlinarith only [sq_nonneg (e x+X x*d x),mul_le_mul_of_nonneg_right hSq (sq_nonneg (d x))]
      have hFactor := add_le_add (le_refl ((B+H)*(d x)^2)) (mul_le_mul_of_nonneg_left hSq' hM)
      calc
        _ ≤ χ^2*Q*((B+H)*(d x)^2+M*(e x-X x*d x)^2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLocal.1 (sq_nonneg χ)) (by positivity)
        _ ≤ χ^2*Q*((B+H)*(d x)^2+M*(2*(e x)^2+2*S^2*(d x)^2)) :=
          mul_le_mul_of_nonneg_left hFactor (mul_nonneg (sq_nonneg χ) hQ)
        _ = _ := by dsimp only [upper]; ring
    · have hD : d x = 0 := not_ne_iff.mp (fun hD => h (.inl hD))
      have hE : e x = 0 := by
        dsimp only [e]
        rw [not_ne_iff.mp (fun h' => h (.inr h')),zero_div]
      simp only [upper,hD,hE,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,add_zero,le_refl]
  have hScale {f : ℝ → ℝ} (hf : Integrable f) : Integrable (fun x => f ((x-x₀)/ℓ)) := by
    have h := (hf.comp_mul_right' (inv_ne_zero hℓ.ne')).comp_add_right (-x₀)
    simpa only [sub_eq_add_neg,div_eq_mul_inv] using h
  have hd : Integrable (fun x => (d x)^2) := hScale hϕ
  have heI : Integrable (fun x => (e x)^2) := by simpa only [e,div_pow] using (hScale hϕ').div_const (ℓ^2)
  have hu : Integrable upper := ((hd.const_mul _).add (heI.const_mul _)).const_mul _
  have hE₀ (x : ℝ) : 0 ≤ energy x := by
    rw [he]
    have hp := hq x
    positivity
  have hMeasD : Measurable d := hMeasϕ.comp (by fun_prop)
  have hMeasE : Measurable e := (hMeasϕ'.comp (by fun_prop)).div_const _
  have hMeas : Measurable energy := by
    rw [show energy = fun x => χ^2*(1/q x)*((B+H)*(d x)^2+M*(e x-X x*d x)^2) from funext he]
    fun_prop
  have hI : Integrable energy := hu.mono' hMeas.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hE₀ x)] using hUpper x)
  have hInt := integral_mono hI hu hUpper
  change (∫ x, energy x) ≤ ∫ x, χ^2*Q*((B+H+2*M*S^2)*(d x)^2+2*M*(e x)^2) at hInt
  rw [integral_const_mul,integral_add (f := fun x => (B+H+2*M*S^2)*(d x)^2) (g := fun x => 2*M*(e x)^2)
    (hd.const_mul _) (heI.const_mul _),integral_const_mul,integral_const_mul] at hInt
  have hDi : (∫ x, (d x)^2) = ℓ*A := integral_translated_dilated_profile (fun x => (ϕ x)^2) x₀ hℓ
  have hEi : (∫ x, (e x)^2) = A'/ℓ := by
    simp_rw [e,div_pow,integral_div,integral_translated_dilated_profile (fun x => (ϕ' x)^2) x₀ hℓ]
    change ℓ*A'/ℓ^2 = A'/ℓ
    field_simp
  rw [hDi,hEi] at hInt
  exact ⟨hI,hInt.trans_eq (by ring)⟩

/-- The spatial energy budget integrates over a parabolic time strip with
order `ℓ`. Lower-order contributions carry two additional powers of width. -/
theorem cirConcentration_scoreEnergy_time_integral_le (energy χ : ℝ → ℝ) (t₀ : ℝ)
    {ℓ A B Q : ℝ} (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hχ : Integrable (fun t => (χ t)^2)) (hMeas : AEStronglyMeasurable energy volume)
    (hEnergy : ∀ᵐ t ∂volume, 0 ≤ energy t ∧
      energy t ≤ (χ ((t-t₀)/ℓ^2))^2*Q*(ℓ*A+B/ℓ)) :
    Integrable energy ∧ (∫ t, energy t) ≤ ℓ*Q*(A+B)*(∫ t, (χ t)^2) := by
  let N := ∫ t, (χ t)^2
  let d := fun t => (χ ((t-t₀)/ℓ^2))^2
  have hd : Integrable d := by
    have h := (hχ.comp_mul_right' (inv_ne_zero (sq_pos_of_pos hℓ).ne')).comp_add_right (-t₀)
    simpa only [d,sub_eq_add_neg,div_eq_mul_inv] using h
  have hu : Integrable (fun t => d t*(Q*(ℓ*A+B/ℓ))) := hd.mul_const _
  have hBnd : ∀ᵐ t ∂volume, ‖energy t‖ ≤ d t*(Q*(ℓ*A+B/ℓ)) := by
    filter_upwards [hEnergy] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg ht.1,← mul_assoc]
    exact ht.2
  have hI := hu.mono' hMeas hBnd
  have h := integral_mono_ae hI hu (by filter_upwards [hBnd] with t ht; exact (le_abs_self _).trans ht)
  rw [integral_mul_const,integral_translated_dilated_profile (fun t => (χ t)^2) t₀ (sq_pos_of_pos hℓ)] at h
  have hN : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  have hsq : ℓ^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hℓ.le hℓ₁ 2
  refine ⟨hI,h.trans ?_⟩
  calc
    (ℓ^2*N)*(Q*(ℓ*A+B/ℓ)) = (ℓ*Q*N)*(ℓ^2*A+B) := by field_simp
    _ ≤ (ℓ*Q*N)*(A+B) := mul_le_mul_of_nonneg_left
      (add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq hA) (le_refl _)) (by positivity)
    _ = _ := by ring

/-- The time flux of the concentrated score after one horizontal primitive
has space-time square energy of order `ℓ`. Its derivative identity is
proved separately by `hasDerivAt_parabolicSeparation_timePrimitive`. -/
theorem cirConcentration_timePrimitive_energy_eq (χ' Ψ : ℝ → ℝ) (t₀ x₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ t, ∫ x, (χ' ((t-t₀)/ℓ^2)*Ψ ((x-x₀)/ℓ)/ℓ)^2) =
      ℓ*(∫ t, (χ' t)^2)*(∫ x, (Ψ x)^2) :=
  integral_sq_parabolicSeparation_priceRate_eq χ' Ψ t₀ x₀ hℓ

/-- Testing the leading time derivative with a smooth compact test moves
one price derivative onto the test. The square integrable time flux then
has the width scaling of `cirConcentration_timePrimitive_energy_eq`. -/
theorem integral_cirConcentration_timeRate_test_eq
    (χ' Ψ ϕ test : ℝ → ℝ) (t₀ x₀ t : ℝ) {ℓ : ℝ}
    (hΨ : ∀ x, HasDerivAt Ψ (ϕ x) x) (hϕ : Continuous ϕ)
    (hTest : ContDiff ℝ 1 test) (hSupport : HasCompactSupport test) :
    (∫ x, test x*(χ' ((t-t₀)/ℓ^2)*ϕ ((x-x₀)/ℓ)/ℓ^2)) =
      -(∫ x, deriv test x*(χ' ((t-t₀)/ℓ^2)*Ψ ((x-x₀)/ℓ)/ℓ)) := by
  let G := fun x => χ' ((t-t₀)/ℓ^2)*Ψ ((x-x₀)/ℓ)/ℓ
  let S := fun x => χ' ((t-t₀)/ℓ^2)*ϕ ((x-x₀)/ℓ)/ℓ^2
  have hCΨ : Continuous Ψ := continuous_iff_continuousAt.mpr fun x => (hΨ x).continuousAt
  have hCG : Continuous G := by dsimp only [G]; fun_prop
  have hCS : Continuous S := by dsimp only [S]; fun_prop
  have hU (x : ℝ) : HasDerivAt G (S x) x :=
    hasDerivAt_parabolicSeparation_timePrimitive χ' Ψ ϕ t₀ x₀ t x (hΨ _)
  have hI₁ : Integrable (fun x => test x*S x) :=
    (hTest.continuous.mul hCS).integrable_of_hasCompactSupport hSupport.mul_right
  have hI₂ : Integrable (fun x => deriv test x*G x) :=
    (hTest.continuous_deriv_one.mul hCG).integrable_of_hasCompactSupport hSupport.deriv.mul_right
  have hI₃ : Integrable (fun x => test x*G x) :=
    (hTest.continuous.mul hCG).integrable_of_hasCompactSupport hSupport.mul_right
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hTest.differentiable (by norm_num) x).hasDerivAt) (fun x _ => hU x) hI₁ hI₂ hI₃

/-- The spatial primitive and the lower-order part of the time derivative
act continuously on any energy space whose maps to the pivot and weighted
horizontal gradient are continuous. -/
theorem norm_cirConcentration_timeRateDual_le {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (value gradient : V →L[ℝ] E) (R G : E) :
    ‖(innerSL ℝ R).comp value-(innerSL ℝ G).comp gradient‖ ≤ ‖R‖*‖value‖+‖G‖*‖gradient‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [innerSL_apply_norm] using (innerSL ℝ R).opNorm_comp_le value
  · simpa only [innerSL_apply_norm] using (innerSL ℝ G).opNorm_comp_le gradient

/-- The squared dual time norm is integrable when the primitive and the
lower-order term are square integrable. This passes their width estimates
to the time derivative in the dual of the energy space. -/
theorem integral_sq_cirConcentration_timeRateDual_le {V E Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Z] (μ : Measure Z) (value gradient : V →L[ℝ] E) (R G : Z → E)
    (hR : MemLp R 2 μ) (hG : MemLp G 2 μ)
    (hMeas : AEStronglyMeasurable (fun t => ‖(innerSL ℝ (R t)).comp value-(innerSL ℝ (G t)).comp gradient‖^2) μ) :
    let T := fun t => (innerSL ℝ (R t)).comp value-(innerSL ℝ (G t)).comp gradient
    Integrable (fun t => ‖T t‖^2) μ ∧ (∫ t, ‖T t‖^2 ∂μ) ≤
      2*‖value‖^2*(∫ t, ‖R t‖^2 ∂μ)+2*‖gradient‖^2*(∫ t, ‖G t‖^2 ∂μ) := by
  intro T
  have hRI := hR.norm.integrable_sq
  have hGI := hG.norm.integrable_sq
  have hU : Integrable (fun t => (2*‖value‖^2)*‖R t‖^2+(2*‖gradient‖^2)*‖G t‖^2) μ :=
    (hRI.const_mul _).add (hGI.const_mul _)
  have hB (t : Z) : ‖T t‖^2 ≤ (2*‖value‖^2)*‖R t‖^2+(2*‖gradient‖^2)*‖G t‖^2 := by
    have hb := pow_le_pow_left₀ (norm_nonneg (T t))
      (norm_cirConcentration_timeRateDual_le value gradient (R t) (G t)) 2
    exact hb.trans (by nlinarith only [sq_nonneg (‖R t‖*‖value‖-‖G t‖*‖gradient‖)])
  have hMeas' : AEStronglyMeasurable (fun t => ‖T t‖^2) μ := hMeas
  have hI := hU.mono' hMeas' (ae_of_all _ fun t => by
    change ‖(‖T t‖^2 : ℝ)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖T t‖)]
    exact hB t)
  have h := integral_mono hI hU hB
  rw [integral_add (f := fun t => (2*‖value‖^2)*‖R t‖^2) (g := fun t => (2*‖gradient‖^2)*‖G t‖^2)
    (hRI.const_mul _) (hGI.const_mul _),integral_const_mul,integral_const_mul] at h
  exact ⟨hI,h⟩

end DufetelleMath.MathematicalFinance

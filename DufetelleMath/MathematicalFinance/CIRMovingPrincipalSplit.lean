/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankTest

/-! Quadratic splitting of the conjugated price current. All products
are integrable in the fixed pivot before the integral is split. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

theorem integrable_cirPivotPair (f g : Lp ℝ 2 μ) {a : Z → ℝ} {A : ℝ}
    (ha : AEStronglyMeasurable a μ) (hc : ∀ᵐ z ∂μ, |a z| ≤ A) :
    Integrable (fun z => a z*f z*g z) μ := by
  have h := ((Lp.memLp f).integrable_mul (Lp.memLp g)).bdd_mul ha
    (by simpa only [Real.norm_eq_abs] using hc)
  exact h.congr (ae_of_all _ fun z => (mul_assoc (a z) (f z) (g z)).symm)

/-- Split the physical current using a stationary section T and its
tilted replacement J. The three corrections have separate estimates. -/
theorem cirMovingPrincipal_split (X Y T J : Lp ℝ 2 μ)
    {a b : Z → ℝ} {A B : ℝ} (d : ℝ)
    (ha : AEStronglyMeasurable a μ) (hae : ∀ᵐ z ∂μ, |a z| ≤ A)
    (hb : AEStronglyMeasurable b μ) (hbe : ∀ᵐ z ∂μ, |b z| ≤ B) :
    let R := X-T
    (∫ z, a z*(X-J) z*X z + b z*X z*Y z + d*(Y z)^2 ∂μ) =
      (∫ z, a z*(R z)^2 + b z*R z*Y z + d*(Y z)^2 ∂μ) +
      (∫ z, a z*T z*R z ∂μ) + (∫ z, b z*T z*Y z ∂μ) -
      (∫ z, a z*(J-T) z*X z ∂μ) := by
  intro R
  let F (z : Z) := a z*(R z)^2 + b z*R z*Y z + d*(Y z)^2
  let G (z : Z) := a z*T z*R z
  let K (z : Z) := b z*T z*Y z
  let L (z : Z) := a z*(J-T) z*X z
  have iR : Integrable (fun z => a z*(R z)^2) μ := by
    refine (integrable_cirPivotPair R R ha hae).congr ?_
    exact ae_of_all _ fun z => by dsimp only; rw [sq,mul_assoc]
  have iF : Integrable F μ := (iR.add (integrable_cirPivotPair R Y hb hbe)).add
    ((Lp.memLp Y).integrable_sq.const_mul d)
  have iG : Integrable G μ := integrable_cirPivotPair T R ha hae
  have iK : Integrable K μ := integrable_cirPivotPair T Y hb hbe
  have iL : Integrable L μ := integrable_cirPivotPair (J-T) X ha hae
  have he : (fun z => a z*(X-J) z*X z + b z*X z*Y z + d*(Y z)^2) =ᵐ[μ]
      fun z => F z + G z + K z - L z := by
    filter_upwards [Lp.coeFn_sub X J,Lp.coeFn_sub X T,Lp.coeFn_sub J T] with z hx hr hj
    dsimp only [F,G,K,L,R]
    rw [hx,hr,hj,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply]
    ring
  have iFG : Integrable (fun z => F z + G z) μ := iF.add iG
  have iFGK : Integrable (fun z => F z + G z + K z) μ := iFG.add iK
  rw [integral_congr_ae he,integral_sub iFGK iL, integral_add iFG iK,integral_add iF iG]

end DufetelleMath.MathematicalFinance

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentTorusCurrents
import LSV.PeriodicSpatialTranslations
import LSV.CompactSpatialTestDescent

/-! Translation covariance of the periodic conditional-moment profiles. -/

open MeasureTheory Set LSV

namespace DufetelleMath.MathematicalFinance

/-- Averaging over a full periodic fibre commutes with translation in price.
The translation of the integration variable also preserves the average. -/
theorem marginal_add_shift {L : ℝ} (hL : 0 ≤ L) (f : ℝ × ℝ → ℝ)
    (hf : ∀ x, Function.Periodic (fun y => f (x,y)) L)
    (c : ℝ × ℝ) (x : ℝ) :
    marginal L (fun z => f (z+c)) x = marginal L f (x+c.1) := by
  let g := fun y => f (x+c.1,y)
  change (∫ y in Icc 0 L, g (y+c.2)) = ∫ y in Icc 0 L, g y
  exact periodic_Icc_integral_translate L hL g (hf (x+c.1)) c.2

/-- The nonlocal tangent moment translates with its two input fields. -/
theorem tangentMomentDirection_add_shift {Lx Ly : ℝ} (hL : 0 ≤ Ly) (k u : ℝ × ℝ → ℝ)
    (hk : PeriodicXY k Lx Ly) (hu : PeriodicXY u Lx Ly) (c : ℝ × ℝ) (x : ℝ) :
    tangentMomentDirection Ly (fun z => k (z+c)) (fun z => u (z+c)) x =
      tangentMomentDirection Ly k u (x+c.1) :=
  marginal_add_shift hL (fun z => k z * u z) (hk.mul hu).2 c x

/-- Translating a diagonal profile amounts to translating each coefficient
and the state by the same physical vector. -/
theorem tangentDiagonalProfile_add_shift {Lx Ly : ℝ} (hL : 0 ≤ Ly) (A p k u : ℝ × ℝ → ℝ)
    (hk : PeriodicXY k Lx Ly) (hu : PeriodicXY u Lx Ly) (c z : ℝ × ℝ) :
    tangentDiagonalProfile Ly (fun w => A (w+c)) (fun w => p (w+c))
      (fun w => k (w+c)) (fun w => u (w+c)) z =
      tangentDiagonalProfile Ly A p k u (z+c) := by
  unfold tangentDiagonalProfile
  rw [tangentMomentDirection_add_shift hL k u hk hu c z.1]
  rfl

/-- The corresponding translation identity for the crossed profile
preserves the factor one half in the nonlocal term. -/
theorem tangentCrossedProfile_add_shift {Lx Ly : ℝ} (hL : 0 ≤ Ly) (A p k u : ℝ × ℝ → ℝ)
    (hk : PeriodicXY k Lx Ly) (hu : PeriodicXY u Lx Ly) (c z : ℝ × ℝ) :
    tangentCrossedProfile Ly (fun w => A (w+c)) (fun w => p (w+c))
      (fun w => k (w+c)) (fun w => u (w+c)) z =
      tangentCrossedProfile Ly A p k u (z+c) := by
  unfold tangentCrossedProfile
  rw [tangentMomentDirection_add_shift hL k u hk hu c z.1]
  rfl

/-- Normalizing a conditional moment on full periodic fibres commutes
with joint translation of the density and factor variance. -/
theorem classicalConditionalMoment_add_shift {Lx Ly : ℝ} (hL : 0 ≤ Ly)
    (p v : ℝ × ℝ → ℝ) (hp : PeriodicXY p Lx Ly) (hv : PeriodicXY v Lx Ly)
    (c : ℝ × ℝ) (x : ℝ) :
    classicalConditionalMoment Ly (fun z => p (z+c)) (fun z => v (z+c)) x =
      classicalConditionalMoment Ly p v (x+c.1) := by
  unfold classicalConditionalMoment
  rw [marginal_add_shift hL p hp.2 c x]
  congr 1
  exact marginal_add_shift hL (fun z => v z * p z) (hv.mul hp).2 c x

/-- The conditional-moment kernel is carried to the shifted physical fibre. -/
theorem tangentMomentKernel_add_shift {Lx Ly : ℝ} (hL : 0 ≤ Ly)
    (p v : ℝ × ℝ → ℝ) (hp : PeriodicXY p Lx Ly) (hv : PeriodicXY v Lx Ly)
    (c z : ℝ × ℝ) :
    tangentMomentKernel Ly (fun w => p (w+c)) (fun w => v (w+c)) z =
      tangentMomentKernel Ly p v (z+c) := by
  unfold tangentMomentKernel
  rw [marginal_add_shift hL p hp.2 c z.1, classicalConditionalMoment_add_shift hL p v hp hv c z.1]
  rfl

/-- The differentiated horizontal current is covariant under spatial
translation of the physical coefficients and perturbation field. -/
theorem tangentHorizontalCurrent_add_shift {Lx Ly : ℝ} (hL : 0 ≤ Ly) (a C p k u : ℝ × ℝ → ℝ)
    (hk : PeriodicXY k Lx Ly) (hu : PeriodicXY u Lx Ly) (c z : ℝ × ℝ) :
    let shift := fun (f : ℝ × ℝ → ℝ) w => f (w+c)
    let X := fun a C p k u w =>
      (partialX (tangentDiagonalProfile Ly a p k u) w + tangentDiagonalProfile Ly a p k u w)/2 +
        partialY (tangentCrossedProfile Ly C p k u) w
    X (shift a) (shift C) (shift p) (shift k) (shift u) z = X a C p k u (z+c) := by
  intro shift X
  have ht : tangentDiagonalProfile Ly (shift a) (shift p) (shift k) (shift u) =
      shift (tangentDiagonalProfile Ly a p k u) :=
    funext (tangentDiagonalProfile_add_shift hL a p k u hk hu c)
  have hs : tangentCrossedProfile Ly (shift C) (shift p) (shift k) (shift u) =
      shift (tangentCrossedProfile Ly C p k u) :=
    funext (tangentCrossedProfile_add_shift hL C p k u hk hu c)
  have hX (f : ℝ × ℝ → ℝ) : partialX (shift f) = shift (partialX f) := by
    simpa only [shift,sub_neg_eq_add] using partialX_translate f (-c)
  have hY (f : ℝ × ℝ → ℝ) : partialY (shift f) = shift (partialY f) := by
    simpa only [shift,sub_neg_eq_add] using partialY_translate f (-c)
  dsimp only [X]
  rw [ht,hs,hX,hY]

end DufetelleMath.MathematicalFinance

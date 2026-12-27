/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedPureSource
import DufetelleMath.MathematicalFinance.CIRPriceCovarianceSource

/-! Homogeneous estimates for the scalar and state-dependent sources of the paired inverse. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

private theorem max_linear_pair_le (f : ℝ → ℝ → ℝ → ℝ) (a b c d : ℝ)
    (hf : ∀ z p x, 0 ≤ z → 0 ≤ p → 0 ≤ x →
      f z p x = max (a*z+b*p) (c*z+d*p)*x)
    {z p x : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (hx : 0 ≤ x) :
    f z p x ≤ (|f 1 0 1| + |f 0 1 1|) * max z p * x := by
  rw [hf z p x hz hp hx,hf 1 0 1 zero_le_one le_rfl zero_le_one,
    hf 0 1 1 le_rfl zero_le_one zero_le_one]
  simp only [mul_zero,mul_one,zero_add,add_zero]
  rw [add_mul _ _ (max z p)]
  have h (u v : ℝ) (hu : u ≤ max a c) (hv : v ≤ max b d) :
      u*z+v*p ≤ |max a c| * max z p + |max b d| * max z p :=
    add_le_add (mul_le_mul (hu.trans (le_abs_self _)) (le_max_left _ _) hz (abs_nonneg _))
      (mul_le_mul (hv.trans (le_abs_self _)) (le_max_right _ _) hp (abs_nonneg _))
  exact mul_le_mul_of_nonneg_right (max_le
    (h _ _ (le_max_left _ _) (le_max_left _ _)) (h _ _ (le_max_right _ _) (le_max_right _ _))) hx

private theorem fibreBudget_mul (n : ℕ) (D A B z : ℝ) :
    cirFirstOrderFibreBudget n D A (B*z) = cirFirstOrderFibreBudget n D A B * z := by
  simp only [cirFirstOrderFibreBudget,add_mul,mul_assoc]

variable {ν rate : ℝ}

/-- The sum of the two unit scalar bounds works at every center and duration. -/
noncomputable def cirPairedPureSourceBudget (hν : 1 < ν) (hr : 0 < rate) (n : ℕ) (a Q C : ℝ) :=
  |cirPairedPureSourceBound hν hr n a Q C 1 0| + |cirPairedPureSourceBound hν hr n a Q C 0 1|

theorem cirPairedPureSourceBudget_nonneg (hν : 1 < ν) (hr : 0 < rate) (n : ℕ) (a Q C : ℝ) :
    0 ≤ cirPairedPureSourceBudget hν hr n a Q C :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Homogeneous linear bound for the source independent of the state. -/
theorem cirPairedPureSourceBound_le (hν : 1 < ν) (hr : 0 < rate) (n : ℕ)
    (a Q C : ℝ) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) :
    cirPairedPureSourceBound hν hr n a Q C z p ≤ cirPairedPureSourceBudget hν hr n a Q C * max z p := by
  let D := |a| * (1+Q)
  let A := C + (2 : ℝ)^(n+1)*(C*Q)
  let b₀ := ‖cirSquareRootGammaFibre hν hr false‖
  let b₁ := ‖cirSquareRootGammaFibre hν hr true‖
  have H := max_linear_pair_le (fun z p x => cirPairedPureSourceBound hν hr n a Q C z p * x)
    (cirFirstOrderFibreBudget (n+1) |a| D b₀) (cirFirstOrderFibreBudget (n+1) C A b₀)
    (cirFirstOrderFibreBudget n |a| D b₁) (cirFirstOrderFibreBudget n C A b₁)
    (fun z p x _ _ _ => by
      simp only [cirPairedPureSourceBound,fibreBudget_mul,D,A,b₀,b₁]) hz hp zero_le_one
  simpa only [cirPairedPureSourceBudget,mul_one] using H

private theorem lightProduct_mul (n : ℕ) (B E : ℝ) {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) :
    cirLightFibreProductBound n (B*z) (E*x) x = cirLightFibreProductBound n B E 1 * z * x := by
  unfold cirLightFibreProductBound
  rw [mul_assoc _ z x,mul_assoc _ _ (z*x),max_mul_of_nonneg _ _ (mul_nonneg hz hx)]
  congr 2 <;> ring

private theorem heavyProduct_mul (n : ℕ) (B E : ℝ) {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) :
    cirHeavyFibreProductBound n (B*z) (E*x) = cirHeavyFibreProductBound n B E * z * x := by
  unfold cirHeavyFibreProductBound
  rw [mul_assoc _ z x,mul_assoc _ _ (z*x),max_mul_of_nonneg _ _ (mul_nonneg hz hx)]
  congr 2 <;> ring

private theorem lightSource_mul (ν rate : ℝ) (n : ℕ) (D A : ℝ)
    {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) :
    cirLightPhysicalSourceBound ν rate n D A z x =
      cirLightPhysicalSourceBound ν rate n D A 1 1 * z * x := by
  unfold cirLightPhysicalSourceBound cirFirstOrderSourceBound
  rw [lightProduct_mul _ _ _ hz hx,mul_one,mul_one]
  simp only [← mul_assoc,fibreBudget_mul]

private theorem heavySource_mul (ν rate : ℝ) (n : ℕ) (D A : ℝ)
    {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) :
    cirHeavyPhysicalSourceBound ν rate n D A z x =
      cirHeavyPhysicalSourceBound ν rate n D A 1 1 * z * x := by
  unfold cirHeavyPhysicalSourceBound cirFirstOrderSourceBound
  rw [heavyProduct_mul _ _ _ hz hx,mul_one,mul_one]
  simp only [← mul_assoc,fibreBudget_mul]

/-- The state-dependent budget uses unit state norm and the same two scalar inputs. -/
noncomputable def cirPairedPhysicalSourceBudget (ν rate : ℝ) (n : ℕ) (a Q C : ℝ) :=
  |cirPairedPhysicalSourceBound ν rate n a Q C 1 0 1| + |cirPairedPhysicalSourceBound ν rate n a Q C 0 1 1|

theorem cirPairedPhysicalSourceBudget_nonneg (ν rate : ℝ) (n : ℕ) (a Q C : ℝ) :
    0 ≤ cirPairedPhysicalSourceBudget ν rate n a Q C :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Homogeneous bilinear bound in the scalar-pair norm and the energy norm. -/
theorem cirPairedPhysicalSourceBound_le (ν rate : ℝ) (n : ℕ)
    (a Q C : ℝ) {z p x : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (hx : 0 ≤ x) :
    cirPairedPhysicalSourceBound ν rate n a Q C z p x ≤
      cirPairedPhysicalSourceBudget ν rate n a Q C * max z p * x := by
  let D := |a| * (1+Q)
  let A := C + (2 : ℝ)^(n+1)*(C*Q)
  refine max_linear_pair_le (cirPairedPhysicalSourceBound ν rate n a Q C)
    (cirLightPhysicalSourceBound ν rate n |a| D 1 1) (cirLightPhysicalSourceBound ν rate n C A 1 1)
    (cirHeavyPhysicalSourceBound ν rate n |a| D 1 1) (cirHeavyPhysicalSourceBound ν rate n C A 1 1)
    ?_ hz hp hx
  intro u v w hu hv hw
  dsimp only [cirPairedPhysicalSourceBound,D,A]
  rw [lightSource_mul _ _ _ _ _ hu hw,lightSource_mul _ _ _ _ _ hv hw,
    heavySource_mul _ _ _ _ _ hu hw,heavySource_mul _ _ _ _ _ hv hw,
    ← add_mul,← add_mul,← max_mul_of_nonneg _ _ hw]

end DufetelleMath.MathematicalFinance

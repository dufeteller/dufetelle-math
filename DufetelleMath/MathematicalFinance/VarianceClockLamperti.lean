/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LampertiWindow
import Mathlib.Topology.Order.IntermediateValue

/-! Global Lamperti coordinate for a bounded positive spatial profile. -/

open Function Set Filter
open scoped Interval Topology ContDiff

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

theorem hasDerivAt_varianceClockLamperti {h : ℝ → ℝ} (hc : Continuous h)
    (hp : ∀ x, 0 < h x) (x : ℝ) :
    HasDerivAt (lampertiWindowCoordinate (fun z => (h z)^2-1)) (h x)⁻¹ x := by
  have hF := hasDerivAt_lampertiWindowCoordinate (fun z => (h z)^2-1)
    ((hc.pow 2).sub continuous_const)
    (fun z => show 0 < 1+((h z)^2-1) by rw [add_sub_cancel]; exact pow_pos (hp z) _) x
  have hEq : (1+((h x)^2-1))^(-1/2:ℝ) = (h x)⁻¹ := by
    rw [add_sub_cancel,show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg (sq_nonneg _),
      ← Real.sqrt_eq_rpow,Real.sqrt_sq (hp x).le]
  rwa [hEq] at hF

/-- The global coordinate gives the drift `-Y * (h + h') / 2`
for the variance-clock log generator. -/
theorem varianceClockLamperti_generator {h h' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt h (h' x) x) (hp : ∀ x, 0 < h x) (x Y : ℝ) :
    let F := lampertiWindowCoordinate (fun z => (h z)^2-1)
    Y*(h x)^2/2*(deriv (deriv F) x-deriv F x) = -Y*(h x+h' x)/2 := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hDer (z : ℝ) : HasDerivAt (fun v => (h v)^2-1) (2*h z*h' z) z := by
    convert ((hd z).pow 2).sub_const 1 using 1
    ring
  have he := lampertiWindowCoordinate_generator (fun z => (h z)^2-1) (fun z => 2*h z*h' z)
    ((hc.pow 2).sub continuous_const) hDer
    (fun z => show 0 < 1+((h z)^2-1) by rw [add_sub_cancel]; exact pow_pos (hp z) _) x Y
  rw [add_sub_cancel,Real.sqrt_sq (hp x).le] at he
  have he₁ : Y*((1-h x)/2-2*h x*h' x/(4*h x)) = Y/2-Y*(h x+h' x)/2 := by
    field_simp [(hp x).ne']
    ring
  rw [he₁] at he
  dsimp only
  linarith only [he]

/-- A positive bounded profile has a global Lamperti inverse, with
Lipschitz constant given by the upper bound on the physical profile. -/
theorem exists_varianceClockLamperti_orderIso {h : ℝ → ℝ} (hc : Continuous h)
    (hp : ∀ x, 0 < h x) {upper : ℝ} (hU : ∀ x, h x ≤ upper) :
    ∃ F : ℝ ≃o ℝ, (F : ℝ → ℝ) = lampertiWindowCoordinate (fun z => (h z)^2-1) ∧
      ∀ x y : ℝ, |F.symm x-F.symm y| ≤ upper*|x-y| := by
  let f := fun z => (h z)^2-1
  let F := lampertiWindowCoordinate f
  have hUp : 0 < upper := (hp 0).trans_le (hU 0)
  have hPos (z : ℝ) : 0 < 1+f z := by dsimp only [f]; rw [add_sub_cancel]; exact pow_pos (hp z) _
  have hF₀ : F 0 = 0 := by simp [F,lampertiWindowCoordinate]
  have hDer (x : ℝ) : HasDerivAt F (h x)⁻¹ x := hasDerivAt_varianceClockLamperti hc hp x
  have hFC : Continuous F := continuous_iff_continuousAt.mpr fun x => (hDer x).continuousAt
  have hMono : StrictMono F := strictMono_of_hasDerivAt_pos hDer (fun x => inv_pos.mpr (hp x))
  have hInc (x y : ℝ) : |x-y| ≤ upper*|F x-F y| := by
    obtain ⟨z,hz⟩ := exists_lampertiWindow_increment_factor f
      ((hc.pow 2).sub continuous_const) hPos y x
    change x-y = Real.sqrt (1+((h z)^2-1))*(F x-F y) at hz
    rw [add_sub_cancel,Real.sqrt_sq (hp z).le] at hz
    rw [hz,abs_mul,abs_of_pos (hp z)]
    exact mul_le_mul_of_nonneg_right (hU z) (abs_nonneg _)
  have hSurj : Surjective F := by
    intro z
    let x := upper*(|z|+1)
    have hx : 0 < x := mul_pos hUp (by positivity)
    have hLo := hMono (show -x < 0 by linarith only [hx])
    have hHi := hMono hx
    have hLeft := hInc (-x) 0
    have hRight := hInc x 0
    rw [hF₀] at hLo hHi
    rw [hF₀,sub_zero,sub_zero,abs_neg,abs_of_pos hx,abs_of_neg hLo] at hLeft
    rw [hF₀,sub_zero,sub_zero,abs_of_pos hx,abs_of_pos hHi] at hRight
    have h₁ : |z|+1 ≤ -F (-x) := le_of_mul_le_mul_left hLeft hUp
    have h₂ : |z|+1 ≤ F x := le_of_mul_le_mul_left hRight hUp
    have hz : z ∈ Icc (F (-x)) (F x) := ⟨by linarith only [h₁,neg_abs_le z],
      by linarith only [h₂,le_abs_self z]⟩
    obtain ⟨y,_,hy⟩ := intermediate_value_Icc (show -x ≤ x by linarith only [hx]) hFC.continuousOn hz
    exact ⟨y,hy⟩
  let A := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono F hMono) hSurj
  refine ⟨A,rfl,fun x y => ?_⟩
  have h := hInc (A.symm x) (A.symm y)
  change |A.symm x-A.symm y| ≤ upper*|A (A.symm x)-A (A.symm y)| at h
  simpa only [A.apply_symm_apply] using h

/-- The condition on the first two profile derivatives makes the
transformed drift coefficient monotone in the Lamperti coordinate. -/
theorem varianceClockLamperti_drift_monotone (F : ℝ ≃o ℝ) {h h' h'' : ℝ → ℝ}
    (hD : ∀ x, HasDerivAt h (h' x) x) (hD' : ∀ x, HasDerivAt h' (h'' x) x)
    (hSign : ∀ x, 0 ≤ h' x+h'' x) :
    Monotone (fun z => (h (F.symm z)+h' (F.symm z))/2) := by
  have hM : Monotone (fun x : ℝ => (h x+h' x)/2) :=
    monotone_of_hasDerivAt_nonneg (fun x => ((hD x).add (hD' x)).div_const 2)
      (fun x => div_nonneg (hSign x) (by norm_num))
  exact hM.comp F.symm.monotone

/-- The global inverse Lamperti coordinate has first derivative
equal to the physical profile at the inverse image. -/
theorem hasDerivAt_varianceClockLamperti_inverse {h : ℝ → ℝ} (hc : Continuous h)
    (hp : ∀ x, 0 < h x) (F : ℝ ≃o ℝ)
    (hF : (F : ℝ → ℝ) = lampertiWindowCoordinate (fun z => (h z)^2-1)) (z : ℝ) :
    HasDerivAt F.symm (h (F.symm z)) z := by
  have hDF : HasDerivAt (F : ℝ → ℝ) (h (F.symm z))⁻¹ (F.symm z) := by
    rw [hF]
    exact hasDerivAt_varianceClockLamperti hc hp (F.symm z)
  simpa only [inv_inv] using hDF.of_local_left_inverse F.symm.continuous.continuousAt
    (inv_ne_zero (hp _).ne') (Eventually.of_forall F.apply_symm_apply)

/-- The second inverse-coordinate derivative is the product of
the physical profile and its derivative at the inverse image. -/
theorem hasDerivAt_deriv_varianceClockLamperti_inverse {h h' : ℝ → ℝ}
    (hD : ∀ x, HasDerivAt h (h' x) x) (hp : ∀ x, 0 < h x) (F : ℝ ≃o ℝ)
    (hF : (F : ℝ → ℝ) = lampertiWindowCoordinate (fun z => (h z)^2-1)) (z : ℝ) :
    HasDerivAt (deriv (F.symm : ℝ → ℝ)) (h' (F.symm z)*h (F.symm z)) z := by
  have hC : Continuous h := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  have hInv (y : ℝ) := hasDerivAt_varianceClockLamperti_inverse hC hp F hF y
  rw [show deriv (F.symm : ℝ → ℝ) = fun y => h (F.symm y) from funext (fun y => (hInv y).deriv)]
  exact (hD (F.symm z)).comp z (hInv z)

/-- In the inverse Itô formula, the two drift terms cancel the
physical first-profile derivative and leave the log-spot drift. -/
theorem varianceClockLamperti_inverse_drift {h h' : ℝ → ℝ}
    (hD : ∀ x, HasDerivAt h (h' x) x) (hp : ∀ x, 0 < h x) (F : ℝ ≃o ℝ)
    (hF : (F : ℝ → ℝ) = lampertiWindowCoordinate (fun z => (h z)^2-1)) (z Y : ℝ) :
    let G : ℝ → ℝ := F.symm
    (-Y)*((h (G z)+h' (G z))/2)*deriv G z + Y*deriv (deriv G) z/2 = (-Y)*(h (G z))^2/2 := by
  have hC : Continuous h := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  dsimp only
  rw [(hasDerivAt_varianceClockLamperti_inverse hC hp F hF z).deriv,
    (hasDerivAt_deriv_varianceClockLamperti_inverse hD hp F hF z).deriv]
  ring

/-- A smooth bounded physical profile with the dissipativity sign
gives the exact continuous, nonnegative derivative of the transformed
drift and uniform bounds for that drift. -/
theorem varianceClockLamperti_drift_profile {h h' h'' : ℝ → ℝ}
    (hD : ∀ x, HasDerivAt h (h' x) x) (hD' : ∀ x, HasDerivAt h' (h'' x) x)
    (hC'' : Continuous h'') (hp : ∀ x, 0 < h x) (F : ℝ ≃o ℝ)
    (hF : (F : ℝ → ℝ) = lampertiWindowCoordinate (fun z => (h z)^2-1))
    (hSign : ∀ x, 0 ≤ h' x+h'' x)
    {upper L B : ℝ} (hUpper : ∀ x, h x ≤ upper)
    (hL : ∀ x, |h' x+h'' x| ≤ L) (hB : ∀ x, |h x+h' x| ≤ B) :
    let a := fun z => (h (F.symm z)+h' (F.symm z))/2
    let a' := fun z => ((h' (F.symm z)+h'' (F.symm z))/2)*h (F.symm z)
    (∀ z, HasDerivAt a (a' z) z) ∧ Continuous a' ∧ (∀ z, 0 ≤ a' z) ∧
      (∀ x y, |a x-a y| ≤ (L*upper/2)*|x-y|) ∧ (∀ z, |a z| ≤ B/2) := by
  intro a a'
  have hC : Continuous h := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  have hC' : Continuous h' := continuous_iff_continuousAt.mpr (fun x => (hD' x).continuousAt)
  have hDer (z : ℝ) : HasDerivAt a (a' z) z :=
    (((hD _).add (hD' _)).div_const 2).comp z
      (hasDerivAt_varianceClockLamperti_inverse hC hp F hF z)
  have ha₀ (z : ℝ) : 0 ≤ a' z := mul_nonneg (div_nonneg (hSign _) (by norm_num)) (hp _).le
  have hDerBound (z : ℝ) : |a' z| ≤ L*upper/2 := by
    dsimp only [a']
    rw [abs_mul,abs_of_pos (hp _),abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hProd := mul_le_mul (hL (F.symm z)) (hUpper (F.symm z)) (hp _).le
      ((abs_nonneg (h' 0+h'' 0)).trans (hL 0))
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hProd (by norm_num)
  refine ⟨hDer, (((hC'.add hC'').div_const 2).mul hC).comp F.symm.continuous, ha₀, ?_, ?_⟩
  · intro x y
    have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hDer z).differentiableAt)
      (fun z _ => by rw [(hDer z).deriv,Real.norm_eq_abs]; exact hDerBound z)
      (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs] using h
  · intro z
    dsimp only [a]
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hB _) (by norm_num)

/-- Two continuous derivatives of the physical profile give three
continuous derivatives of the inverse Lamperti coordinate. -/
theorem contDiff_varianceClockLamperti_inverse {h h' h'' : ℝ → ℝ}
    (hD : ∀ x, HasDerivAt h (h' x) x) (hD' : ∀ x, HasDerivAt h' (h'' x) x)
    (hC'' : Continuous h'') (hp : ∀ x, 0 < h x) (F : ℝ ≃o ℝ)
    (hF : (F : ℝ → ℝ) = lampertiWindowCoordinate (fun z => (h z)^2-1)) :
    ContDiff ℝ 3 (F.symm : ℝ → ℝ) := by
  have hC : Continuous h := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  have hC' : Continuous h' := continuous_iff_continuousAt.mpr (fun x => (hD' x).continuousAt)
  have h1 := hasDerivAt_varianceClockLamperti_inverse hC hp F hF
  have h2 := hasDerivAt_deriv_varianceClockLamperti_inverse hD hp F hF
  let g := fun z => (h'' (F.symm z)*h (F.symm z)+h' (F.symm z)*h' (F.symm z))*h (F.symm z)
  have h3 (z : ℝ) : HasDerivAt (deriv (deriv (F.symm : ℝ → ℝ))) (g z) z := by
    rw [show deriv (deriv (F.symm : ℝ → ℝ)) = fun y => h' (F.symm y)*h (F.symm y) from
      funext (fun y => (h2 y).deriv)]
    exact ((hD' _).mul (hD _)).comp z (h1 z)
  have hg : Continuous g := (((hC''.mul hC).add (hC'.mul hC')).mul hC).comp F.symm.continuous
  change ContDiff ℝ (2+1) (F.symm : ℝ → ℝ)
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun z => (h1 z).differentiableAt,by norm_num,?_⟩
  change ContDiff ℝ (1+1) (deriv (F.symm : ℝ → ℝ))
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun z => (h2 z).differentiableAt,by norm_num,?_⟩
  exact contDiff_one_iff_deriv.mpr ⟨fun z => (h3 z).differentiableAt, by
    rwa [show deriv (deriv (deriv (F.symm : ℝ → ℝ))) = g from funext (fun z => (h3 z).deriv)]⟩

/-- Four derivatives of the physical profile give the three derivatives
of the transformed drift used by the mixed Gaussian density score. -/
theorem contDiff_varianceClockLamperti_drift_C3
    {h : ℝ → ℝ} (hh : ContDiff ℝ 4 h) (hp : ∀ x, 0 < h x) (F : ℝ ≃o ℝ)
    (hF : (F : ℝ → ℝ) = lampertiWindowCoordinate (fun z => (h z)^2-1)) :
    ContDiff ℝ 3 (fun z => (h (F.symm z)+deriv h (F.symm z))/2) := by
  have h₁ : ContDiff ℝ 3 (deriv h) := (show ContDiff ℝ (3+1) h from hh).deriv'
  have h₂ : ContDiff ℝ 2 (deriv (deriv h)) := (show ContDiff ℝ (2+1) (deriv h) from h₁).deriv'
  have hD (x : ℝ) := ((hh.differentiable (by norm_num)) x).hasDerivAt
  have hD' (x : ℝ) := ((h₁.differentiable (by norm_num)) x).hasDerivAt
  have hInv := contDiff_varianceClockLamperti_inverse hD hD' h₂.continuous hp F hF
  exact ((((hh.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4)).add h₁).div_const 2).comp hInv)

end DufetelleMath.MathematicalFinance

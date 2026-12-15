import DufetelleMath.MathematicalFinance.LampertiWindow
import Mathlib.Topology.Order.IntermediateValue

/-! Global Lamperti coordinate for a bounded positive spatial profile. -/

open Function Set
open scoped Interval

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

end DufetelleMath.MathematicalFinance

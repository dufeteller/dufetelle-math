import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Uniform terminal density estimates for a finite Lamperti window. -/

open Set
open scoped NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem abs_exp_sub_one_le_on_interval {H u : ℝ} (hu : |u| ≤ H) :
    |Real.exp u-1| ≤ Real.exp H*|u| := by
  have hH : 0 ≤ H := (abs_nonneg _).trans hu
  have hLip : LipschitzOnWith ⟨Real.exp H, Real.exp_nonneg _⟩ Real.exp (Icc (-H) H) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    intro t ht
    exact_mod_cast (show ‖Real.exp t‖ ≤ Real.exp H by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr ht.2)
  have h := hLip.dist_le_mul u (abs_le.mp hu) 0 ⟨neg_nonpos.mpr hH,hH⟩
  change dist (Real.exp u) (Real.exp 0) ≤ Real.exp H*dist u 0 at h
  simpa only [Real.dist_eq,Real.exp_zero,sub_zero] using h

/-- With a stopped occupied clock, the inverse flow Jacobian and its
increment from one satisfy deterministic Lamperti bounds. -/
theorem lamperti_inverseJacobian_bounds
    {lower upper L H occ J a b delta : ℝ}
    (hl : 0 < lower) (ha₀ : lower ≤ a) (ha₁ : a ≤ upper) (hb : lower ≤ b)
    (hH : 0 ≤ H) (hStop : occ ≤ 1)
    (hJ : |J| ≤ H*occ) (hChange : |a-b| ≤ L*delta) :
    let D := a/b*Real.exp (-J)
    0 < D ∧ D ≤ upper/lower*Real.exp H ∧
      |D-1| ≤ Real.exp H*(L*delta/lower+H*occ) := by
  intro D
  have ha : 0 < a := hl.trans_le ha₀
  have hb₀ : 0 < b := hl.trans_le hb
  have hUpper : 0 < upper := ha.trans_le ha₁
  have hJu : |J| ≤ H := hJ.trans (mul_le_of_le_one_right hH hStop)
  have hExp : Real.exp (-J) ≤ Real.exp H :=
    Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hJu).1])
  have hD : D ≤ upper/lower*Real.exp H := mul_le_mul
    (div_le_div₀ hUpper.le ha₁ hl hb) hExp (Real.exp_nonneg _) (by positivity)
  refine ⟨by dsimp only [D]; positivity,hD,?_⟩
  have he : D-1 = ((a-b)/b)*Real.exp (-J)+(Real.exp (-J)-1) := by
    dsimp only [D]
    field_simp [hb₀.ne']
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_div,abs_of_pos hb₀,abs_of_nonneg (Real.exp_nonneg _)]
  have hDiv : |a-b|/b ≤ L*delta/lower :=
    div_le_div₀ ((abs_nonneg _).trans hChange) hChange hl hb
  have hError : |Real.exp (-J)-1| ≤ Real.exp H*(H*occ) := by
    refine (abs_exp_sub_one_le_on_interval (H := H) (u := -J) ?_).trans ?_
    · simpa only [abs_neg] using hJu
    · simpa only [abs_neg] using mul_le_mul_of_nonneg_left hJ (Real.exp_nonneg _)
  refine (add_le_add
    (mul_le_mul hDiv hExp (Real.exp_nonneg _) (div_nonneg ((abs_nonneg _).trans hChange) hl.le))
    hError).trans_eq ?_
  ring

/-- For transported density `p(x)D`, a displacement budget and the
Jacobian estimate give the uniform finite-amplitude density modulus. -/
theorem abs_lamperti_transported_density_sub_le
    {pX pZ D lower upper L H N occ dist drift R : ℝ}
    (hl : 0 < lower) (hLU : 0 ≤ upper) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hOcc : 0 ≤ occ) (hDist : 0 ≤ dist) (hDrift : 0 ≤ drift) (hR : 0 ≤ R)
    (hD₀ : 0 ≤ D) (hD : D ≤ upper/lower*Real.exp H)
    (hJ : |D-1| ≤ Real.exp H*(L*dist/lower+H*occ))
    (hP : |pZ| ≤ R) (hLip : |pX-pZ| ≤ R*dist)
    (hMove : dist ≤ upper*(|N|+drift*occ)) :
    |pX*D-pZ| ≤
      ((1+drift)*upper*(upper/lower*Real.exp H+Real.exp H*L/lower)+
        Real.exp H*H)*R*(|N|+occ) := by
  have he : pX*D-pZ = (pX-pZ)*D+pZ*(D-1) := by ring
  have hDelta : dist ≤ (1+drift)*upper*(|N|+occ) := by
    refine hMove.trans ?_
    nlinarith only [mul_nonneg hLU hOcc, mul_nonneg hLU (mul_nonneg hDrift (abs_nonneg N))]
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hD₀]
  have hTwo := add_le_add
    (mul_le_mul hLip hD hD₀ (mul_nonneg hR hDist))
    (mul_le_mul hP hJ (abs_nonneg _) hR)
  refine hTwo.trans ?_
  have hUse := add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDelta hR)
      (show 0 ≤ upper/lower*Real.exp H by positivity))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDelta hL) hl.le) (H*occ))
        (Real.exp_nonneg H)) hR)
  refine hUse.trans ?_
  let scale := Real.exp H*H*R
  have hTime := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg N) : occ ≤ |N|+occ)
    (show 0 ≤ scale by dsimp only [scale]; positivity)
  calc
    _ = ((1+drift)*upper*(upper/lower*Real.exp H+Real.exp H*L/lower))*R*(|N|+occ)+scale*occ := by
      dsimp only [scale]
      ring
    _ ≤ ((1+drift)*upper*(upper/lower*Real.exp H+Real.exp H*L/lower))*R*(|N|+occ)+
        scale*(|N|+occ) := add_le_add_right hTime _
    _ = _ := by dsimp only [scale]; ring

end DufetelleMath.MathematicalFinance

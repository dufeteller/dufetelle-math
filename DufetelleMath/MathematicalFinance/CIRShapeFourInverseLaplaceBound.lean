/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-! A sharp inverse-moment bound from the affine CIR transform at shape four. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- The noncentral affine transform of a shape-four CIR marginal. -/
noncomputable def cirShapeFourLaplace (c m z : ℝ) : ℝ :=
  Real.exp (-m*(z/(1+c*z)))/(1+c*z)^4

/-- The inverse moment is bounded by the reciprocal of the noncentral
mass plus twice the scale. The fractional Laplace coordinate absorbs two
powers of the CIR denominator. -/
theorem lintegral_cirShapeFourLaplace_le {c m : ℝ} (hc : 0 ≤ c)
    (hK : 0 < m+2*c) :
    (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (cirShapeFourLaplace c m z)) ≤ ENNReal.ofReal (m+2*c)⁻¹ := by
  let K := m+2*c
  let v (z : ℝ) := z/(1+c*z)
  let G (z : ℝ) := (1-Real.exp (-K*v z))/K
  let g (z : ℝ) := Real.exp (-K*v z)/(1+c*z)^2
  have hDen (z : ℝ) (hz : 0 ≤ z) : 0 < 1+c*z := by positivity
  have hSub (z : ℝ) (hz : 0 ≤ z) : (1+c*z)⁻¹ = 1-c*v z := by dsimp only [v]; field_simp [(hDen z hz).ne']; ring
  have hDom (z : ℝ) (hz : 0 ≤ z) : cirShapeFourLaplace c m z ≤ g z := by
    have h₁ : (1+c*z)⁻¹ ≤ Real.exp (-(c*v z)) := by
      rw [hSub z hz]
      linarith only [Real.add_one_le_exp (-(c*v z))]
    have h₂ := pow_le_pow_left₀ (inv_nonneg.mpr (hDen z hz).le) h₁ 2
    rw [inv_pow,← Real.exp_nat_mul] at h₂
    calc
      _ = Real.exp (-m*v z)*((1+c*z)^2)⁻¹*((1+c*z)^2)⁻¹ := by
        dsimp only [cirShapeFourLaplace,v]
        field_simp [(hDen z hz).ne']
      _ ≤ Real.exp (-m*v z)*Real.exp ((2 : ℕ)*(-(c*v z)))*((1+c*z)^2)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg _)) (by positivity)
      _ = g z := by
        rw [← Real.exp_add,show -m*v z+((2 : ℕ) : ℝ)*(-(c*v z)) = -K*v z by
          dsimp only [K]; norm_num; ring]
        rfl
  have hDer (z : ℝ) (hz : 0 ≤ z) : HasDerivAt G (g z) z := by
    have hV : HasDerivAt v ((1+c*z)^2)⁻¹ z := by
      have hd := ((hasDerivAt_id z).const_mul c).const_add (1 : ℝ)
      have h := (hasDerivAt_id z).div hd (hDen z hz).ne'
      have hNum : 1+c*z-z*c = 1 := by ring
      have hFun : (id / fun x : ℝ => 1+c*x) = v := funext fun _ => rfl
      simpa only [hFun,id_eq,one_mul,mul_one,hNum,one_div] using h
    have h := (((hV.const_mul (-K)).exp).const_sub (1 : ℝ)).div_const K
    have he : -(Real.exp (-K*v z)*(-K*((1+c*z)^2)⁻¹))/K = g z := by
      dsimp only [g]
      have hKn : K ≠ 0 := hK.ne'
      field_simp [hKn,(hDen z hz).ne']
    simpa only [G,he] using h
  have hG₀ : G 0 = 0 := by simp [G,v]
  have hOn (n : ℕ) : (∫⁻ z in Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (g z)) ≤ ENNReal.ofReal K⁻¹ := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hdCont : ContinuousOn g (Icc 0 (n : ℝ)) := by
      have hDenC : ContinuousOn (fun z : ℝ => 1+c*z) (Icc 0 (n : ℝ)) := by fun_prop
      have hV : ContinuousOn v (Icc 0 (n : ℝ)) :=
        continuousOn_id.div hDenC (fun z hz => (hDen z hz.1).ne')
      exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hV)).div (hDenC.pow 2) (fun z hz => pow_ne_zero _ (hDen z hz.1).ne')
    have hi : IntervalIntegrable g volume 0 (n : ℝ) := hdCont.intervalIntegrable_of_Icc hn
    have hEq : (∫ z in (0 : ℝ)..(n : ℝ), g z) = G n-G 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz => ?_) hi
      rw [uIcc_of_le hn] at hz
      exact hDer z hz.1
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ _ => by dsimp only [g]; positivity),
      ← intervalIntegral.integral_of_le hn,hEq,hG₀,sub_zero]
    apply ENNReal.ofReal_le_ofReal
    rw [← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) hK.le
  have hDirected : Directed (· ⊆ ·) (fun n : ℕ => Ioc (0 : ℝ) (n : ℝ)) :=
    fun i j => ⟨max i j,Ioc_subset_Ioc_right (by exact_mod_cast le_max_left i j),
      Ioc_subset_Ioc_right (by exact_mod_cast le_max_right i j)⟩
  have hCover : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi (0 : ℝ) := by
    ext z
    constructor
    · intro hz
      obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact hn.1
    · intro hz
      obtain ⟨n,hn⟩ := exists_nat_gt z
      exact mem_iUnion.mpr ⟨n,⟨hz,hn.le⟩⟩
  calc
    _ ≤ ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (g z) := lintegral_mono_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun z hz => ENNReal.ofReal_le_ofReal (hDom z hz.le))
    _ ≤ _ := by
      rw [← hCover,setLIntegral_iUnion_of_directed _ hDirected]
      exact iSup_le hOn

end DufetelleMath.MathematicalFinance

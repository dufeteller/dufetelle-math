import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The half factor in the Taylor estimate for Lipschitz derivatives. -/

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Integrating a Lipschitz derivative along the segment yields the
sharp quadratic factor one half on the original normed spaces. -/
theorem norm_taylor_half_of_lipschitzDerivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (D : E → E →L[ℝ] F) {r H : ℝ} (hr : 0 ≤ r) (hH : 0 ≤ H)
    (hDeriv : ∀ x ∈ closedBall 0 r, HasFDerivAt f (D x) x)
    (hMod : ∀ x ∈ closedBall 0 r, ∀ y ∈ closedBall 0 r, ‖D x-D y‖ ≤ H*‖x-y‖)
    {x : E} (hx : x ∈ closedBall 0 r) :
    ‖f x-f 0-D 0 x‖ ≤ (H/2)*‖x‖^2 := by
  let F₀ := fun t : ℝ => f (t • x)-f 0-t • D 0 x
  let g := fun t : ℝ => (D (t • x)-D 0) x
  have hSeg : MapsTo (fun t : ℝ => t • x) (Icc 0 1) (closedBall 0 r) := by
    intro t ht
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (mem_closedBall_zero_iff.mp hx)
  have hDeriv₁ (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt F₀ (g t) t := by
    have hd := (hDeriv (t • x) (hSeg ht)).comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
    have hc := ((hasDerivAt_id t).smul_const (D 0 x))
    change HasDerivAt ((fun y : ℝ => f (y • x)-f 0)-(fun y : ℝ => y • D 0 x))
      ((D (t • x)) x-(D 0) x) t
    simpa only [id_eq,one_smul,Function.comp_apply] using (hd.sub_const (f 0)).sub hc
  have hLip : LipschitzOnWith ⟨H,hH⟩ D (closedBall 0 r) :=
    (lipschitzOnWith_iff_norm_sub_le).mpr hMod
  have hDC : ContinuousOn (fun t : ℝ => D (t • x)) (Icc 0 1) :=
    hLip.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hSeg
  have hG : ContinuousOn g (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (ContinuousLinearMap.apply ℝ F x).continuous.comp_continuousOn (hDC.sub continuousOn_const)
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hDeriv₁ t (by rwa [uIcc_of_le zero_le_one] at ht)) hG.intervalIntegrable
  have hEq : f x-f 0-D 0 x = ∫ t in (0:ℝ)..1, g t := by
    rw [hInt]
    simp [F₀]
  have hPt (t : ℝ) (ht : t ∈ Icc 0 1) : ‖g t‖ ≤ (H*‖x‖^2)*t := by
    have hM := mul_le_mul_of_nonneg_right (hMod (t • x) (hSeg ht) 0 (mem_closedBall_self hr))
      (norm_nonneg x)
    rw [sub_zero,norm_smul,Real.norm_of_nonneg ht.1] at hM
    exact (((D (t • x)-D 0).le_opNorm x).trans hM).trans_eq (by ring)
  rw [hEq]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  calc
    (∫ t in (0 : ℝ)..1, ‖g t‖) ≤ ∫ t in (0 : ℝ)..1, (H*‖x‖^2)*t :=
      intervalIntegral.integral_mono_on zero_le_one hG.norm.intervalIntegrable
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1) hPt
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring

end DufetelleMath.Analysis

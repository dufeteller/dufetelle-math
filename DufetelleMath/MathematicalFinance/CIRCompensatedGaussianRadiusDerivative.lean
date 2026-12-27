/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianStein
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiated Gaussian averages with a drift equal to half their variance. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- The differentiated expectation with respect to the signed standard
  deviation is the one-dimensional drift-diffusion generator times that deviation. -/
theorem cirCompensatedGaussianAverage_hasDerivAt_radius {f df ddf : ℝ → ℝ}
    (hf : ∀ z, HasDerivAt f (df z) z) (hdf : ∀ z, HasDerivAt df (ddf z) z) (hddf : Continuous ddf)
    {B D DD : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) (hD : ∀ z, ‖df z‖ ≤ D) (hDD : ∀ z, ‖ddf z‖ ≤ DD)
    (x r : ℝ) :
    HasDerivAt (fun s => ∫ z, f (x+s^2/2+s*z) ∂gaussianReal 0 1)
      (r*((∫ z, df (x+r^2/2+r*z) ∂gaussianReal 0 1)+(∫ z, ddf (x+r^2/2+r*z) ∂gaussianReal 0 1))) r := by
  let P := gaussianReal 0 1
  let zfun (s z : ℝ) := x+s^2/2+s*z
  let F (s z : ℝ) := f (zfun s z)
  let F' (s z : ℝ) := df (zfun s z)*(s+z)
  have hfc := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hdfc := continuous_iff_continuousAt.mpr fun z => (hdf z).continuousAt
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hzC (s : ℝ) : Continuous (zfun s) := by dsimp only [zfun]; fun_prop
  have hF (s : ℝ) : Integrable (F s) P :=
    (integrable_const B).mono' ((hfc.comp (hzC s)).aestronglyMeasurable)
      (ae_of_all _ (fun z => hB (zfun s z)))
  have hZi : Integrable (fun z : ℝ => z) P :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := 1) 1)
  have hNg : Integrable (fun z : ℝ => D*(|r|+1+‖z‖)) P :=
    ((integrable_const (|r|+1)).add hZi.norm).const_mul D
  have hLoc : Ioo (r-1) (r+1) ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
  have hBound (z s : ℝ) (hs : s ∈ Ioo (r-1) (r+1)) : ‖F' s z‖ ≤ D*(|r|+1+‖z‖) := by
    have hsAbs : |s| ≤ |r|+1 := by
      refine abs_le.mpr ⟨?_,?_⟩
      · linarith [hs.1,neg_abs_le r]
      · linarith [hs.2,le_abs_self r]
    have hsNorm : ‖s‖ ≤ |r|+1 := by rw [Real.norm_eq_abs]; exact hsAbs
    change ‖df (zfun s z)*(s+z)‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ D*‖s+z‖ := mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)
      _ ≤ D*(|r|+1+‖z‖) := mul_le_mul_of_nonneg_left
        ((norm_add_le s z).trans (add_le_add hsNorm le_rfl)) hD₀
  have hDI (z s : ℝ) : HasDerivAt (fun u => F u z) (F' s z) s := by
    have hZ : HasDerivAt (fun u => zfun u z) (s+z) s := by
      have h := ((((hasDerivAt_id s).pow 2).div_const 2).const_add x).add ((hasDerivAt_id s).mul_const z)
      convert h using 1
      · rfl
      · norm_num [id]
    exact (hf (zfun s z)).comp s hZ
  have hMeas : AEStronglyMeasurable (F' r) P :=
    ((hdfc.comp (hzC r)).mul (continuous_const.add continuous_id)).aestronglyMeasurable
  have hI := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hLoc
    (Eventually.of_forall (fun s => (hF s).aestronglyMeasurable)) (hF r) hMeas
    (ae_of_all _ hBound) hNg (ae_of_all _ (fun z s _ => hDI z s))
  have hDfa : Integrable (fun z => df (zfun r z)) P :=
    (integrable_const D).mono' ((hdfc.comp (hzC r)).aestronglyMeasurable) (ae_of_all _ (fun z => hD _))
  have hZD : Integrable (fun z => z*df (zfun r z)) P := by
    refine (hZi.norm.const_mul D).mono' ((continuous_id.mul (hdfc.comp (hzC r))).aestronglyMeasurable)
      (ae_of_all _ (fun z => ?_))
    rw [norm_mul,mul_comm D]
    exact mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _)
  have hStein := cirStdGaussian_integral_mul_eq_integral_derivative
    (f := fun z => df (zfun r z)) (df := fun z => r*ddf (zfun r z))
    (fun z => by
      have hz : HasDerivAt (fun y => zfun r y) r z := by
        simpa only [mul_one,id_eq,zfun] using (((hasDerivAt_id z).const_mul r).const_add (x+r^2/2))
      simpa only [Function.comp_def,mul_comm (ddf _) r] using (hdf (zfun r z)).comp z hz)
    (continuous_const.mul (hddf.comp (hzC r))) (B := D) (D := ‖r‖*DD)
    (fun z => hD _) (fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hDD _) (norm_nonneg _))
  have hExpand (z : ℝ) : F' r z = r*df (zfun r z)+z*df (zfun r z) := by dsimp only [F']; ring
  have hEq : (∫ z, F' r z ∂P) = r*((∫ z, df (zfun r z) ∂P)+(∫ z, ddf (zfun r z) ∂P)) := by
    simp_rw [hExpand]
    rw [integral_add (hDfa.const_mul r) hZD, integral_const_mul, hStein, integral_const_mul, mul_add]
  rw [hEq] at hI
  exact hI.2

end DufetelleMath.MathematicalFinance

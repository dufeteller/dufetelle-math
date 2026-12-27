/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveG0Values

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston
variable {a : LocalVariance} {P : PositiveParameters}

def PositiveInput.limitEta (F : PositiveInput a P) (w : ℝ×ℝ) : ℝ :=
  F.s (w.1,Real.exp w.2)/Real.sqrt (Real.exp w.2)

def PositiveInput.limitDrift (F : PositiveInput a P) (w : ℝ×ℝ) : ℝ :=
  F.mu (w.1,Real.exp w.2)/Real.exp w.2-F.limitEta w^2/2

theorem PositiveInput.logEta_tendsto (F : PositiveInput a P) (w : ℝ×ℝ) :
    Tendsto (fun n => F.logEta n w) atTop (𝓝 (F.limitEta w)) := by
  have hy : 0 < Real.exp w.2 := Real.exp_pos _
  have h := positive_epsilon_tendsto_zero.const_add (Real.exp w.2)
  rw [add_zero] at h
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp h
  exact tendsto_const_nhds.div hroot (Real.sqrt_pos.mpr hy).ne'

theorem PositiveInput.logDrift_tendsto (F : PositiveInput a P) (w : ℝ×ℝ) :
    Tendsto (fun n => F.logDrift n w) atTop (𝓝 (F.limitDrift w)) := by
  have h := (F.logEta_tendsto w).pow 2
  exact tendsto_const_nhds.sub (h.div_const 2)

/-- The diagonal error is O(epsilon) on every compact factor cylinder,
    uniformly in t and without continuity of mu or s in t. -/
theorem PositiveInput.local_variance_defect (F : PositiveInput a P) (n : ℕ) (R : ℝ)
    (t : ℝ) (ht : t ∈ Icc 0 a.T) (z : ℝ) (hz : -R ≤ z) :
    0 ≤ F.limitEta (t,z)^2-F.logEta n (t,z)^2 ∧
    F.limitEta (t,z)^2-F.logEta n (t,z)^2 ≤ P.sPlus^2*epsilon n/Real.exp (-R)^2 := by
  let y := Real.exp z
  let s := F.s (t,y)
  have hy : 0 < y := Real.exp_pos _
  have he := epsilon_pos n
  have hyR : Real.exp (-R) ≤ y := Real.exp_le_exp.mpr hz
  have hs := F.s_pos t ht y hy
  have hS := (F.P2_values t ht y hy).2
  have hsq : s^2 ≤ P.sPlus^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hS) (add_nonneg hs.le (hs.le.trans hS))]
  have hη : F.limitEta (t,z)^2 = s^2/y := by
    change (s/Real.sqrt y)^2 = _
    rw [div_pow,Real.sq_sqrt hy.le]
  have hηn : F.logEta n (t,z)^2 = s^2/(y+epsilon n) := positiveLogEta_sq _ _ _ hy he.le
  have hid : s^2/y-s^2/(y+epsilon n) = s^2*epsilon n/(y*(y+epsilon n)) := by
    field_simp [hy.ne',(add_pos hy he).ne'] <;> ring
  change 0 ≤ F.limitEta (t,z)^2-F.logEta n (t,z)^2 ∧ _
  rw [hη,hηn,hid]
  refine ⟨by positivity,?_⟩
  have hden : Real.exp (-R)^2 ≤ y*(y+epsilon n) := by
    calc
      _ ≤ y*y := by nlinarith only [mul_nonneg (sub_nonneg.mpr hyR) (add_nonneg (Real.exp_pos (-R)).le hy.le)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) hy.le
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq he.le) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)

theorem PositiveInput.local_drift_defect (F : PositiveInput a P) (n : ℕ) (R : ℝ)
    (t : ℝ) (ht : t ∈ Icc 0 a.T) (z : ℝ) (hz : -R ≤ z) :
    |F.logDrift n (t,z)-F.limitDrift (t,z)| ≤ P.sPlus^2*epsilon n/(2*Real.exp (-R)^2) := by
  have h := F.local_variance_defect n R t ht z hz
  have heq : F.logDrift n (t,z)-F.limitDrift (t,z) =
      (F.limitEta (t,z)^2-F.logEta n (t,z)^2)/2 := by
    unfold PositiveInput.logDrift PositiveInput.limitDrift PositiveInput.logEta positiveLogDrift
    ring
  rw [heq,abs_of_nonneg (div_nonneg h.1 (by norm_num))]
  calc
    _ ≤ (P.sPlus^2*epsilon n/Real.exp (-R)^2)/2 := div_le_div_of_nonneg_right h.2 (by norm_num)
    _ = _ := by ring

/-- All four approximations keep one joint initial law. -/
def PositiveInitialData.approximation {law : ProbabilityMeasure (ℝ×ℝ)} (I : PositiveInitialData P law) :
    InitialLogApproximation law := initial_log_approximation law I.factor_pos

theorem PositiveInitialData.clipped_inverse {law : ProbabilityMeasure (ℝ×ℝ)} (I : PositiveInitialData P law)
    (p : ℝ) (hp : 0 < p) (hν : p < P.nu) (n : ℕ) :
    Integrable (fun z : ℝ×ℝ => Real.exp (-p*z.2)) (clippedInitialLaw law n : Measure (ℝ×ℝ)) ∧
    (∫ z,Real.exp (-p*z.2) ∂(clippedInitialLaw law n : Measure (ℝ×ℝ))) ≤
      1+∫ z,z.2^(-p) ∂(law : Measure (ℝ×ℝ)) :=
  I.approximation.moments (-p) (I.inverse_moments p hp hν) n

/-- Exact G0 selection once the weak-directional bridge is supplied. This is
intermediate, not the public theorem under the primitive contract. -/
def PositiveInput.selected (F : PositiveInput a P) (law : ProbabilityMeasure (ℝ×ℝ))
    (I : PositiveInitialData P law) (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives) :
    ∀ n, SelectedG0 (F.coefficients n) a.T_pos law n :=
  selected_G0_family a F.coefficients (fun _ => a.T_pos) (fun _ => rfl) (fun _ => rfl)
    hDer law I.factor_pos I.price_integrable

end
end LSV.PositiveFactor.Scaffold

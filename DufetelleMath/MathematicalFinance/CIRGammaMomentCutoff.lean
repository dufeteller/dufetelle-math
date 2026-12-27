/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGammaEnergyCutoffs
import DufetelleMath.MathematicalFinance.CIRMovingGammaTests
import Foundations.Analysis.BochnerSquareDominatedConvergence

/-! Approximation of factor profiles by compact gamma tests. -/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
local notation "γ" => gammaMeasure ν rate

/-- The order-independent cutoff keeps an original-gamma square-integrable profile in the same pivot. -/
theorem memLp_cirGammaMomentCutoff {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (ε : ℝ) :
    MemLp (fun y => ψ y*cirCompactCutoff ε y) 2 γ := by
  have hm := (contDiff_cirLowerCutoff ε).continuous.mul
    ((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).sub (contDiff_cirLowerCutoff ε⁻¹).continuous)
  change Continuous (cirCompactCutoff ε) at hm
  refine hψ.of_le_mul (hψ.aestronglyMeasurable.mul hm.aestronglyMeasurable) (c := 1) (ae_of_all _ fun y => ?_)
  rw [norm_mul,one_mul]
  have hy : ‖cirCompactCutoff ε y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (cirCompactCutoff_range ε y).1]
    exact (cirCompactCutoff_range ε y).2
  exact mul_le_of_le_one_right (norm_nonneg _) hy

/-- Removing the compact cutoff restores the original profile in its gamma square norm. -/
theorem tendsto_cirGammaMomentCutoff {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) :
    Tendsto (fun ε : ℝ => (memLp_cirGammaMomentCutoff hψ ε).toLp (fun y => ψ y*cirCompactCutoff ε y))
      (𝓝[>] 0) (𝓝 (hψ.toLp ψ)) := by
  let P := hψ.toLp ψ
  let U (ε : ℝ) := (memLp_cirGammaMomentCutoff hψ ε).toLp (fun y => ψ y*cirCompactCutoff ε y)
  have hP : P =ᵐ[γ] ψ := hψ.coeFn_toLp
  have hI : Integrable (fun y => ‖ψ y‖^2) γ := (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ
  refine tendsto_Lp_two_of_dominated_convergence U P (fun ε y => ψ y*cirCompactCutoff ε y) _
    (fun ε => (memLp_cirGammaMomentCutoff hψ ε).coeFn_toLp.symm) hI ?_ ?_
  · apply Eventually.of_forall
    intro ε
    filter_upwards [hP] with y hy
    rw [hy,← mul_sub_one,norm_mul, mul_pow]
    have he := cirCompactCutoff_range ε y
    have hb : ‖cirCompactCutoff ε y-1‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr he.2)]; linarith only [he.1]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hb)
  · let _ : NullSingletonClass γ := by unfold gammaMeasure; infer_instance
    filter_upwards [hP,ae_nonneg_gammaMeasure ν rate,((γ).ae_ne (0 : ℝ))] with y hy hPos hne
    rw [hy]
    apply tendsto_const_nhds.congr'
    exact (eventually_cirCompactCutoff_one (lt_of_le_of_ne hPos hne.symm)).mono fun ε he => by
      change ψ y = ψ y*cirCompactCutoff ε y
      rw [he,mul_one]

end DufetelleMath.MathematicalFinance

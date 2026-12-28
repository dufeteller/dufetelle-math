/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarginalIncrement

/-! Stability of Bochner factor moments under convergence of gamma profiles. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirBochnerMomentLimitGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirBochnerMomentLimitSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) : Type)

/-- The factor-moment bound holds directly in the Bochner norm, with the
same profile constant as for spatial states. -/
theorem norm_cirBochnerFactorMoment_sub_profile_le {a b : ℝ → ℝ}
    (ha : MemLp a 2 γ) (hb : MemLp b 2 γ) (i : Fin 3) (u : Lp V 2 τ) :
    ‖(cirClosedEnergyFactorMoment hν hr j heavy ha i).compLpL 2 τ u -
      (cirClosedEnergyFactorMoment hν hr j heavy hb i).compLpL 2 τ u‖ ≤
      ‖ha.toLp a-hb.toLp b‖*‖u‖ := by
  let A := cirClosedEnergyFactorMoment hν hr j heavy ha i
  let B := cirClosedEnergyFactorMoment hν hr j heavy hb i
  let U := A.compLpL 2 τ u
  let W := B.compLpL 2 τ u
  change ‖U-W‖ ≤ _
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub U W,A.coeFn_compLpL u,B.coeFn_compLpL u] with t ht htA htB
  change ‖(U-W) t‖ ≤ _
  change U t = A (u t) at htA
  change W t = B (u t) at htB
  rw [ht,Pi.sub_apply,htA,htB,← MemLp.toLp_sub ha hb]
  exact norm_cirClosedEnergyFactorMoment_sub_profile_le hν hr j heavy ha hb i (u t)

/-- Convergence in the gamma square norm passes to the Bochner moment of a fixed state. -/
theorem tendsto_cirBochnerFactorMoment_of_profile {ι : Type*} {l : Filter ι}
    {a : ι → ℝ → ℝ} {b : ℝ → ℝ} (ha : ∀ i, MemLp (a i) 2 γ) (hb : MemLp b 2 γ)
    (h : Tendsto (fun i => (ha i).toLp (a i)) l (𝓝 (hb.toLp b))) (k : Fin 3) (u : Lp V 2 τ) :
    Tendsto (fun i => (cirClosedEnergyFactorMoment hν hr j heavy (ha i) k).compLpL 2 τ u) l
      (𝓝 ((cirClosedEnergyFactorMoment hν hr j heavy hb k).compLpL 2 τ u)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim := (tendsto_iff_norm_sub_tendsto_zero.mp h).mul_const ‖u‖
  rw [zero_mul] at hlim
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun i => norm_cirBochnerFactorMoment_sub_profile_le hν hr j heavy (ha i) hb k u) hlim

end DufetelleMath.MathematicalFinance

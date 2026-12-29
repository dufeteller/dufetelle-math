/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingBoundedFactor
import DufetelleMath.MathematicalFinance.CIRMovingFactorPairLimit

/-! The exponential reference belongs to both closed physical energy graphs. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
open scoped Topology
variable {ν rate a : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "η" => (gammaMeasure ν rate).withDensity
  (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "ν₀" => zero_lt_one.trans hν
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "H" => (Lp E 2 μe : Type)
local notation "Φ" => (fun b y : ℝ => Real.exp (b*y/2))

attribute [local instance] cirFactorMultiplierGraphGroup cirFactorMultiplierGraphSpace
variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe

include hν hr in
theorem cirReferenceTiltJet_mem (ha : a ≤ rate/4) :
    (memLp_cirReferenceTiltJet hν hr j heavy ha).toLp _ ∈ cirClosedEnergyGraph ν rate μe := by
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have hd (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b (n : ℕ) := cirClippedTilt a (δ n)
  let c (n : ℕ) (y : ℝ) := deriv (b n) y * Real.sqrt y
  have hex (n : ℕ) : ∃ u : V, u.val =ᵐ[μe] cirFactorPair (b n) (c n) :=
    exists_cirGraph_bounded_factor hν hr j heavy (b n) (cirClippedTilt_smooth a (hd n))
      (fun y => (cirClippedTilt_bounds a (hd n) y).1)
      (fun y => (cirClippedTilt_bounds a (hd n) y).2.1)
  choose u hu using hex
  have h := memLp_cirReferenceTiltJet hν hr j heavy ha
  have hlim : Tendsto (fun n => (u n).val) atTop (𝓝 (h.toLp _)) := by
    refine tendsto_cirFactorPair_Lp (f := b) (g := c)
      (F := Φ a) (G := fun y => a/2 * Φ a y * Real.sqrt y)
      (a := Φ a) (b := fun y => a/2 * Φ a y * Real.sqrt y)
      _ _ h hu h.coeFn_toLp (fun n => ae_of_all _ fun z => ?_) (fun y => ?_)
    · have hbc := (cirClippedTilt_bounds a (hd n) z.2).2.2
      unfold c
      rw [norm_mul,norm_mul (_ * _),norm_mul (a/2),Real.norm_eq_abs (a/2),
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact ⟨hbc.1,mul_le_mul_of_nonneg_right hbc.2 (norm_nonneg _)⟩
    · have hl := cirClippedTilt_limit a y hd ht
      exact ⟨hl.1,hl.2.mul_const (Real.sqrt y)⟩
  exact (cirInteriorTestJetLinearMap ν rate μe).range.isClosed_topologicalClosure.mem_of_tendsto
    hlim (Eventually.of_forall fun n => (u n).property)

/-- The conjugate of the constant physical reference, in either weight. -/
noncomputable def cirMovingReferenceGraph (ha : a ≤ rate/4) : V :=
  ⟨_,cirReferenceTiltJet_mem hν hr j heavy ha⟩

theorem cirMovingReferenceGraph_ae (ha : a ≤ rate/4) (i : Fin 3) :
    S i (cirMovingReferenceGraph hν hr j heavy ha) =ᵐ[μe] fun z => cirReferenceTiltJet a z i := by
  let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  exact (P.coeFn_compLpL (cirMovingReferenceGraph hν hr j heavy ha).val).trans
    ((memLp_cirReferenceTiltJet hν hr j heavy ha).coeFn_toLp.mono
      fun _ he => congrArg (fun y : E => y i) he)

end DufetelleMath.MathematicalFinance

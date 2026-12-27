/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FirstInitial
import LSV.Calibration.CIR.FactorFirstBudget
import LSV.Calibration.CIR.FamilyCalibration

/-!
# Exact calibrated approximations with a common price law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)


/-- The rank limit is already taken. Here n only truncates the initial variance. -/
structure Step (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) (n : ℕ) where
  φ : ℕ → smoothCompactTests
  core : V5.Tests.Core φ
  F : Sequence D P (initial μ n) φ
  h : F.Limit
  L : ProbabilityMeasure (Paths D.T)
  solution : h.WeakSolution L

theorem steps (D : Market) (P : Parameters)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2) :
    Nonempty (∀ n, Step D P μ n) := by
  let b := 2+1/min P.ν 1
  have hp := lt_min P.positive one_pos
  have hb : 1+1/min P.ν 1 < b := by unfold b; linarith
  refine ⟨fun n => Classical.choice ?_⟩
  obtain ⟨φ,hφ,F,_,_,_,h,L,W,_⟩ := weak_existence D P hb (initial_asset n hx)
    ((initial_support n hy).mono fun _ hz => hz.1) (initial_high n hy (by unfold b; positivity))
  exact ⟨φ,hφ,F,h,L,W⟩

namespace Step
variable (V : Step D P μ n)

abbrev law (t : ℝ) := V.h.ν t
abbrev factor (t : ℝ) := (V.law t : Measure (ℝ × ℝ)).map Prod.snd
abbrev startFactor (μ : ProbabilityMeasure (ℝ × ℝ)) (n : ℕ) :=
  (initial μ n : Measure (ℝ × ℝ)).map Prod.snd

theorem common_price (ht : t ∈ Icc 0 D.T) :
    (V.law t).map Prod.fst = (D.target P).prices μ t := by
  rw [V.h.price t ht]
  exact (D.target P).unique_prices V.F.equation (Classical.choose_spec ((D.target P).coupling μ))
    (V.F.Z.initial_price.trans ((initial_price μ n).trans
      ((D.target P).scalar_proposition μ).1.symm)) ht

theorem transition (ht : t ∈ Ioc 0 D.T) :
    Transition P.ν (P.c t) (P.d t) (startFactor μ n) (V.factor t) :=
  V.solution.factor_transition V.core ht

theorem start_map (μ : ProbabilityMeasure (ℝ × ℝ)) (n : ℕ) :
    startFactor μ n = (μ : Measure (ℝ × ℝ)).map (fun z => min z.2 (n:ℝ)) := by
  rw [startFactor,initial_map,Measure.map_map measurable_snd (cap_meas n)]
  rfl

theorem start_nonneg (n : ℕ) (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2) :
    ∀ᵐ y ∂startFactor μ n, 0 ≤ y :=
  (ae_map_iff measurable_snd.aemeasurable (by measurability)).mpr
    ((initial_support n hy).mono fun _ hz => hz.1)

theorem start_int (n : ℕ) (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2) :
    Integrable (fun y => y) (startFactor μ n) := by
  rw [startFactor,integrable_map_measure (by fun_prop) measurable_snd.aemeasurable]
  simpa [Function.comp_def] using initial_high n hy (b := 1) zero_le_one


end Step

end FirstMoment

end
end LSV.Calibration.CIR

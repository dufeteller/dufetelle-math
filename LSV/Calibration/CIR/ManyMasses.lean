/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ManyBalance

/-!
# Simultaneous traces and common energy for a finite selection of CIR masses
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open Chain (area line spanTime row smear rate Pulse)
variable {c d L : ℝ} {ι : Type} [Fintype ι] (s : ι → ℕ) {o : ι}


def vectorRep (z : ℝ × ℝ) (i : ι) := U.ratioRep (s i) z

def vectorEnergy (K : ℝ) (z : ℝ × ℝ) := ∑ i, U.anchor (s i) K z

theorem vector_budget (H : Interior D c d) (hk : 0 < K) (hw : Integrable U.burden U.law)
    (j : ι) : Chain.Many.Budget c d K (U.vectorRep s) U.weightRep
      (U.vectorEnergy s K) (U.densityFlow (s j)) := by
  refine ⟨?_,integrable_finsetSum _ (fun i _ => U.anchor_int (s i) H hk),
    U.estimate_eight (s j) H hk hw⟩
  let : Nonempty ι := ⟨j⟩
  filter_upwards [ae_all_iff.mpr (fun i => U.window_energy (s i) H hk hw)] with t ht
  exact Chain.Many.combined (e := fun i => row (U.anchor (s i) K) t) ht

omit [Fintype ι] in
theorem vector_trace [Countable ι] (ho : s o = 0) (H : Interior D c d)
    (hw : Integrable U.burden U.law) (j : ℕ) (y : ℝ) :
    Chain.Many.Trace (fun _ => 1/3) (fun i => cap P (s i)) o c d
      (fun t => Chain.Many.smeared (U.densityMass ∘ s) j (t,y))
      (fun t => Chain.Many.rates (U.densityFlow ∘ s) (U.densitySource ∘ s) j (t,y)) := by
  have hb := bump_regular j y
  have hs : uIcc c d ⊆ uIcc 0 D.T := by
    rw [uIcc_of_le H.lt.le,uIcc_of_le D.pos.le]
    exact Icc_subset_Icc H.pos.le H.le
  refine ⟨fun t i => U.traceMass (s i) (bump j y) t,fun i => (U.temporal _ hb).1.mono hs,?_,?_⟩
  · intro t ht i
    simp only [ho]
    exact U.trace_cone _ hb (fun _ => scalarScaledBump_nonnegative _ (radius_pos j) _)
      (by simpa only [uIcc_of_le D.pos.le] using hs ht)
  filter_upwards [ae_all_iff.mpr (fun i => ae_mono H.times (U.trace_mass (s i) hb)),
    ae_all_iff.mpr (fun i => (U.data (s i) H hw).ratios),
    ae_all_iff.mpr (fun i => U.balance_five (s i) hb H hw)] with t h₁ h₂ h₃
  have hv (i : ι) : Chain.Many.quot (Chain.Many.smeared (U.densityMass ∘ s) j (t,y)) o i ∈
      Icc (1/3) (cap P (s i)) := by
    rw [Chain.Many.quot,Chain.Many.smeared,Chain.Many.smeared,Function.comp_apply,Function.comp_apply,ho]
    exact (h₂ i).inside (radius_pos j) y
  refine ⟨funext h₁,?_,⟨fun i => (hv i).1,fun i => (hv i).2⟩,fun i => ?_⟩
  · rw [Chain.Many.smeared,Function.comp_apply,ho]
    exact (h₂ o).denom (radius_pos j) y
  have he := h₃ i
  rw [bump_dx] at he
  exact he

theorem vector_equations (ho : s o = 0) (H : Interior D c d) (hw : Integrable U.burden U.law) :
    Chain.Many.Equations (fun _ => 1/3) (fun i => cap P (s i)) o c d
      (U.densityMass ∘ s) (U.densityFlow ∘ s) (U.densitySource ∘ s) (U.vectorRep s) := by
  refine ⟨⟨fun i => (U.terms (s i) H hw).pm,(U.terms (s o) H hw).pm,?_⟩,
    fun i => U.terms _ H hw,fun j => ae_of_all _ (U.vector_trace s ho H hw j)⟩
  filter_upwards [ae_all_iff.mpr (fun i => (U.data (s i) H hw).ratios)] with t ht
  refine ⟨fun i => ?_⟩
  simp only [Function.comp_apply,ho]
  exact ht i
end Quadratic.Construction
end
end LSV.Calibration.CIR

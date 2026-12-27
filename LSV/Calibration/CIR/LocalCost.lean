/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SectionCost

/-!
# A common sectional cost for both compactness arguments
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

def input (n : ℕ) (t : D.Time) (x : ℝ) : Inputs (Fin (n+1)) :=
  (D.temp F.m t,F.dual n t,x)

def sectionCost (n : ℕ) (t : D.Time) (x : ℝ) :=
  let w := F.input n t x
  match F.U.mode with
  | .weighted => ((F.A n).slice w).total F.α F.b + t.val^F.m*(F.A n).dissipation w F.B
  | .plain => t.val^F.m*(F.A n).plainFisher F.B w

theorem sectionCost_integrable (n : ℕ) (t : D.Time) :
    Integrable (F.sectionCost n t) (F.Z.Q t : Measure ℝ) := by
  let A := F.A n
  let Q := F.Z.Q t
  let v := F.dual n t
  let τ := D.temp F.m t
  unfold sectionCost
  cases h : F.U.mode
  · have hb := (F.weighted h).2
    have hr := A.radial_integrable F.shape hb Q τ v
    have hi := A.I_weighted_integrable D Q F.m v t F.B F.polynomial h F.positive F.shape hb
    exact hr.add (((A.X_extra_integrable Q v τ h).add hi).const_mul (t.val^F.m))
  · have hi := A.I_plain_integrable D Q F.m v t F.B F.polynomial h
    exact ((A.X_plain_integrable Q v τ h).add hi).const_mul (t.val^F.m)

theorem spend_eq (n : ℕ) (t : D.Time) :
    F.spend n t = ∫ x, F.sectionCost n t x ∂(F.Z.Q t : Measure ℝ) := by
  unfold spend Frame.drain sectionCost
  cases h : F.U.mode
  · simp only [Scheme.weightedDrain,Scheme.average,Scheme.extend]
    rw [dite_eq_left (show t.val ∈ Ioc 0 (F.J n).D.T from t.2)]
    dsimp only [Stage.weightedAt,Stage.weightedLoss,input]
    rw [(F.weighted h).1]
    rfl
  · simp only [Scheme.plainDrain,Scheme.average,Scheme.extend]
    rw [dite_eq_left (show t.val ∈ Ioc 0 (F.J n).D.T from t.2)]
    rfl

theorem controls_Fisher (n : ℕ) (t : D.Time) (x : ℝ) :
    t.val^F.m*(F.A n).plainFisher F.B (F.input n t x) ≤ F.sectionCost n t x := by
  let w := F.input n t x
  unfold sectionCost
  cases h : F.U.mode
  · have hr := ((F.A n).slice w).radial F.shape (F.weighted h).2
    refine le_add_of_nonneg_of_le (zero_le_one.trans (((F.A n).slice w).total_ge hr.1)) ?_
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (le_add_of_nonneg_right ((F.A n).Z_nonneg w)) _) (pow_nonneg t.2.1.le _)
  · exact le_rfl

theorem sectionCost_nonneg (n : ℕ) (t : D.Time) (x : ℝ) : 0 ≤ F.sectionCost n t x :=
  (mul_nonneg (pow_nonneg t.2.1.le _) ((F.A n).plainFisher_nonneg F.B _)).trans
    (F.controls_Fisher n t x)

theorem input_continuous (n : ℕ) :
    Continuous (fun z : D.Time × ℝ => F.input n z.1 z.2) := by
  have hd : Continuous (F.dual n) :=
    (F.J n).continuous.comp (continuous_id.prodMk ((F.valid n).1.comp continuous_subtype_val))
  exact ((D.temp_continuous F.m).comp continuous_fst).prodMk
    ((hd.comp continuous_fst).prodMk continuous_snd)

end Sequence

end
end LSV.Calibration.CIR

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassTest
import LSV.Calibration.CIR.DynamicProduct

/-!
# Spatial witnesses for expressions in the CIR mass ratios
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

open Truncated (Expr Test)
open scoped ContDiff
variable (u : Expr ι) (j : ι)


def expression := u.test (U.logTest ∘ s)

omit [Fintype ι] in
theorem log_ratio_difference (hz : U.Values z) (i j : ℕ) :
    log (U.ratio i z) - log (U.ratio j z) = (U.logTest i).value z - (U.logTest j).value z := by
  rw [U.logTest_difference j i hz,← log_div (U.ratio_pos i hz).ne' (U.ratio_pos j hz).ne',
    ratio,ratio,div_div_div_cancel_right₀ (U.ℒ_bounds hz.fibre).1.ne']

omit [Fintype ι] in
theorem expression_value (hz : U.Values z) :
    u.eval (fun i => U.ratio (s i) z) = (U.expression s u).value z :=
  u.test_eval _ (fun i k => U.log_ratio_difference hz (s i) (s k))

omit [Fintype ι] in
theorem expression_mass (hz : U.Values z) :
    u.eval (fun i => U.layer (s i) z) = (U.expression s u).value z := by
  apply u.test_eval
  intro i k
  rw [Function.comp_apply,Function.comp_apply,U.logTest_difference _ _ hz,
    log_div (U.layer_bounds _ hz).1.1.ne' (U.layer_bounds _ hz).1.1.ne']

theorem expression_lines (H : Interior D c d) (hw : Integrable U.burden U.law) :
    ∀ᵐ t ∂spanTime c d, ∀ᵐ x, (∀ i k,
      log (U.vectorRep s (t,x) i)-log (U.vectorRep s (t,x) k) =
        (U.logTest (s i)).value (t,x)-(U.logTest (s k)).value (t,x)) ∧
      ∀ i k, HasDerivAt (fun y => log (U.vectorRep s (t,y) i)-log (U.vectorRep s (t,y) k))
        ((U.logTest (s i)).dx (t,x)-(U.logTest (s k)).dx (t,x)) x := by
  filter_upwards [ae_all_iff.mpr (fun i => ae_mono H.times (U.sections (s i) hw)),
    ae_mono H.times (U.sections 0 hw)] with t ht ht'
  filter_upwards [ae_all_iff.mpr (fun i => (ht i).identity),ht'.values] with x hx hz
  have he (i) : HasDerivAt (fun y => log (U.vectorRep s (t,y) i)) (U.dLog (s i) (t,x)) x := by
    have hu := U.ratio_pos (s i) hz
    obtain ⟨hl,hd⟩ := hx i
    have ha := hd.log (show row (U.ratioRep (s i)) t x ≠ 0 from hl.trans_ne hu.ne')
    rw [show row (U.ratioRep (s i)) t x = U.ratio (s i) (t,x) from hl,
      mul_div_cancel_left₀ _ hu.ne'] at ha
    exact ha
  constructor
  · intro i k
    simp only [vectorRep,(hx _).1,U.log_ratio_difference hz]
  intro i k
  have hh := (he i).sub (he k)
  rw [dLog,dLog,sub_sub_sub_cancel_right] at hh
  exact hh

theorem expression_witness (H : Interior D c d) (hw : Integrable U.burden U.law) :
    Chain.Many.Witness c d u.eval (U.vectorRep s)
      (U.expression s u).value (U.expression s u).dx := by
  filter_upwards [U.expression_lines s H hw] with t ht
  filter_upwards [ht] with x hx
  exact ⟨u.test_eval _ hx.1,u.test_deriv _ hx.1 hx.2⟩
end Quadratic.Construction
end
end LSV.Calibration.CIR

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxApproximation
import LSV.Calibration.CIR.SectionCost

/-!
# Conversion to the unweighted Fisher cost in (6.2)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (SectionDerivative PriceDensity)
open V5.Parabolic (Field)
namespace Flux
variable {T p s ε : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {J : Field} {m : ℕ}


def weight (P : Parameters) := 1 + 1/P.ν^2

theorem weight_pos (P : Parameters) : 0 < weight P := by unfold weight; positivity

variable {ι : Type} [Fintype ι] (A : Stage ι) (D : Market)
  (v : ι → ℝ) (s : D.Time) (B : Barrier A.P A.U)

theorem expense_bound (w : Inputs ι) :
    A.expense w B ≤ weight A.P * (A.plainFisher B w + A.M w) := by
  have hx := A.X_nonneg w
  have hm := A.M_pos w
  have hi := A.I_nonneg w B
  have hn := A.P.positive
  unfold Stage.expense weight Stage.plainFisher
  field_simp
  nlinarith only [hx,hm, mul_nonneg (sq_nonneg A.P.ν) hi]

theorem total_bound (μ : ProbabilityMeasure ℝ) (m : ℕ) (hb : B.Polynomial)
    (hw : A.U.mode = .plain) :
    Integrable (fun x => A.expense (D.temp m s,v,x) B) (μ : Measure ℝ) ∧
    s.val^m * total A (D.temp m s) v B (μ : Measure ℝ) ≤
      weight A.P * ((∫ x, A.plainAt D m v s B x ∂(μ : Measure ℝ)) +
        s.val^m * A.totalMean μ (D.temp m s) v) := by
  have hm := (A.mean_cost μ (D.temp m s) v).1
  have hx := A.X_plain_integrable μ v (D.temp m s) hw
  have hi := A.I_plain_integrable D μ m v s B hb hw
  have he : Integrable (fun x => A.expense (D.temp m s,v,x) B) (μ : Measure ℝ) :=
    (hx.add hm).add (hi.div_const _)
  have hg : Integrable (fun x => A.plainFisher B (D.temp m s,v,x)) (μ : Measure ℝ) :=
    hx.add hi
  have hh := integral_mono he ((hg.fun_add hm).const_mul (weight A.P))
    (fun x => expense_bound A B (D.temp m s,v,x))
  rw [integral_const_mul,integral_add hg hm] at hh
  refine ⟨he,(mul_le_mul_of_nonneg_left hh (pow_nonneg s.2.1.le m)).trans_eq ?_⟩
  rw [mul_left_comm,mul_add,Stage.totalMean]
  simp only [Stage.plainAt,integral_const_mul]

end Flux

end
end LSV.Calibration.CIR

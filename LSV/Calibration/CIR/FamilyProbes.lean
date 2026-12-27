/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyMarginal
import LSV.Calibration.CIR.MovingDivision

/-!
# Strong convergence of the two reciprocal probe weights
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}

namespace Family
variable {reg : Regime} (F : Family D P μ m reg) {n : ℕ} {t x δ R : ℝ}

namespace Narrow
variable {F} (L : F.Narrow) {s : ℝ}
open scoped ContDiff

open LSV.Interval (point measurable_point)
open Sequence.Limit.WeakSolution (secondBudget)
namespace Joint
variable {L} (H : L.Joint)

variable (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))

variable (q : PriceDensity D.T ((D.target P).prices μ))

variable {l : ℕ → ℕ} (ht : ∀ᵐ z ∂(D.model P).base,
  Tendsto (fun n => qn L (l n) z) atTop (𝓝 (q.q z))) (i : Axis) {f : Cylinder → ℝ}


theorem price_lower (L : F.Narrow) (l : ℕ → ℕ) (r : ℝ) (hr : 0 < r) (R : ℝ) :
    ∃ b > (0:ℝ), ∀ n, ∀ z ∈ D.box r R, b ≤ qn L (l n) z.1 := by
  obtain ⟨b,_,hb,_,h⟩ := F.strips hr R
  exact ⟨b,hb,fun n z hz => (h _ _ hz.1.1 _ (abs_le.mpr hz.1.2)).1⟩

include ht

theorem moving_base (hf : Interior D f) :
    MovingProbe (D.model P).cylinder
      (fun n z => f z/√(i.base P (qn L (l n)) z)) (fun z => f z/√(i.base P q.q z)) := by
  refine hf.moving (qn := fun n => qn L (l n)) (i.base P)
    (fun _ => i.base_measurable P) ?_ ?_ ?_ q.measurable
    (fun _ => (F.q _).measurable) (fun t x => q.positive _ t.2 x) (price_lower L l) ?_
  · intro b r R hr
    apply continuousOn_const.mul
    cases i
    · exact continuousOn_const
    exact Sequence.power_continuous D r R hr _
  · intro a t x y hy ha
    exact mul_pos ha (i.mass_pos P hy)
  · intro a t x y hy b hb
    exact mul_le_mul_of_nonneg_right hb (i.mass_pos P hy).le
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with z hz
  exact hz.mul_const _

theorem moving_weight (hf : Interior D f) :
    MovingProbe (D.model P).cylinder
      (fun n z => f z/√(i.weight P (qn L (l n)) m .plain z))
      (fun z => f z/√(i.weight P q.q m .plain z)) := by
  refine hf.moving (qn := fun n => qn L (l n)) (fun a => i.weight P a m .plain)
    (fun _ ha => i.weight_measurable P ha m .plain) ?_ ?_ ?_ q.measurable
    (fun _ => (F.q _).measurable) (fun t x => q.positive _ t.2 x) (price_lower L l) ?_
  · intro b r R hr
    have hu : ContinuousOn (fun z : Cylinder => z.1.1^m) (D.box r R) :=
      ((continuous_fst.comp continuous_fst).pow _).continuousOn
    apply (hu.mul continuousOn_const).mul
    apply continuousOn_const.mul
    cases i
    · exact continuousOn_const
    exact continuousOn_const.mul (Sequence.power_continuous D r R hr _)
  · intro a t x y hy ha
    exact mul_pos (mul_pos (pow_pos t.2.1 _) ha)
      (mul_pos (by norm_num) (i.cost_pos P .plain hy))
  · intro a t x y hy b hb
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (pow_nonneg t.2.1.le _))
      (mul_nonneg (by norm_num) (i.cost_pos P .plain hy).le)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with z hz
  exact (hz.const_mul _).mul_const _
end Joint

end Narrow

end Family

end Regularization

end
end LSV.Calibration.CIR

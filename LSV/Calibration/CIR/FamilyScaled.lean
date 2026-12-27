/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyRoot

/-!
# The scaled gradients have a common square integral bound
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


abbrev gradient (L : F.Narrow) (i : Axis) (n : ℕ) := (F.U (L.σ n)).energy.G i

def scaled (L : F.Narrow) (i : Axis) (n : ℕ) (z : Cylinder) :=
  √(i.weight P (qn L n) m .plain z)*gradient L i n z

theorem weighted_pos {a : Field} (ha : ∀ t : D.Time, ∀ x, 0 < a (t,x)) :
    ∀ᵐ z ∂(D.model P).cylinder, 0 < i.weight P a m .plain z := by
  filter_upwards [Sequence.ae_interior D P] with z hz
  exact mul_pos (mul_pos (pow_pos hz.1.1 _) (ha ⟨_,hz.1⟩ _))
    (mul_pos (by norm_num) (i.cost_pos P .plain hz.2))

theorem scaled_square (L : F.Narrow) {C : ℝ} (h : ∀ n, (F.U n).N ≤ C) (n : ℕ) :
    MemLp (scaled L i n) 2 (D.model P).cylinder ∧
    (∫ z, scaled L i n z^2 ∂(D.model P).cylinder) ≤ C := by
  let U := F.U (L.σ n)
  have he : (fun z => scaled L i n z^2) =ᵐ[(D.model P).cylinder]
      fun z => i.weight P U.F.q.q U.F.m .plain z*U.energy.G i z^2 := by
    filter_upwards [weighted_pos (D := D) (P := P) (m := m) i (a := qn L n)
      (fun t x => (F.q _).positive _ t.2 x)] with z hz
    rw [scaled,mul_pow,sq_sqrt hz.le,U.power]
  have hm : Measurable (scaled L i n) :=
    (i.weight_measurable P U.F.q.measurable m .plain).sqrt.mul (U.energy.weak i).measurable
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ((U.energy.finite i).congr he.symm),(integral_congr_ae he).trans_le ?_⟩
  have hb : (∫ z, U.energy.row i z ∂U.law) ≤ U.N := by
    cases i
    · exact U.energy_budget.1.upper
    exact U.energy_budget.2.upper
  exact (U.energy.row_integral i).2.symm.le.trans (hb.trans (h _))

theorem probe_identity (L : F.Narrow) (n : ℕ) (g : Probe D i) :
    (∫ z, scaled L i n z*(g.f z/√(i.weight P (qn L n) m .plain z)) ∂(D.model P).cylinder) =
      -(∫ z, i.root P (qn L n) (pn L n) z*g.df z ∂(D.model P).cylinder) := by
  let U := F.U (L.σ n)
  let a : Probe (D.withTarget (F.target (L.σ n))) i :=
    ⟨g.f,g.df,⟨g.left.measurable,g.left.bounded,g.left.support⟩,
      ⟨g.right.measurable,g.right.bounded,g.right.support⟩,g.derivative⟩
  refine Eq.trans ?_ ((U.energy.weak i).identity a).2.2
  apply integral_congr_ae
  filter_upwards [weighted_pos (D := D) (P := P) (m := m) i (a := qn L n)
    (fun t x => (F.q _).positive _ t.2 x)] with z hz
  change scaled L i n z*(g.f z/√(i.weight P (qn L n) m .plain z)) = gradient L i n z*g.f z
  have := sqrt_pos_of_pos hz
  unfold scaled
  field_simp
end Joint

end Narrow

end Family

end Regularization

end
end LSV.Calibration.CIR

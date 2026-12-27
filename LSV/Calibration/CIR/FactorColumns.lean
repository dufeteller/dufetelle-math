/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorProbe
import LSV.Calibration.CIR.NormalizedCurve

/-!
# Removing spatial cutoffs in the factor Laplace equation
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

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

open LSV.Interval (Point Balance DominatedLimit ColumnLimit testDx testDy)
open FactorProbe
variable {s : ℝ}


def reaction (P : Parameters) (s y : ℝ) :=
  (-s*value s y)*P.drift y + (s^2*value s y)*((P.σ*√y)^2/2)

theorem factor_column (hs : 0 < s) {G : ℕ → smoothCompactTests}
    (hg : ColumnLimit G 1) (hx : ColumnLimit (fun n => testDx (G n)) 0)
    (hy : ColumnLimit (fun n => testDy (G n)) 0)
    (hxx : ColumnLimit (fun n => testDx (testDx (G n))) 0)
    (hxy : ColumnLimit (fun n => testDy (testDx (G n))) 0)
    (hyy : ColumnLimit (fun n => testDy (testDy (G n))) 0) :
    DominatedLimit ((D.model P).occupation L.p)
      (fun n w => Physical.action D P L.p (probe s (G n)) w)
      (fun w => reaction P s w.2.2) := by
  obtain ⟨hv,hb,he,hc⟩ := L.characteristics
  have hh : ∀ᵐ w ∂(D.model P).occupation L.p, ‖value s w.2.2‖ ≤ 1 := by
    filter_upwards [(D.model P).occupation_domain L.p] with w hw
    have hp : 0 < w.2.2 := hw.2
    rw [value,Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp.le hs.le))
  have hk (a : ℝ) : ∀ᵐ w ∂(D.model P).occupation L.p, ‖a*value s w.2.2‖ ≤ ‖a‖ :=
    hh.mono fun w h => by rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) h
  have h₁ := ((((hy.product hb).add (hyy.product (he.div_const 2))).add
    ((hxx.product (hv.div_const 2)).add (hx.product (hv.div_const 2).neg))).add
    (hxy.product hc)).weight hh
  have h₂ := (((hg.product hb).add (hy.product he)).add (hx.product hc)).weight (hk (-s))
  have h₃ := (hg.product (he.div_const 2)).weight (hk (s^2))
  have h := (h₁.add h₂).add h₃
  simp only [mul_zero,mul_one,zero_add,add_zero] at h
  simp_rw [probe_action]
  exact h

theorem factor_balance (hφ : V5.Tests.Core φ) (hs : 0 < s) :
    Balance (D.model P) μ L.ν ((D.model P).occupation L.p)
      (fun w => value s w.2.2) (fun w => reaction P s w.2.2) := by
  obtain ⟨G,hg,hx,hy,hxx,hxy,hyy⟩ := LSV.Interval.Exhaustion.exists_columns
  have hi (η : ProbabilityMeasure (ℝ × ℝ)) (hη : ∀ᵐ z ∂(η : Measure (ℝ × ℝ)), 0 ≤ z.2) :
      DominatedLimit (η : Measure (ℝ × ℝ)) (fun n z => probe s (G n) z)
        (fun z => value s z.2) := by
    have hh : ∀ᵐ z ∂(η : Measure (ℝ × ℝ)), ‖value s z.2‖ ≤ 1 := by
      filter_upwards [hη] with z hz
      rw [value,Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz hs.le))
    simpa only [mul_one,id_eq] using! (hg.base id).weight hh
  have hb (g : smoothCompactTests) : Balance (D.model P) μ L.ν ((D.model P).occupation L.p)
      (fun w => g w.2) (Physical.action D P L.p g) := by
    refine ⟨LSV.Interval.compact_lift g measurable_id,
      fun _ _ => LSV.Interval.compact_lift g measurable_id,L.action_integrable g,fun t ht => ?_⟩
    exact sub_eq_iff_eq_add'.mpr (L.balance hφ g ht)
  refine Balance.limit (fun n => hb (probe s (G n))) (hi μ ?_) (fun t _ => hi _ (L.lives t))
    (L.factor_column hs hg hx hy hxx hxy hyy)
  rw [← L.start]
  exact L.lives _

end Limit

end Sequence

end
end LSV.Calibration.CIR

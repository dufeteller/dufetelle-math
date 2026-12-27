/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.RankCurrent

/-!
# Passage of the corrected equations to the limit at every maturity
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative Cylinder Model)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence H Y φ)


def valueRhs (n : ℕ) (g : smoothCompactTests) (t : ℝ) :=
  Tests.value g μ + ∫ s in Ioc 0 t, d.scalarModel.total (d.current (F.density n) g) s

theorem rhs_eq (n : ℕ) (i : Fin (n+1)) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    F.valueRhs n (φ i.val) t = F.m n t i := by
  have he := F.increment n i le_rfl ht.1 ht.2
  rw [F.start,Stage.initial,F.test] at he
  unfold valueRhs
  rw [add_comm,← eq_sub_iff_add_eq]
  refine Eq.trans ?_ he.symm
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
    (F.current_rate n (show s ∈ Ioc 0 d.T from ⟨hs.1,hs.2.trans ht.2⟩) i).symm

end Sequence

def Data.rhs (d : Data) (μ : ProbabilityMeasure (ℝ × ℝ)) (p : Cylinder → ℝ)
    (g : smoothCompactTests) (t : ℝ) :=
  Tests.value g μ + ∫ s in Ioc 0 t, d.scalarModel.total (d.current p g) s

namespace Sequence.Limit
variable {F : Sequence H Y φ} (R : F.Limit)

theorem core_equation (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    Tests.value (φ j) (R.ν t) = d.rhs μ R.p (φ j) t := by
  have hi := ((R.density.current B H (φ j)).primitive.tendsto_at ht).const_add
    (Tests.value (φ j) μ)
  have he : Tendsto (fun n => F.valueRhs (R.σ n) (φ j) t) atTop
      (𝓝 (d.rhs μ R.p (φ j) t)) := hi
  have hl : Tendsto (fun n => Tests.value (φ j) (F.law (R.σ n) t)) atTop
      (𝓝 (Tests.value (φ j) (R.ν t))) :=
    (Tests.continuous_value (φ j)).continuousAt.tendsto.comp (R.narrow t)
  have hu : Tendsto (fun n => |Tests.value (φ j) (F.law (R.σ n) t) -
      F.valueRhs (R.σ n) (φ j) t|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (F.error_tends.comp R.strict.tendsto_atTop)
    filter_upwards [R.strict.tendsto_atTop.eventually (eventually_ge_atTop j)] with n hn
    let i : Fin (R.σ n+1) := ⟨j,Nat.lt_succ_of_le hn⟩
    exact (F.rhs_eq (R.σ n) i ht).symm ▸ F.balance (R.σ n) i ht
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique (hl.sub he).abs hu))

end Sequence.Limit
end
end LSV.Calibration.V5

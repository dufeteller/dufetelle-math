/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RankCurrent
import LSV.Calibration.V5.CoreEquation

/-!
# Corrected moments give the limiting balance at every date for the core of tests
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



theorem current_rate (n : ℕ) (i : Fin (n+1)) (t : D.Time) :
    F.velocity n i t = (D.model P).total ((D.data P).current (F.density n) (φ i.val)) t := by
  let g := φ i.val
  let f (x : ℝ) := (F.A n).generator D F.m g (t,F.dual n t,x)
  have he : F.velocity n i t = ∫ x, f x ∂(F.Z.Q t : Measure ℝ) := by
    rw [velocity,Scheme.rate,dite_eq_left (show t.val ∈ Ioc 0 (F.J n).D.T from t.2)]
    rfl
  have hq : Measurable (fun x => F.q.q (t,x)) :=
    F.q.measurable.comp (measurable_const.prodMk measurable_id)
  rw [he,← F.q.law _ t.2,integral_withDensity_ofReal _ _ hq.aemeasurable
    (ae_of_all _ fun x => (F.q.positive _ t.2 x).le),Model.total]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [f]
  rw [((F.A n).generator_eq D F.m g _).2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [F.action_fibre n _ t x y hy,F.density_eq n t.2 _ hy,mul_assoc]
  rfl

def valueRhs (n : ℕ) (g : smoothCompactTests) (t : ℝ) :=
  (D.data P).rhs μ (F.density n) g t

theorem rhs_eq (n : ℕ) (i : Fin (n+1)) {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    F.valueRhs n (φ i.val) t = F.u n t i := by
  have he := F.increment n i le_rfl ht.1 ht.2
  rw [(F.valid n).2.1] at he
  unfold valueRhs V5.Data.rhs
  rw [add_comm,← eq_sub_iff_add_eq]
  refine Eq.trans ?_ he.symm
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
    (F.current_rate n i ⟨s,hs.1,hs.2.trans ht.2⟩).symm

namespace Limit
variable {F} (R : F.Limit)

theorem core_equation (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    V5.Tests.value (φ j) (R.ν t) = (D.data P).rhs μ R.p (φ j) t := by
  have hi := ((R.current (φ j)).primitive.tendsto_at ht).const_add
    (V5.Tests.value (φ j) μ)
  have he : Tendsto (fun n => F.valueRhs (R.σ n) (φ j) t) atTop
      (𝓝 ((D.data P).rhs μ R.p (φ j) t)) := hi
  have hl : Tendsto (fun n => V5.Tests.value (φ j) (F.law (R.σ n) t)) atTop
      (𝓝 (V5.Tests.value (φ j) (R.ν t))) :=
    (V5.Tests.continuous_value (φ j)).continuousAt.tendsto.comp (R.narrow t)
  have hu : Tendsto (fun n => |V5.Tests.value (φ j) (F.law (R.σ n) t) -
      F.valueRhs (R.σ n) (φ j) t|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (F.error_tends.comp R.strict.tendsto_atTop)
    filter_upwards [R.strict.tendsto_atTop.eventually (eventually_ge_atTop j)] with n hn
    let i : Fin (R.σ n+1) := ⟨j,Nat.lt_succ_of_le hn⟩
    exact (F.rhs_eq (R.σ n) i ht).symm ▸ F.balance (R.σ n) i ht
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique (hl.sub he).abs hu))

end Limit

end Sequence

end
end LSV.Calibration.CIR

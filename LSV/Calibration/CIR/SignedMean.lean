/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedLaw

/-!
# Physical means and dissipation on the full price space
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

open V5.Parabolic (Field)


def rankMean (n : ℕ) (z : ℝ × ℝ) :=
  (F.A n).M (F.input n (D.date z.1) z.2)

def rankCost (n : ℕ) (z : ℝ × ℝ) :=
  F.sectionCost n (D.date z.1) z.2

theorem date_input (n : ℕ) : Measurable (fun z : ℝ × ℝ => F.input n (D.date z.1) z.2) :=
  (F.input_continuous n).measurable.comp
    ((D.date_measurable.comp measurable_fst).prodMk measurable_snd)

theorem rankMean_meas (n : ℕ) : Measurable (F.rankMean n) :=
  (F.A n).M_continuous.measurable.comp (F.date_input n)

theorem rankMean_eq (n : ℕ) (t : D.Time) (x : ℝ) :
    F.rankMean n (t,x) = (F.A n).M (F.input n t x) := by
  simp only [rankMean,Market.date,dite_eq_left t.2]

theorem rankMean_budget (n : ℕ) :
    Integrable (F.rankMean n) F.prices ∧
    (∫ z, F.rankMean n z ∂F.prices) ≤ ∫ _ in Ioc (0:ℝ) D.T, F.K := by
  refine F.price_bound (F.rankMean_meas n) (integrable_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  let s : D.Time := ⟨t,ht⟩
  have he : (fun x => F.rankMean n (t,x)) =
      fun x => (F.A n).M (D.temp F.m s,F.dual n s,x) := funext (F.rankMean_eq n s)
  have hc := (F.A n).mean_cost (F.Z.Q s) (D.temp F.m s) (F.dual n s)
  refine ⟨fun x => ((F.A n).M_pos _).le,?_,?_⟩
  · rw [he]
    exact hc.1
  · rw [he]
    exact hc.2.2.trans (F.split_bound n s).1

theorem rankCost_budget (n : ℕ) (hw : F.U.mode = .plain) :
    Integrable (F.rankCost n) F.prices ∧ (∫ z, F.rankCost n z ∂F.prices) ≤ F.K := by
  have hm : Measurable (F.rankCost n) := by
    unfold rankCost sectionCost
    rw [hw]
    exact ((measurable_subtype_coe.comp (D.date_measurable.comp measurable_fst)).pow_const F.m).mul
      (((F.A n).measurable_X.add ((F.A n).measurable_I F.B F.polynomial)).comp (F.date_input n))
  have hi : IntegrableOn (F.spend n) (Ioc 0 D.T) := (F.valid n).2.2.2.1
  have hb : ∀ t : D.Time, (fun x => F.rankCost n (t,x)) = F.sectionCost n t := by
    intro t
    simp only [rankCost,Market.date,dite_eq_left t.2]
  have hh := F.price_bound hm hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    let s : D.Time := ⟨t,ht⟩
    refine ⟨fun _ => F.sectionCost_nonneg _ _ _,?_,?_⟩
    · rw [hb s]
      exact F.sectionCost_integrable n s
    · rw [hb s]
      exact (F.spend_eq n s).symm.le)
  exact ⟨hh.1,hh.2.trans (F.split_bound n D.terminal).2.2⟩
end Sequence

end
end LSV.Calibration.CIR

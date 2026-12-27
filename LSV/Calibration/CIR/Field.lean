/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Moving
import LSV.Calibration.CIR.Generator

/-!
# The moment field in Section 4.3
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
structure Scheme (ι Ω : Type) [MeasurableSpace Ω] (μ : ProbabilityMeasure (ℝ × ℝ)) where
  A : Stage ι
  D : Market
  m : ℕ
  power : 0 < m
  ε : ℝ
  penalty : 0 < ε
  Z : V5.Coupling (D.data A.P) μ Ω

namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ)

abbrev State := V5.State (J.D.data J.A.P) ι
def θ (s : J.State) := J.A.optimizer (J.Z.Q s.1) (J.D.temp J.m s.1) s.2 J.penalty

theorem continuous : Continuous J.θ := by
  exact @Stage.moving_optimizer ι _ J.A J.State Ω inferInstance inferInstance inferInstance
    (J.Z.ν : Measure Ω) inferInstance (fun s : J.State => J.Z.Q s.1)
    (fun s => J.Z.X s.1) (fun s => J.D.temp J.m s.1) ((J.D.temp_continuous J.m).comp continuous_fst)
    (fun _ => J.Z.measurable _)
    (fun o => (J.Z.continuous o).comp (continuous_subtype_val.comp continuous_fst))
    (fun _ => J.Z.price _) J.ε J.penalty Prod.snd continuous_snd

theorem corrected (s : J.State) :
    Interval.corrected (J.A.raw (J.Z.Q s.1) (J.D.temp J.m s.1)) J.ε (J.θ s) = s.2 :=
  J.A.corrected_eq ..

theorem bound (s : J.State) : J.ε * ‖J.θ s‖ ≤ ‖s.2‖ + ‖J.A.B‖ :=
  J.A.optimizer_bound ..

def field (s : J.State) (i : ι) :=
  J.Z.integrate (J.A.generator J.D J.m (J.A.test i)) (s.1,J.θ s)

theorem measurable : Measurable J.field := by
  apply Measurable.of_eval
  intro i
  exact (J.Z.integrate_measurable (J.A.generator_regular J.D J.m (J.A.test i))).comp
    (measurable_fst.prodMk J.continuous.measurable)

theorem continuous_at (t : J.D.Time) : Continuous (fun v => J.field (t,v)) := by
  apply continuous_pi
  intro i
  exact (J.Z.integrate_continuous (J.A.generator_regular J.D J.m (J.A.test i)) t).comp
    (J.continuous.comp (continuous_const.prodMk continuous_id))

theorem bounded (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : J.State, ‖s.2‖ ≤ R → ‖J.field s‖ ≤ C := by
  let M := (R + ‖J.A.B‖)/J.ε
  choose c _ hc using fun i =>
    J.Z.integrate_bounded (J.A.generator_regular J.D J.m (J.A.test i)) M
  refine ⟨‖c‖,norm_nonneg _,fun s hs => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_⟩
  intro i
  have h : ‖J.θ s‖ ≤ M := (le_div_iff₀' J.penalty).mpr
    ((J.bound s).trans (add_le_add hs le_rfl))
  exact (hc i (s.1,J.θ s) h).trans ((le_abs_self _).trans (norm_le_pi_norm c i))

end Scheme

end
end LSV.Calibration.CIR

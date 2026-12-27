/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogSplit

/-!
# Reciprocal local mass on intervals of length at most half the smoothing radius
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}


def ball (r x : ℝ) := Icc (x-r) (x+r)
def localMass (f : ℝ → ℝ) (r x : ℝ) := ∫ y in ball r x, f y
def densityRatio (q : ℝ → ℝ) (r x : ℝ) := q x / localMass q (r/2) x

theorem mem_ball : y ∈ ball r x ↔ |y-x| ≤ r := by
  rw [ball,mem_Icc,abs_le]
  constructor <;> intro h <;> constructor <;> linarith

theorem local_eq (f : ℝ → ℝ) (r x : ℝ) :
    localMass f r x = ∫ y, if |y-x| ≤ r then f y else 0 := by
  rw [localMass,← integral_indicator (show MeasurableSet (ball r x) from measurableSet_Icc)]
  simp only [indicator,mem_ball]

theorem local_meas (hf : Measurable f) (r : ℝ) : Measurable (localMass f r) := by
  have hm : Measurable (fun z : ℝ × ℝ => if |z.2-z.1| ≤ r then f z.2 else 0) :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (hf.comp measurable_snd) measurable_const
  simp_rw [show localMass f r = fun x => ∫ y, if |y-x| ≤ r then f y else 0 from
    funext (local_eq f r)]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem local_pos (hr : 0 < r) (hq : Continuous q) (hp : ∀ x, 0 < q x) (x : ℝ) :
    0 < localMass q r x := by
  have hi : IntegrableOn q (ball r x) := hq.continuousOn.integrableOn_compact isCompact_Icc
  rw [localMass,integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (hp x).le) hi,
    show Function.support q = univ from eq_univ_of_forall (fun y => (hp y).ne'),
    Measure.restrict_apply_univ,ball,Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (by linarith)

theorem densityRatio_pos (hr : 0 < r) (hq : Continuous q) (hp : ∀ x, 0 < q x) (x : ℝ) :
    0 < densityRatio q r x := div_pos (hp _) (local_pos (half_pos hr) hq hp _)

theorem cell_cost (hr : 0 < r) (hq : Continuous q) (hp : ∀ x, 0 < q x) (y : ℝ) :
    IntegrableOn (densityRatio q r) (ball (r/4) y) ∧
    localMass (densityRatio q r) (r/4) y ≤ 1 := by
  let A := ball (r/4) y
  have hi : IntegrableOn q A := hq.continuousOn.integrableOn_compact isCompact_Icc
  have hj : Integrable (fun x => q x/localMass q (r/4) y) (volume.restrict A) := hi.div_const _
  have hm : Measurable (densityRatio q r) := hq.measurable.div (local_meas hq.measurable _)
  have he : ∀ᵐ x ∂volume.restrict A, densityRatio q r x ≤ q x/localMass q (r/4) y := by
    filter_upwards [ae_restrict_mem (show MeasurableSet A from measurableSet_Icc)] with x hx
    apply div_le_div_of_nonneg_left (hp _).le (local_pos (by positivity) hq hp _)
    apply setIntegral_mono_set (hq.continuousOn.integrableOn_compact isCompact_Icc)
      (ae_of_all _ fun x => (hp x).le)
    exact Eventually.of_forall fun z hz => by
      change z ∈ ball (r/2) x
      obtain ⟨h1,h2⟩ := hx
      obtain ⟨h3,h4⟩ := hz
      exact ⟨by linarith,by linarith⟩
  have hu := hj.mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun x => (densityRatio_pos hr hq hp x).le) he
  refine ⟨hu,(integral_mono_ae hu hj he).trans_eq ?_⟩
  rw [integral_div]
  exact div_self (local_pos (by positivity : 0 < r/4) hq hp y).ne'

end LogApprox
end
end LSV.Calibration.CIR

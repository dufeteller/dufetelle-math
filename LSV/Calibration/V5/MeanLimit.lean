/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.LogStrip

/-!
# Convergence of normalized conditional means at almost every time and price
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative Cylinder Model point)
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


theorem lm_formula (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 d.T) (x : ℝ) :
    exp (F.lm n (t,x)) =
    (∫ y, (d.normalized ∘ point) ((t,x),y) * F.density n ((t,x),y) ∂d.scalarModel.factor)
      / Y.q.q (t,x) := by
  let z := F.atPrice n (t,x)
  have he : (z.1:ℝ) = t := by
    change (d.date t : ℝ) = t
    rw [Data.date_of_mem ht]
  have hM := (F.A n).denominator_pos (F.scale n) B z
  have hh (y : ℝ) : F.density n ((t,x),y) =
      Y.q.q (t,x) * (F.A n).density z y := by
    rw [density,indicator_of_mem (show ((t,x),y) ∈ {w : Cylinder | w.1.1 ∈ Ioc 0 d.T} from ht)]
  change exp (log ((F.A n).mean d.normalized z)) = _
  rw [exp_log hM,(F.A n).mean_law,(F.A n).law_average,he,eq_div_iff (Y.q.positive _ ht x).ne',
    ← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only
  rw [hh]
  change _ * d.normalized (t,x,y) * _ = d.normalized (t,x,y) * _
  ring

variable {F} (R : F.Limit)

theorem Limit.price_density :
    ∀ᵐ t ∂d.scalarModel.clock, ∀ᵐ x ∂volume,
      d.marginal R.p (t,x) = Y.q.q (t,x) := by
  have H := R.density
  obtain ⟨ns,_,hae⟩ := LSV.weighted_marginal_ae_subsequence _ _
    H.strong.2.1 H.strong.1 H.strong.2.2
  rw [d.scalarModel.base_eq] at hae
  filter_upwards [d.scalarModel.ae_clock,Measure.ae_ae_of_ae_prod hae] with t ht ht'
  filter_upwards [ht'] with x hx
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr' (Eventually.of_forall fun _ =>
    (F.marginal _ ht x).2.symm))

theorem Limit.mean_limit :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ t ∂d.scalarModel.clock, ∀ᵐ x ∂volume,
      Tendsto (fun n => exp (F.lm (j n) (t,x))) atTop (𝓝 (d.denominator R.p (t,x))) := by
  obtain ⟨K,hK,he⟩ := B.moment_growth
  have h := R.density.multiplier B d.normalized d.measurable_normalized hK he
  let V := d.normalized ∘ point
  obtain ⟨j,hj,hv⟩ := LSV.weighted_marginal_ae_subsequence
    (fun n z => V z * F.density (R.σ n) z) (fun z => V z * R.p z) h.2.1 h.1 h.2.2
  have hc : ∀ᵐ w ∂d.scalarModel.base, 0 < d.marginal R.p w →
      0 < Calibration.conditionalMoment (ν := d.scalarModel.factor) R.p V (d.marginal R.p) w :=
    Calibration.conditional_moment_positive_on_support R.p V _ R.density.limit_nonnegative
      (d.ae_variance_positive.mono fun _ hz _ => hz) h.1 Filter.EventuallyEq.rfl
  rw [d.scalarModel.base_eq] at hv hc
  refine ⟨R.σ ∘ j,R.strict.comp hj,?_⟩
  filter_upwards [R.price_density,d.scalarModel.ae_clock,Measure.ae_ae_of_ae_prod hv,
    Measure.ae_ae_of_ae_prod hc] with t he ht hv hc
  filter_upwards [he,hv,hc] with x hex hvx hcx
  have hp := Y.q.positive t ht x
  have hm := hcx (hex.symm ▸ hp)
  have hid : d.denominator R.p (t,x) = Calibration.conditionalMoment
      (ν := d.scalarModel.factor) R.p V (d.marginal R.p) (t,x) := ite_eq_left hm
  rw [hid,Calibration.conditionalMoment,hex]
  simp_rw [F.lm_formula _ ht]
  exact hvx.div_const _

end Sequence
end
end LSV.Calibration.V5

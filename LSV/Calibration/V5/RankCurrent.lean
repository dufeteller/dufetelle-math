/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.LimitCurve
import LSV.Calibration.V5.Current

/-!
# Exact nonlinear current at every finite rank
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


variable (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 d.T)

include ht in
theorem density_fibre (x y : ℝ) :
    F.density n ((t,x),y) = Y.q.q (t,x) * (F.A n).density (F.atPrice n (t,x)) y :=
  indicator_of_mem (show ((t,x),y) ∈ {z : Cylinder | z.1.1 ∈ Ioc 0 d.T} from ht) _

include ht in
theorem moment_fibre (x : ℝ) :
    Calibration.conditionalMoment (ν := d.scalarModel.factor) (F.density n)
      (d.normalized ∘ Interval.point) (d.marginal (F.density n)) (t,x) =
      (F.A n).mean d.normalized (F.atPrice n (t,x)) := by
  let z := F.atPrice n (t,x)
  have he : z.1.val = t := by simp [z,atPrice,Stage.Projection.sample,ht]
  have hx : z.2.2 = x := rfl
  have hm : d.marginal (F.density n) (t,x) = Y.q.q (t,x) := (F.marginal n ht x).2
  rw [Calibration.conditionalMoment,hm,Calibration.moment,Stage.mean_law]
  change (∫ y in d.I, d.normalized (t,x,y) * F.density n ((t,x),y)) / _ =
    ∫ y, d.normalized (z.1,z.2.2,y) ∂(F.A n).law z
  rw [he,hx,Stage.law_average]
  simp_rw [F.density_fibre n ht]
  apply (div_eq_iff (Y.q.positive _ ht _).ne').mpr
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp only [z]; ring)

include ht in
theorem action_fibre (g : smoothCompactTests) (x y : ℝ) (hy : y ∈ d.I) :
    d.current (F.density n) g ((t,x),y) =
      F.density n ((t,x),y) * (F.A n).action g (F.atPrice n (t,x)) y := by
  let z := F.atPrice n (t,x)
  have he : z.1.val = t := by simp [z,atPrice,Stage.Projection.sample,ht]
  have hx : z.2.2 = x := rfl
  let a := d.a (t,x) * d.normalized (t,x,y) / (F.A n).mean d.normalized z
  have hw : (t,x,y) ∈ d.domain := ⟨Ioc_subset_Icc_self ht,hy⟩
  have ha : 0 < a := div_pos (mul_pos (H.amin_pos.trans_le (H.bounds _ hw.1 _).1)
    (d.normalized_pos hw)) ((F.A n).denominator_pos (F.scale n) B z)
  have hp : d.priceFlux (F.density n) ((t,x),y) = a * F.density n ((t,x),y) := by
    rw [Data.priceFlux,Data.calibrated,Calibration.flux,F.moment_fibre n ht]
    dsimp only [a,z,Function.comp_apply,Interval.point]
    ring
  rw [d.current_eq _ _ _ hp (d.mixed_eq (z := ((t,x),y)) hw (F.nonnegative n _) _ ha.le hp)]
  change _ = _ * (F.A n).action g z y
  unfold Stage.action
  dsimp only
  rw [he,hx]
  rfl

include ht in
theorem current_rate (i : Fin (n+1)) :
    F.velocity n i t = d.scalarModel.total (d.current (F.density n) (φ i.val)) t := by
  let A := F.A n
  let g := φ i.val
  let f (x : ℝ) := A.generator g (F.atPrice n (t,x))
  have hm : Measurable f := (A.generator_regular (F.scale n) B H g).measurable.comp
    ((F.atPrice_measurable n).comp (measurable_const.prodMk measurable_id))
  have he : F.velocity n i t = ∫ x, f x ∂(Z.Q t : Measure ℝ) := by
    simp only [f,atPrice,Stage.Projection.sample,Stage.Projection.parameter,
      Data.date_of_mem ht,velocity,Stage.Projection.rate,dite_eq_left ht]
    rfl
  have hq : Measurable (fun x => Y.q.q (t,x)) :=
    Y.q.measurable.comp (measurable_const.prodMk measurable_id)
  rw [he,← Y.q.law _ ht,integral_withDensity_ofReal _ _ hq.aemeasurable
    (ae_of_all _ fun x => (Y.q.positive _ ht x).le),Model.total]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [f]
  rw [(A.generator_eq (F.scale n) B H g _).2,A.law_average,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
  rw [F.action_fibre n ht _ x y hy,F.density_fibre n ht,mul_assoc]

end Sequence
end
end LSV.Calibration.V5

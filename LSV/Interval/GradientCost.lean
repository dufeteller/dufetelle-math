/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FibreLoss
import LSV.Interval.FibreBudget
import LSV.Interval.Approximation

/-!
# Measurability of the two squared gradients on the cylinder

The tilted mean is formed with the same normalized weight as the
generator. All price and factor derivatives here act on compact tests
or on the potential, so their joint representatives are explicit.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}

namespace Window
variable (W : Window P ι) (φ : ι → InteriorTest d) {θ : ℝ → ι → ℝ} (hc : Continuous θ)

def gradientCost (θ : ℝ → ι → ℝ) (z : Cylinder) :=
  (W.family z.1.1).dissipation φ (θ z.1.1) z.1.2 z.2

theorem gradientCost_nonneg (θ : ℝ → ι → ℝ) (z : Cylinder) :
    0 ≤ W.gradientCost φ θ z := add_nonneg (sq_nonneg _) (sq_nonneg _)

include hc in
theorem test_measurable :
    Measurable (fun z : Cylinder =>
      potentialTest φ (θ z.1.1) ((W.family z.1.1).scale) (z.1.2,z.2)) := by
  simp only [potentialTest_apply]
  have hp (i : ι) := (φ i).φ.property.1.continuous
  have ht := W.time_continuous
  change Measurable (fun z : Cylinder =>
    (∑ i, θ z.1.1 i * (φ i).φ (z.1.2,z.2)) / (W.time z.1.1)^2)
  fun_prop

include hc in
theorem gradientCost_measurable : Measurable (W.gradientCost φ θ) := by
  let g (z : Cylinder) := testDx
    (potentialTest φ (θ z.1.1) (W.family z.1.1).scale) (z.1.2,z.2)
  have hg : Measurable g := by
    simp only [g,testDx_potential]
    exact W.test_measurable (fun i => (φ i).dx) hc
  have hw : Measurable (fun z : Cylinder =>
      d.weight (W.time z.1.1) z.1.2 (W.state θ z.1).law z.2) :=
    (d.mV.comp W.current_measurable).div ((W.mean_measurable hc).comp measurable_fst)
  have hm : Measurable (fun w : ℝ × ℝ => (W.family w.1).tiltedDx φ (θ w.1) w.2) := by
    simp only [Family.tiltedDx,Family.tiltedMean,Fibre.average]
    exact ((W.u_measurable hc).mul
      (hw.mul hg)).stronglyMeasurable.integral_prod_right'.measurable
  have ha : Measurable (fun z : Cylinder => d.a (W.time z.1.1,z.1.2)) := d.ma.comp ((W.time_continuous.measurable.comp
    (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))
  have hd : Measurable (fun z : Cylinder => (W.family z.1.1).centeredGradient φ
      (θ z.1.1) z.1.2 z.2) := (ha.mul hw).sqrt.mul (hg.sub (hm.comp measurable_fst))
  have hy : Measurable (fun z : Cylinder => testDy
      (potentialTest φ (θ z.1.1) (W.family z.1.1).scale) (z.1.2,z.2)) := by
    simp only [testDy_potential]
    exact W.test_measurable (fun i => (φ i).dy) hc
  have ht : Measurable (fun z : Cylinder => W.time z.1.1) :=
    W.time_continuous.measurable.comp (measurable_fst.comp measurable_fst)
  have he : Measurable (fun z : Cylinder => (W.family z.1.1).factorGradient φ
      (θ z.1.1) z.1.2 z.2) :=
    (d.meta'.comp W.current_measurable).mul
      (hy.sub ((measurable_const.div (ht.pow_const (2 : ℕ))).mul
        (P.my.comp (ht.prodMk measurable_snd))))
  exact (hd.pow_const (2 : ℕ)).add (he.pow_const (2 : ℕ))

end Window
end
end LSV.Interval

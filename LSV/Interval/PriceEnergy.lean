/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PriceParts
import LSV.Interval.PriceCenter
import LSV.Interval.FactorEnergy
import LSV.Interval.ScalarPairing

/-!
# Price contribution to entropy dissipation

The identity before integration in price contains one exact
derivative. Its average vanishes by the preceding integration by parts.
The quantity on the right has no division by the price gradient.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D}

def Target.current (H : Target d) (t x S : ℝ) :=
  H.ax (t,x) + d.a (t,x) + d.a (t,x) * S

namespace Family
variable (A : Family P ι) (φ : ι → InteriorTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ)

def priceWork (x y : ℝ) :=
  let z := potentialTest φ v A.scale
  (A.fibre v x).variance x y / 2 * (testDx (testDx z) (x,y) - testDx z (x,y))

def priceLoss (D : Directions d) (H : Target d) (x S y : ℝ) :=
  -((A.fibre v x).variance x y / 2) * A.tiltedCost φ v D x y +
    H.current A.t x S / 2 * A.priceScore φ v x y

theorem cost_slow {x : ℝ} (h : B.Good A.t x) : P.Slow A.t (A.tiltedCost φ v D x) :=
  ((A.priceScore_slow φ v x).add (h.growth A.ht).2.2.1).mul (A.priceScore_slow φ v x)

theorem work_average {x : ℝ} (h : B.Good A.t x) :
    (∫ y, A.priceWork φ v x y ∂(A.fibre v x).law) = d.a (A.t,x)/2 *
      (A.tiltedRate φ v D x - A.tiltedDx φ v x -
        ∫ y, d.weight A.t x (A.fibre v x).law y * A.tiltedCost φ v D x y
          ∂(A.fibre v x).law) := by
  let m := A.fibre v x
  let w := d.weight A.t x m.law
  let z := potentialTest φ v A.scale
  have hw : P.Slow A.t w := m.weight_slow B x
  have hi := m.integrable_slow (hw.mul (Potential.Slow.test P A.ht (testDx (testDx z)) x))
  have hj := m.integrable_slow (hw.mul (Potential.Slow.test P A.ht (testDx z) x))
  have hk := m.integrable_slow (hw.mul (A.cost_slow φ v h))
  rw [A.tilted_rate_centered φ v h]
  simp only [mul_add]
  rw [integral_add hi hk,add_sub_right_comm,add_sub_cancel_right]
  change _ = _ * ((∫ y, w y * testDx (testDx z) (x,y) ∂m.law) -
    ∫ y, w y * testDx z (x,y) ∂m.law)
  rw [← integral_sub hi hj,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only [priceWork,Fibre.variance,w,z,m,fibre]
  ring

include hφ in
theorem price_energy {x : ℝ} (h : B.Good A.t x) (H : Target d) (S : ℝ) :
    A.scale * (∫ y, A.priceWork φ v x y ∂(A.fibre v x).law) -
      d.a (A.t,x)/2 * A.spatial v x - A.scale/2 * A.priceCorrection φ v D H x S =
      A.scale * ∫ y, A.priceLoss φ v D H x S y ∂(A.fibre v x).law := by
  let m := A.fibre v x
  let w := d.weight A.t x m.law
  have hw : P.Slow A.t w := m.weight_slow B x
  have hi := m.integrable_slow (hw.mul (A.cost_slow φ v h))
  have hj := m.integrable_slow (A.priceScore_slow φ v x)
  have he (y : ℝ) : A.priceLoss φ v D H x S y =
      -(d.a (A.t,x)/2) * (w y * A.tiltedCost φ v D x y) +
      H.current A.t x S/2 * A.priceScore φ v x y := by
    dsimp only [priceLoss,Fibre.variance,w,m,fibre]
    ring
  simp_rw [he]
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,
    integral_const_mul,A.score_mean φ v,A.work_average φ v h,A.spatial_formula φ hφ]
  dsimp only [priceCorrection,shiftRate,shift,Target.current,w,m]
  ring

end Family
end
end LSV.Interval

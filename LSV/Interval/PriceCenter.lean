/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.TiltedPrice
import LSV.Interval.FactorScore

/-!
# Centring the price derivative under the calibrated weight

The price score H is centred under the variance tilt, not under the
original fibre. The difference of the two means is recovered by
averaging H against the original probability.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D}

theorem Fibre.weight_slow (m : Fibre P) (B : Bounds P D) (x : ℝ) :
    P.Slow m.t (d.weight m.t x m.law) := by
  change P.Slow m.t (fun y => d.V (m.t,x,y) / d.mean m.t x m.law)
  simp only [div_eq_mul_inv]
  exact (B.variance_slow m.ht x).mul (Potential.Slow.const P m.ht _)

namespace Family
variable (A : Family P ι) (φ : ι → InteriorTest d) (v : ι → ℝ)

def priceScore (x y : ℝ) := testDx (potentialTest φ v A.scale) (x,y) - A.tiltedDx φ v x

theorem priceScore_slow (x : ℝ) : P.Slow A.t (A.priceScore φ v x) :=
  (Potential.Slow.test P A.ht _ x).sub (Potential.Slow.const P A.ht _)

theorem score_mean (x : ℝ) :
    (∫ y, A.priceScore φ v x y ∂(A.fibre v x).law) = - A.shift φ v x := by
  unfold priceScore shift firstMean
  rw [integral_sub (test_integrable _ _ _) (integrable_const _),
    integral_const,probReal_univ,one_smul,neg_sub]

theorem tilted_center (B : Bounds P D) (x : ℝ) :
    (∫ y, d.weight A.t x (A.fibre v x).law y * A.priceScore φ v x y
      ∂(A.fibre v x).law) = 0 := by
  let m := A.fibre v x
  have hw : P.Slow A.t (d.weight A.t x m.law) := m.weight_slow B x
  have he : (∫ y, d.weight A.t x m.law y ∂m.law) = 1 := (m.calibrated B x).2.2
  simp only [priceScore,mul_sub]
  rw [integral_sub (m.integrable_slow (hw.mul (Potential.Slow.test P A.ht _ x)))
      ((m.integrable_slow hw).mul_const _),integral_mul_const,he,one_mul]
  exact sub_self _

def tiltedCost (D : Directions d) (x y : ℝ) :=
  (A.priceScore φ v x y + D.l (A.t,x,y)) * A.priceScore φ v x y

theorem tilted_rate_centered {x : ℝ} (h : B.Good A.t x) :
    A.tiltedRate φ v D x =
      ∫ y, d.weight A.t x (A.fibre v x).law y *
        (testDx (testDx (potentialTest φ v A.scale)) (x,y) + A.tiltedCost φ v D x y)
        ∂(A.fibre v x).law := by
  let m := A.fibre v x
  let z := potentialTest φ v A.scale
  let c := A.tiltedDx φ v x
  let w := d.weight A.t x m.law
  let u := fun y => testDx z (x,y)
  let a := fun y => D.l (A.t,x,y) + u y
  let b := fun y => a y * u y + testDx (testDx z) (x,y)
  have hw : P.Slow A.t w := m.weight_slow B x
  have hu : P.Slow A.t u := Potential.Slow.test P A.ht _ _
  have ha : P.Slow A.t a := (h.growth A.ht).2.2.1.add hu
  have hb : P.Slow A.t b := (ha.mul hu).add (Potential.Slow.test P A.ht _ _)
  have hi := m.integrable_slow (hw.mul hb)
  have hj := (m.integrable_slow (hw.mul ha)).const_mul c
  have hk := (m.integrable_slow (hw.mul (A.priceScore_slow φ v x))).const_mul c
  change (∫ y, w y * b y ∂m.law) - c * (∫ y, w y * a y ∂m.law) = _
  have hc : (∫ y, w y * A.priceScore φ v x y ∂m.law) = 0 := A.tilted_center φ v B x
  have he : (∫ y, c * (w y * A.priceScore φ v x y) ∂m.law) = 0 := by
    rw [integral_const_mul,hc,mul_zero]
  have hs : Integrable (fun y => w y * b y - c * (w y * a y)) m.law := hi.sub hj
  rw [← integral_const_mul,← integral_sub hi hj,← sub_zero (∫ y,
    w y * b y - c * (w y * a y) ∂m.law),← he,← integral_sub hs hk]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only [b,a,u,z,c,w,m,tiltedCost,priceScore]
  ring

end Family
end
end LSV.Interval

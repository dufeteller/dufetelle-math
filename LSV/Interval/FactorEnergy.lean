/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FactorParts
import LSV.Interval.GeneratorIdentity

/-!
# The two factor contributions in dissipative form

The coefficient multiplying the normalized price derivative in the
mixed term is the derivative of the whole signed covariance numerator
divided by the square root of the original variance. The correlation
need not be nonzero.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type*} [Fintype ι]

namespace Family
variable (A : Family P ι) (φ : ι → InteriorTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ) {x : ℝ} (h : B.Good A.t x)

def factorGradient (x y : ℝ) := d.eta (A.t,x,y) * A.factorScore φ v x y

def priceGradient (x c y : ℝ) :=
  sqrt ((A.fibre v x).variance x y) * (testDx (potentialTest φ v A.scale) (x,y) - c)

include hφ h in
theorem diagonal_energy :
    (∫ y, d.b (A.t,x,y) * A.factorScore φ v x y +
      (1/2:ℝ) * (d.eta (A.t,x,y)^2 * A.factorSlope φ v x y) ∂(A.fibre v x).law) =
    ∫ y, -(1/2:ℝ) * (A.factorGradient φ v x y)^2 +
      A.factorGradient φ v x y * D.drift (A.t,x,y) ∂(A.fibre v x).law := by
  let f := A.fibre v x
  have hg := A.factorScore_slow φ v x
  obtain ⟨hb,he,_,_,_⟩ := B.basic_growth A.ht x
  have hi := f.integrable_slow (hb.mul hg)
  have hj := f.integrable_slow (he.mul (A.factorSlope_slow φ v x))
  have hk := f.integrable_slow (((h.growth A.ht).2.2.2.1.add (hg.mul he)).mul hg)
  rw [integral_add hi (hj.const_mul _),integral_const_mul,
    A.diagonal_parts φ hφ v h,mul_neg,← neg_mul,← integral_const_mul,
    ← integral_add hi (hk.const_mul _)]
  apply integral_congr_ae
  filter_upwards [f.supported] with y hy
  have hn := (d.eta_pos _ A.ht x _ hy).ne'
  simp only [factorGradient,Directions.drift]
  field_simp
  ring

include hφ h in
theorem mixed_energy (H : Target d) (c : ℝ) :
    (∫ y, d.rho (A.t,x,y) * d.eta (A.t,x,y) * sqrt ((A.fibre v x).variance x y) *
      testDy (testDx (potentialTest φ v A.scale)) (x,y) ∂(A.fibre v x).law) =
    -(∫ y, A.priceGradient φ v x c y *
      (D.mixed (A.t,x,y) + d.rho (A.t,x,y) * A.factorGradient φ v x y) ∂(A.fibre v x).law) := by
  let f := A.fibre v x
  let a := sqrt (d.a (A.t,x)) / sqrt (d.mean A.t x f.law)
  have hw (y : ℝ) : sqrt (f.variance x y) = a * sqrt (d.V (A.t,x,y)) := by
    have ha := H.amin_pos.le.trans (H.bounds _ A.ht x).1
    have hm : 0 ≤ d.mean A.t x f.law := (f.calibrated B x).2.1.le
    change sqrt (d.a (A.t,x) * (d.V (A.t,x,y) / d.mean A.t x f.law)) = _
    rw [sqrt_mul ha,sqrt_div' _ hm]
    unfold a
    ring
  have he := congrArg (a * ·) (A.mixed_parts φ hφ v h c)
  simp only [mul_neg,← integral_const_mul] at he
  refine Eq.trans ?_ (he.trans (congrArg Neg.neg ?_))
  · apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only
    rw [hw]
    ring
  · apply integral_congr_ae
    filter_upwards [f.supported] with y hy
    have hn := (sqrt_pos.mpr (d.V_pos _ A.ht x y hy)).ne'
    simp only [priceGradient,factorGradient,Directions.mixed]
    rw [hw]
    field_simp

end Family
end
end LSV.Interval

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FactorScore
import LSV.Interval.FactorGrowth

/-!
# The two integrations by parts in the factor variable

Apply the product rule to the entire diffusion coefficient at once.
In the mixed term the additive centering is arbitrary since it is
constant on the fibre. In particular no derivative of this centering
or of the conditional denominator enters.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type*} [Fintype ι]

theorem Fibre.weighted_parts (f : Fibre P) {g a b v w : ℝ → ℝ}
    (hu : SectionDerivative d.I f.u (fun y => f.u y * g y))
    (hg : P.Slow f.t g) (ha : P.Slow f.t a) (hb : P.Slow f.t b)
    (hv : P.Slow f.t v) (hw : P.Slow f.t w)
    (ha' : SectionDerivative d.I a b) (hv' : SectionDerivative d.I v w) :
    (∫ y, a y * w y ∂f.law) = -(∫ y, (b y + g y * a y) * v y ∂f.law) := by
  have he := f.parts hu hg (ha.mul hv) ((hb.mul hv).add (ha.mul hw)) (ha'.mul hv')
  rw [integral_add (f.integrable_slow (hb.mul hv)) (f.integrable_slow (ha.mul hw))] at he
  simp only [add_mul,mul_assoc]
  rw [integral_add (f.integrable_slow (hb.mul hv)) (f.integrable_slow (hg.mul (ha.mul hv)))]
  linarith

namespace Family
variable (A : Family P ι) (φ : ι → InteriorTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ) {x : ℝ}
  (h : B.Good A.t x)

include hφ h in
theorem diagonal_parts :
    (∫ y, d.eta (A.t,x,y)^2 * A.factorSlope φ v x y ∂(A.fibre v x).law) =
      -(∫ y, (D.aY (A.t,x,y) + A.factorScore φ v x y * d.eta (A.t,x,y)^2) *
        A.factorScore φ v x y ∂(A.fibre v x).law) :=
  (A.fibre v x).weighted_parts (A.factor_density_section φ hφ v x)
    (A.factorScore_slow φ v x) (B.basic_growth A.ht x).2.1 (h.growth A.ht).2.2.2.1
    (A.factorScore_slow φ v x) (A.factorSlope_slow φ v x) h.1 (A.factorScore_section φ v x)

include hφ h in
theorem mixed_parts (c : ℝ) :
    (∫ y, d.rho (A.t,x,y) * d.eta (A.t,x,y) * sqrt (d.V (A.t,x,y)) *
      testDy (testDx (potentialTest φ v A.scale)) (x,y) ∂(A.fibre v x).law) =
    -(∫ y, (D.kY (A.t,x,y) + A.factorScore φ v x y *
        (d.rho (A.t,x,y) * d.eta (A.t,x,y) * sqrt (d.V (A.t,x,y)))) *
      (testDx (potentialTest φ v A.scale) (x,y) - c) ∂(A.fibre v x).law) := by
  let z := testDx (potentialTest φ v A.scale)
  have he : SectionDerivative d.I (fun y => z (x,y) - c) (fun y => testDy z (x,y)) :=
    d.section_C1 (fun y _ => (testDy_spec z x y).sub_const c)
      ((testDy z).property.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨_,_,hη,hV,hρ⟩ := B.basic_growth A.ht x
  exact (A.fibre v x).weighted_parts (A.factor_density_section φ hφ v x)
    (A.factorScore_slow φ v x) ((hρ.mul hη).mul hV) (h.growth A.ht).2.2.2.2
    ((Potential.Slow.test P A.ht z x).sub (Potential.Slow.const P A.ht c))
    (Potential.Slow.test P A.ht (testDy z) x) h.2.1 he

end Family
end
end LSV.Interval

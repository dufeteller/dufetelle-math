/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.BalanceLimits
import LSV.Interval.SpatialTest
import LSV.Interval.FactorScore

/-!
# Multiplication of a planar test by a smooth factor cutoff

The first-order coefficient contains the full mixed covariance, since
both symmetric entries contribute. All four coefficients of the
product identity are integrable before the logarithmic estimate.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

namespace Model
variable (d : Model) (p : Cylinder → ℝ) (f : smoothCompactTests)

def planar (w : Point) :=
  d.b w * testDy f w.2 + d.eta w^2 / 2 * testDy (testDy f) w.2 +
    (d.variance p w / 2 * testDx (testDx f) w.2 - d.variance p w / 2 * testDx f w.2) +
    d.cross p w * testDy (testDx f) w.2

def transport (w : Point) :=
  d.b w * f w.2 + d.eta w^2 * testDy f w.2 + d.cross p w * testDx f w.2

def curvature (w : Point) := d.eta w^2 / 2 * f w.2

end Model

theorem InteriorEquation.products (h : InteriorEquation P μ Q p C) (f : smoothCompactTests) :
    Integrable (d.planar p f) (d.occupation p) ∧
    Integrable (d.transport p f) (d.occupation p) ∧
    Integrable (d.curvature f) (d.occupation p) := by
  obtain ⟨hv,hb,he,hc⟩ := h.coefficients
  have aux {a : Point → ℝ} (ha : Integrable a (d.occupation p)) (g : smoothCompactTests) :
      Integrable (fun w => a w * g w.2) (d.occupation p) := by
    obtain ⟨M,hM⟩ := g.property.2.exists_bound_of_continuous g.property.1.continuous
    exact ha.mul_bdd (g.property.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun w => hM w.2)
  exact ⟨(((aux hb (testDy f)).fun_add (aux (he.div_const 2) (testDy (testDy f)))).fun_add
    ((aux (hv.div_const 2) (testDx (testDx f))).sub
      (aux (hv.div_const 2) (testDx f)))).fun_add (aux hc (testDy (testDx f))),
    ((aux hb f).fun_add (aux he (testDy f))).fun_add (aux hc (testDx f)),aux (he.div_const 2) f⟩

namespace InteriorTest
variable (f : smoothCompactTests) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
  (hs : tsupport k ⊆ d.I)

def product (f : smoothCompactTests) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hs : tsupport k ⊆ d.I) : InteriorTest d where
  φ := ⟨fun z => k z.2 * f z,(hk.comp contDiff_snd).mul f.property.1,f.property.2.mul_left⟩
  inside := by
    have hc : IsClosed (Prod.snd ⁻¹' tsupport k : Set (ℝ × ℝ)) :=
      (isClosed_tsupport _).preimage continuous_snd
    intro z hz
    refine hs (show z ∈ Prod.snd ⁻¹' tsupport k from closure_minimal ?_ hc hz)
    intro w hw
    apply subset_tsupport
    exact fun he => hw (by simp only [he,zero_mul])

theorem product_action (p : Cylinder → ℝ) (w : Point) :
    (product f hk hs).action p w =
      k w.2.2 * d.planar p f w + deriv k w.2.2 * d.transport p f w +
      deriv (deriv k) w.2.2 * d.curvature f w := by
  let g := product f hk hs
  have hd (y : ℝ) := (hk.differentiable (by simp) y).hasDerivAt
  have hd' (y : ℝ) := ((contDiff_infty_iff_deriv.mp hk).2.differentiable (by simp) y).hasDerivAt
  have hx (x y : ℝ) : g.dx.φ (x,y) = k y * testDx f (x,y) :=
    (testDx_spec g.φ x y).unique ((testDx_spec f x y).const_mul (k y))
  have hy (x y : ℝ) : g.dy.φ (x,y) = deriv k y * f (x,y) + k y * testDy f (x,y) :=
    (testDy_spec g.φ x y).unique ((hd y).mul (testDy_spec f x y))
  have hxx (x y : ℝ) : g.dx.dx.φ (x,y) = k y * testDx (testDx f) (x,y) := by
    have he := testDx_spec g.dx.φ x y
    simp only [hx] at he
    exact he.unique ((testDx_spec (testDx f) x y).const_mul (k y))
  have hxy (x y : ℝ) : g.dx.dy.φ (x,y) =
      deriv k y * testDx f (x,y) + k y * testDy (testDx f) (x,y) := by
    have he := testDy_spec g.dx.φ x y
    simp only [hx] at he
    exact he.unique ((hd y).mul (testDy_spec (testDx f) x y))
  have hyy (x y : ℝ) : g.dy.dy.φ (x,y) =
      deriv (deriv k) y * f (x,y) + deriv k y * testDy f (x,y) +
      (deriv k y * testDy f (x,y) + k y * testDy (testDy f) (x,y)) := by
    have he := testDy_spec g.dy.φ x y
    simp only [hy] at he
    exact he.unique (((hd' y).mul (testDy_spec f x y)).add
      ((hd y).mul (testDy_spec (testDy f) x y)))
  rcases w with ⟨t,x,y⟩
  change g.action p (t,x,y) = _
  simp only [action,Model.planar,Model.transport,Model.curvature,hx,hy,hxx,hxy,hyy]
  ring

end InteriorTest
end
end LSV.Interval

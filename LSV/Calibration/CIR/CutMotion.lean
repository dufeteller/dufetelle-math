/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootIncrement

/-!
# The norm contraction (8.4) in integrated difference form
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}

open Physical
variable {z : ℝ × ℝ}

variable {L} {S : Strip D} {a : ℝ → ℝ} {t x u : ℝ}


theorem cut_contraction (ax : L.Fibre (t,x)) (au : L.Fibre (t,u)) (hr : 0 < r) :
    (L.cut r (t,x) - L.cut r (t,u))^2 ≤
      ∫ y, L.increment (multiplier P r) t x u y ∂ray := by
  let f (x y : ℝ) := L.root .price ((t,x),y)
  let k := multiplier P r
  let b (y : ℝ) := k y * f x y * f u y
  have hm (x : ℝ) : Measurable (f x) :=
    (L.root_measurable .price).comp (measurable_const.prodMk measurable_id)
  have mb : Measurable b := ((multiplier_measurable P r).mul (hm x)).mul (hm u)
  obtain ⟨hb,hc⟩ := integral_product_bound (ax.cut_integrable hr) (au.cut_integrable hr)
    mb.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hn := (multiplier_bounds P hr hy).1
      refine ⟨mul_nonneg hn (sq_nonneg _),mul_nonneg hn (sq_nonneg _),?_⟩
      unfold b f k
      exact le_of_eq (by ring))
  rw [← ax.cut_square hr,← au.cut_square hr,← mul_pow] at hc
  have hh := le_of_sq_le_sq hc (show 0 ≤ L.cut r (t,x) * L.cut r (t,u) from
    mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  have he : L.increment k t x u = fun y =>
      k y*f x y^2 + k y*f u y^2 - 2*b y := by
    funext y
    unfold increment b f
    ring
  change _ ≤ ∫ y, L.increment k t x u y ∂ray
  simp only [he,k,f]
  rw [integral_sub (f := fun y => multiplier P r y*L.root .price ((t,x),y)^2 +
      multiplier P r y*L.root .price ((t,u),y)^2) ((ax.cut_integrable hr).add (au.cut_integrable hr)) (hb.const_mul 2),
    integral_add (ax.cut_integrable hr) (au.cut_integrable hr),integral_const_mul,
    ← ax.cut_square hr,← au.cut_square hr]
  linarith

structure Control (L : F.Limit) (S : Strip D) (r : ℝ) (W : ℝ × ℝ → ℝ) : Prop where
  measurable : Measurable W
  positive : ∀ z, 0 ≤ W z
  integrable : Integrable W S.area
  motion : ∃ R : ℝ × ℝ → Prop, (∀ᵐ z ∂S.area, R z) ∧
    ∀ t x u : ℝ, (t,x) ∈ S.box → (t,u) ∈ S.box → R (t,x) → R (t,u) →
      (L.cut r (t,x) - L.cut r (t,u))^2 ≤ |x-u| * Strip.line W t x u

theorem Energy.control (h : L.Energy .price m G) (hr : 0 < r)
    (hi : Integrable (fun z => multiplier P r z.2 * G z^2) (S.area.prod ray)) :
    L.Control S r (slopeField (multiplier P r) G) := by
  have ha := multiplier_measurable P r
  have hn := fun y hy => (multiplier_bounds P hr (y := y) hy).1
  refine ⟨slopeField_measurable ha h.weak.measurable,slopeField_nonneg hn _,
    hi.integral_prod_left,?_⟩
  let R (z : ℝ × ℝ) := L.AtPrice G z ∧ L.validLine S G z.1 ∧
    Integrable (fun w : ℝ × ℝ => multiplier P r w.2 * G ((z.1,w.1),w.2)^2) (S.space.prod ray)
  refine ⟨R,?_,?_⟩
  · exact (h.at_price S).and (Measure.quasiMeasurePreserving_fst.ae
      ((h.valid S).and (price_slices hi)))
  intro t x u hx hu ax au
  exact (cut_contraction ax.1.fibre au.1.fibre hr).trans
    (validLine.increment_cost ax.2.1 hx.2 hu.2 ax.1 au.1 ha hn ax.2.2).2
end Limit

end Sequence

end
end LSV.Calibration.CIR

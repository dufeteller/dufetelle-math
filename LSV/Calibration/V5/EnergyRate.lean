/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.GeneratorWork

/-!
# The conditional identity underlying (43) and (45)

Before integration against the scalar law there is a correction term.
Its expectation vanishes also for a merely Lipschitz target.
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (v : ι → ℝ)
  (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  {B : Bounds P D}

def timePart (x : ℝ) :=
  2*A.t*(∫ y, log (A.density (A.input v x) y) ∂A.law (A.input v x)) +
    A.L*(∫ y, P.Ut (A.t,y) ∂A.law (A.input v x))

def scalarPart (x : ℝ) :=
  d.a (A.t,x)/2 * (deriv (deriv (A.deviation v)) x - deriv (A.deviation v) x)

def supply (x : ℝ) :=
  (∑ i, v i * A.generator (φ i) (A.input v x)) + A.timePart v x - A.scalarPart v x

include hL hφ in
theorem supply_identity (H : Target d) {x : ℝ} (h : B.Good A.t x) (S : ℝ) :
    A.supply φ v x = A.energyRate φ (A.input v x) D (d.ax (A.t,x)) S +
      A.scale/2 * A.correction φ v D x S := by
  have hw := A.work_identity φ hφ hL H (B := B) (z := A.input v x) h (d.ax (A.t,x)) S
  have hp := A.price_energy φ hφ v hL h S
  have hg := A.generator_work φ hL B H (A.input v x)
  unfold supply timePart scalarPart energyRate
  rw [hw]
  dsimp only [input,scale] at hp hg ⊢
  linarith only [hp,hg]

variable {Q : ℝ → ProbabilityMeasure ℝ}

include hL hφ in
theorem energy_rate_average (q : Interval.PriceDensity d.T Q)
    (H : Target d) (h : B.PriceTime A.t) {S : ℝ → ℝ}
    (hq : SectionDerivative univ (fun x => q.q (A.t,x)) (fun x => q.q (A.t,x) * S x))
    (hi : Integrable (A.supply φ v) (Q A.t : Measure ℝ)) :
    let F := fun x => A.energyRate φ (A.input v x) D (d.ax (A.t,x)) (S x)
    Integrable F (Q A.t : Measure ℝ) ∧
      (∫ x, F x ∂(Q A.t : Measure ℝ)) = ∫ x, A.supply φ v x ∂(Q A.t : Measure ℝ) := by
  obtain ⟨hr,he⟩ := A.price_parts φ hφ v hL q H h hq
  have ha : (Q A.t : Measure ℝ) ≪ volume := by
    rw [← q.law A.t A.ht]
    exact withDensity_absolutelyContinuous _ _
  have hh : (fun x => A.energyRate φ (A.input v x) D (d.ax (A.t,x)) (S x)) =ᵐ[(Q A.t : Measure ℝ)]
      fun x => A.supply φ v x - A.scale/2 * A.correction φ v D x (S x) := by
    filter_upwards [ha.ae_le h.1] with x hx
    rw [A.supply_identity φ hφ v hL H hx (S x),add_sub_cancel_right]
  refine ⟨(hi.sub (hr.const_mul (A.scale/2))).congr hh.symm,?_⟩
  rw [integral_congr_ae hh,integral_sub hi (hr.const_mul _),integral_const_mul,he,mul_zero,
    sub_zero]

end Stage
end
end LSV.Calibration.V5

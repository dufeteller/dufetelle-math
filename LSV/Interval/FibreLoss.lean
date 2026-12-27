/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PriceEnergy
import LSV.Interval.DissipationForm

/-!
# Dissipative terms on a single conditional law

All products are integrable before adding the three parts. The terms
involving the price score are left in polynomial form until the
coercivity estimate, so there is no need to estimate the reciprocal
of the instantaneous volatility in the identity itself.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D}

theorem Fibre.variance_pos (m : Fibre P) (B : Bounds P D) (H : Target d)
    (x : ℝ) {y : ℝ} (hy : y ∈ d.I) : 0 < m.variance x y :=
  mul_pos (H.amin_pos.trans_le (H.bounds _ m.ht x).1)
    (div_pos (d.V_pos _ m.ht x y hy) (m.calibrated B x).2.1)

theorem Fibre.slow_variance (m : Fibre P) (B : Bounds P D) (x : ℝ) :
    P.Slow m.t (m.variance x) := (m.weight_slow B x).const_mul m.ht _

theorem Fibre.slow_sqrt (m : Fibre P) (B : Bounds P D) (H : Target d) (x : ℝ) :
    P.Slow m.t (fun y => sqrt (m.variance x y)) :=
  Potential.Slow.of_sq m.ht (m.slow_variance B x).measurable.sqrt (m.slow_variance B x)
    (d.ae_factor.mono fun _ hy => (sq_sqrt (m.variance_pos B H x hy).le).le)

namespace Family
variable (A : Family P ι) (φ : ι → InteriorTest d) (v : ι → ℝ)

def centeredGradient (x : ℝ) := A.priceGradient φ v x (A.tiltedDx φ v x)

def factorLoss (D : Directions d) (x y : ℝ) :=
  -(1/2:ℝ) * (A.factorGradient φ v x y)^2 +
    A.factorGradient φ v x y * D.drift (A.t,x,y)

def crossLoss (D : Directions d) (x y : ℝ) :=
  A.centeredGradient φ v x y *
    (D.mixed (A.t,x,y) + d.rho (A.t,x,y) * A.factorGradient φ v x y)

def entropyLoss (D : Directions d) (H : Target d) (x S y : ℝ) :=
  A.priceLoss φ v D H x S y + A.factorLoss φ v D x y - A.crossLoss φ v D x y

def dissipation (x y : ℝ) :=
  (A.centeredGradient φ v x y)^2 + (A.factorGradient φ v x y)^2

theorem gradient_slow (B : Bounds P D) (H : Target d) (x : ℝ) :
    P.Slow A.t (A.centeredGradient φ v x) ∧ P.Slow A.t (A.factorGradient φ v x) ∧
    P.Slow A.t (A.dissipation φ v x) := by
  have hp : P.Slow A.t (A.centeredGradient φ v x) :=
    ((A.fibre v x).slow_sqrt B H x).mul (A.priceScore_slow φ v x)
  have hg := (B.basic_growth A.ht x).2.2.1.mul (A.factorScore_slow φ v x)
  exact ⟨hp,hg,hp.sq.add hg.sq⟩

theorem loss_slow {x : ℝ} (h : B.Good A.t x) (H : Target d) (S : ℝ) :
    P.Slow A.t (A.priceLoss φ v D H x S) ∧ P.Slow A.t (A.factorLoss φ v D x) ∧
    P.Slow A.t (A.crossLoss φ v D x) := by
  obtain ⟨hp,hg,_⟩ := A.gradient_slow φ v B H x
  obtain ⟨hd,hk,_⟩ := h.growth A.ht
  have hn : P.Slow A.t (fun y => -((A.fibre v x).variance x y / 2)) := by
    rw [show (fun y => -((A.fibre v x).variance x y / 2)) =
      (fun y => -(1/2:ℝ) * (A.fibre v x).variance x y) by funext y; ring]
    exact ((A.fibre v x).slow_variance B x).const_mul A.ht _
  exact ⟨(hn.mul (A.cost_slow φ v h)).add ((A.priceScore_slow φ v x).const_mul A.ht _),
    (hg.sq.const_mul A.ht _).add (hg.mul hd),
    hp.mul (hk.add ((B.basic_growth A.ht x).2.2.2.2.mul hg))⟩

theorem loss_integral {x : ℝ} (h : B.Good A.t x) (H : Target d) (S : ℝ) :
    Integrable (A.entropyLoss φ v D H x S) (A.fibre v x).law ∧
    (∫ y, A.entropyLoss φ v D H x S y ∂(A.fibre v x).law) =
      (∫ y, A.priceLoss φ v D H x S y ∂(A.fibre v x).law) +
      (∫ y, A.factorLoss φ v D x y ∂(A.fibre v x).law) -
      ∫ y, A.crossLoss φ v D x y ∂(A.fibre v x).law := by
  let m := A.fibre v x
  obtain ⟨hp,hg,hc⟩ := A.loss_slow φ v h H S
  refine ⟨m.integrable_slow ((hp.add hg).sub hc),?_⟩
  unfold entropyLoss
  rw [integral_sub (m.integrable_slow (hp.add hg)) (m.integrable_slow hc),
    integral_add (m.integrable_slow hp) (m.integrable_slow hg)]

end Family
end
end LSV.Interval

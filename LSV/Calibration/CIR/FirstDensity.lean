/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorDays
import LSV.Calibration.CIR.JointPaths

/-!
# Absolute continuity of the joint occupation with only a first factor moment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

open Compensation (Site)
open Rigidity (Admissible)
open Young (R S draw sizeBiased)
open V5 (dx dy)
open LSV.Interval (point Point measurable_point)
open FirstMoment.Projection (v mixed timesId multiplier)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)
  (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))

open InteriorDensity (Cell slab target)

open V5.Tests (value)
open Compensation (times)
open scoped ContDiff

open InteriorDensity (Dynamics Window avg)
variable {R : ℝ} (W : Window P R)


include hi in
theorem absolute_continuity : L.spaceTime ≪ (D.model P).cylinder := by
  have hQ : V5.PriceEquation D.a D.T ((D.target P).prices μ) :=
    Classical.choose_spec ((D.target P).coupling μ)
  obtain ⟨q⟩ := LSV.Interval.priceDensity_of_kernel
    ((D.target P).elliptic.kernel D.pos.le) ((D.target P).gaussian hQ)
  obtain ⟨K,hK⟩ := L.days hi q
  let J := L.dynamics hi
  let w := fun i : ℕ => (Window.exhaust P i.unpair.1 i.unpair.2).mass J
  refine L.remove_weights (w := w) (fun i => ?_) ?_ (fun i => ?_)
  · exact ((Window.exhaust P i.unpair.1 i.unpair.2).dmass J).meas.comp
      (measurable_id.prodMk (measurable_const (a := (0 : Cell))))
  · filter_upwards [L.occupation_mem] with p hp
    obtain ⟨k,n,hn⟩ := Window.cover P p.2.1 hp.2
    have ha := D.H.positive.trans_le (D.H.bounds p.1 (Ioc_subset_Icc_self hp.1) p.2.1).1
    have hx : 0 < J.a p := div_pos (mul_pos ha hp.2) (L.M_pos hi _)
    refine ⟨Nat.pair k n,?_⟩
    change 0 < (fun q : ℕ × ℕ => (Window.exhaust P q.1 q.2).mass J p) (Nat.unpair (Nat.pair k n))
    rw [Nat.unpair_pair]
    dsimp only [Window.mass,Window.base]
    rw [show (Window.exhaust P k n).weight p.2 = 1 from hn,mul_one]
    exact mul_pos hp.1.1 (sqrt_pos_of_pos hx)
  · let U := Window.exhaust P i.unpair.1 i.unpair.2
    exact U.ac J hK (L.avg_reg hi U) (L.avg_rate hi U)

include hi in
theorem paths (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ))) :
    ∃ (B : Reference D P μ) (H : B.Curve) (Q : ProbabilityMeasure (Paths D.T)),
      H.ν = L.law ∧ H.p = L.density ∧ H.WeakSolution Q :=
  L.paths_of_ac hi (L.absolute_continuity hi) hx

end Young

/-- Theorem 1(i), with arbitrary initial dependence, no Feller condition and no
higher factor moment. The weak solution includes an occupation density and a
true price martingale. -/
theorem theorem_one_i (D : Market) (P : Parameters)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∃ (B : Reference D P μ) (H : B.Curve) (Q : ProbabilityMeasure (Paths D.T)),
      H.WeakSolution Q := by
  obtain ⟨F⟩ := steps D P hx hy
  obtain ⟨L⟩ := young_limit F hy hi
  obtain ⟨B,H,Q,_,_,hw⟩ := L.paths hi hx
  exact ⟨B,H,Q,hw⟩

end FirstMoment

end
end LSV.Calibration.CIR

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GradientLimit
import LSV.Calibration.CIR.RootDerivatives
import LSV.Calibration.CIR.InteriorParts

/-!
# Distributional identification and energy of the two limiting roots
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


open LSV.Interval (Cylinder Model)

structure Axis.Weak (i : Axis) (D : Market) (P : Parameters) (u v : Cylinder → ℝ) : Prop where
  measurable : Measurable v
  identity : ∀ g : Probe D i,
    Integrable (fun z => v z*g.f z) (D.model P).cylinder ∧
    Integrable (fun z => u z*g.df z) (D.model P).cylinder ∧
    (∫ z, v z*g.f z ∂(D.model P).cylinder) = -(∫ z, u z*g.df z ∂(D.model P).cylinder)

def RootEnergy (D : Market) (P : Parameters) (q : ℝ × ℝ → ℝ)
    (p : Cylinder → ℝ) (a : ℕ) (m : Mode) (K : ℝ) : Prop :=
  ∀ i : Axis, ∃ G : Cylinder → ℝ, i.Weak D P (i.root P q p) G ∧
    Integrable (fun z => i.weight P q a m z*G z^2) (D.model P).cylinder ∧
    (∫ z, i.weight P q a m z*G z^2 ∂(D.model P).cylinder) ≤ K


open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)


theorem root_energy_of_spend {K : ℝ} (hk : 0 < K)
    (hs : ∀ n, (∫ t in Ioc 0 D.T, F.spend (L.σ n) t) ≤ K) :
    RootEnergy D P F.q.q L.p F.m F.U.mode K := by
  intro i
  obtain ⟨G,hm,hi,hb,hl⟩ := L.gradient_limit_of_spend i hk hs
  refine ⟨G,⟨hm,fun g => ?_⟩,hi,hb⟩
  obtain ⟨hj,hj',hu⟩ := hl g.f g.left
  obtain ⟨hk,hk',hv⟩ := L.root_pairing i g.right
  refine ⟨hj',hk',tendsto_nhds_unique hu ?_⟩
  exact (hv.neg.mono_left (Ultrafilter.of_le atTop)).congr' (Eventually.of_forall fun n =>
    (g.parts P (F.root_derivatives (L.σ n) i) (hj n) (hk n)).symm)

theorem root_energy : RootEnergy D P F.q.q L.p F.m F.U.mode F.K :=
  L.root_energy_of_spend F.bound_pos (fun _ => (F.split_bound _ D.terminal).2.2)

end Limit

end Sequence

end
end LSV.Calibration.CIR

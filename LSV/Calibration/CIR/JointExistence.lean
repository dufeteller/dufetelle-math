/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.JointEvolution

/-!
# Existence of a calibrated measure-valued curve with only the first initial factor moment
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


/-- Eulerian formulation on the full plane. The conditional kernel is
specified on the price occupation measure. Tests may meet the boundary. -/
structure Evolution (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) where
  law : ℝ → ProbabilityMeasure (ℝ × ℝ)
  continuous : Continuous law
  start : law 0 = μ
  lives : ∀ t, ∀ᵐ w ∂(law t : Measure (ℝ × ℝ)), 0 ≤ w.2
  positive : ∀ t ∈ Ioc 0 D.T, ∀ᵐ w ∂(law t : Measure (ℝ × ℝ)), 0 < w.2
  price : ∀ t ∈ Icc 0 D.T, (law t).map Prod.fst = (D.target P).prices μ t
  K : Kernel Site ℝ
  markov : IsMarkovKernel K
  M : Site → ℝ
  meas : Measurable M
  pos : ∀ z, 0 < M z
  integrable : Integrable M (base D P μ)
  disintegrate : base D P μ ⊗ₘ K =
    ((D.model P).clock ⊗ₘ narrowContinuousKernel law continuous).map cylinderPoint
  calibrated : ∀ᵐ z ∂base D P μ, Integrable id (K z) ∧ (∫ y, y ∂K z) = M z
  rate : ∀ φ : smoothCompactTests, Integrable
    (fun z : Cylinder => Joint.raw D P φ z.1 (M z.1) z.2) (base D P μ ⊗ₘ K)
  balance : ∀ (φ : smoothCompactTests) (t : ℝ), t ∈ Icc 0 D.T →
    V5.Tests.value φ (law t) = V5.Tests.value φ μ +
      ∫ s in Ioc 0 t, ∫ w, Joint.raw D P φ (s,w.1) (M (s,w.1)) w.2 ∂(law s : Measure (ℝ × ℝ))

def Young.asEvolution {F : ∀ n, Step D P μ n} (L : Young F)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) : Evolution D P μ where
  law := L.law
  continuous := L.continuous
  start := L.start
  lives := L.lives
  positive _ ht := L.toNarrow.positive ht
  price _ ht := L.toNarrow.price ht
  K := L.barycentre
  markov := inferInstance
  M := L.M hi
  meas := L.M_meas hi
  pos := L.M_pos hi
  integrable := L.M_int hi
  disintegrate := L.barycentre_eq
  calibrated := (L.conditional_int hi).and (L.conditional_mean hi)
  rate φ := by
    rw [L.barycentre_eq]
    exact L.action_int hi φ
  balance φ _ ht := L.time_balance hi φ ht

theorem joint_existence (D : Market) (P : Parameters)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    Nonempty (Evolution D P μ) := by
  obtain ⟨F⟩ := steps D P hx hy
  obtain ⟨L⟩ := young_limit F hy hi
  exact ⟨L.asEvolution hi⟩


end FirstMoment

end
end LSV.Calibration.CIR

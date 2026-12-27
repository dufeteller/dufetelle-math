/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingEvolution
import LSV.Calibration.CIR.CouplingObstruction

/-!
# Proposition 4. Both prescribed marginals and the weighted energy do not imply comparison
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open Layer (gamma shrink gamma_pos)
open Wave (base base_pos cut cut_range)
namespace Coupling
variable {ν δ a b d s r t x y p B K : ℝ}

variable (hν : ν ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)


/-- The witness is explicit. The market has unit local variance and zero
correlation. The gamma rate is one. All three obstructions hold on the
same strip [1/2,1] × [-1,1]. -/
structure Obstruction (ν : ℝ) : Prop where
  market : ∃ Q : ℝ → ProbabilityMeasure ℝ, V5.PriceEquation (fun _ => 1) 1 Q ∧
    ∀ t ∈ Icc (0:ℝ) 1, V5.SliceLaw (Q t) (fun x => base (t,x))
  jointLaw : ∀ t ∈ Icc (0:ℝ) 1, Wave.JointLaw base (U ν) t
  marginal : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, (∫ x, joint ν t (x,y)) = gamma ν y
  equilibrium : ∀ y, 0 < y → HasDerivAt (fun z => z*gamma ν z) ((ν-y)*gamma ν y) y
  mean : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, Wave.mean (U ν) (t,x) = M ν t x ∧
    M ν t x ∈ Icc (ν/2) (2*ν)
  moments : ∀ t ∈ Icc (0:ℝ) 1, ∀ p : ℝ, 0 < ν+p →
    Integrable (fun z => joint ν t z*z.2^p) (volume.prod ray) ∧
    (∫ z, joint ν t z*z.2^p ∂volume.prod ray) = Gamma (ν+p)/Gamma ν
  entropyBound : ∀ t ∈ Icc (0:ℝ) 1, Integrable (fun x => base (t,x)*entropy ν (t,x)) ∧
    (∫ x, base (t,x)*entropy ν (t,x)) ≤ 2*ν+2+|log (Gamma ν)|+4*1
  roots : ∀ t ∈ Icc (0:ℝ) 1, ∀ x y, 0 < y →
    DifferentiableAt ℝ (fun z => Wave.hRoot (U ν) (t,z) y) x ∧
    DifferentiableAt ℝ (Wave.vRoot ν (U ν) (t,x)) y ∧
    cost ν (t,x) y = y/(1+y) * Wave.rootCost ν (U ν) (t,x) y
  energy : (∀ t ∈ Icc (0:ℝ) 1, ∀ x, Integrable (cost ν (t,x)) ray) ∧
    (∀ t ∈ Icc (0:ℝ) 1, Integrable (fun x => base (t,x)*D ν (t,x))) ∧
    IntegrableOn (fun t => t^2*daily ν t) (Icc (0:ℝ) 1)
  compensated : ¬ Compensation ν
  boundary : ¬ MassBound ν
  price : ¬ Approximable ν
  evolution : ¬ ContinuousMoments ν

/-- Proposition 4, including ν = 1. A smooth test rules out even a
continuous representative for the auxiliary joint moments. -/
theorem proposition_four (h : ν ∈ Ioc (0:ℝ) 1) : Obstruction ν where
  market := Wave.reference
  jointLaw := fun _ h' => prob h h'
  marginal := fun _ h' y => (factor h' ν y).2
  equilibrium := fun _ hy => stationary ν hy
  mean := fun t h' x => ⟨(conditional_mean h t x).2,M_range h h' x⟩
  moments := fun _ h' _ hp => powers h h' hp
  entropyBound := fun _ h' => entropy_bound h h'
  roots := fun _ h' x _ hy => ⟨(horizontal h h' x hy).differentiableAt,
    (vertical h h' x hy).differentiableAt,identification h h' x hy⟩
  energy := weighted_energy h
  compensated := no_compensation h
  boundary := no_mass_bound h
  price := no_approximation h
  evolution := no_evolution h

end Coupling

end
end LSV.Calibration.CIR

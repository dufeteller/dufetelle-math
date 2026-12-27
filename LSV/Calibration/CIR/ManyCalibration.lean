/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ManyMasses

/-!
# Local chain rule for homogeneous increments of the CIR conditional masses
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open Chain (area line spanTime row smear rate Pulse)
variable {c d L : ℝ} {ι : Type} [Fintype ι] (s : ι → ℕ) {o : ι}


open Chain.Many (dot correction)

theorem mass_balance (ho : s o = 0) (H : Interior D c d) (hw : Integrable U.burden U.law)
    {ψ η χ : Field} (T : Pulse c d K L ψ η χ)
    {φ : (ι → ℝ) → ℝ} {α : ι → (ι → ℝ) → ℝ} {M : ℝ}
    (hs : Chain.Many.Law (fun _ => 1/3) (fun i => cap P (s i)) M o φ α)
    (hm : ∀ i, Measurable (α i))
    (hd : ∀ i, ContDiffOn ℝ 1 (α i) (Icc (fun _ => 1/3) (fun i => cap P (s i))))
    {A W : ι → Field}
    (hv : ∀ i, Chain.Many.Witness c d (α i) (U.vectorRep s) (A i) (W i))
    (hi : ∀ i, Integrable (fun z => A i z*U.densityMass (s i) z) (area c d) ∧
      Integrable (fun z => A i z*U.densityFlow (s i) z) (area c d) ∧
      Integrable (fun z => A i z*U.densitySource (s i) z) (area c d) ∧
      Integrable (fun z => W i z*U.densityFlow (s i) z) (area c d)) :
    let a := Chain.tested ψ η χ (dot A (U.densityMass ∘ s)) (dot A (U.densityFlow ∘ s))
      (correction A W (U.densityFlow ∘ s) (U.densitySource ∘ s))
    Integrable a (area c d) ∧ (∫ z, a z ∂area c d) = 0 :=
  (U.vector_equations s ho H hw).balance H.lt.le (U.vector_budget s H T.pos hw)
    hs T hm hd hv hi
end Quadratic.Construction
end
end LSV.Calibration.CIR

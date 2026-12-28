/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PointwiseContinuousScalarLpProduct

/-! Compatible strong traces and square-time products for scalar multipliers. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {T : ℝ}

local notation "A" => BoundedContinuousFunction X ℝ
local notation "E" => (Lp ℝ 2 μ : Type _)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)

/-- A time-continuous pivot multiplied by a uniformly bounded price profile. -/
noncomputable def pointwiseScalarTimeProduct (a : Θ → A) {K : ℝ}
    (hB : ∀ t, ‖a t‖ ≤ K) (ha : ∀ x, Continuous (fun t => a t x)) (u : C(Θ,E)) : C(Θ,E) :=
  ⟨fun t => boundedContinuousScalarLpProduct (a t) (u t),
    (continuous_pointwiseScalarLpProduct (μ := μ) a hB ha).comp (continuous_id.prodMk u.continuous)⟩

/-- The trace product has the ordinary pointwise representative at every time. -/
theorem pointwiseScalarTimeProduct_ae (a : Θ → A) {K : ℝ}
    (hB : ∀ t, ‖a t‖ ≤ K) (ha : ∀ x, Continuous (fun t => a t x)) (u : C(Θ,E)) (t : Θ) :
    pointwiseScalarTimeProduct a hB ha u t =ᵐ[μ] fun x => a t x*u t x :=
  boundedContinuousScalarLpProduct_ae (a t) (u t)

/-- The sup norm of the multiplier controls the time sup norm of the product. -/
theorem norm_pointwiseScalarTimeProduct_le (a : Θ → A) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ t, ‖a t‖ ≤ K) (ha : ∀ x, Continuous (fun t => a t x)) (u : C(Θ,E)) :
    ‖pointwiseScalarTimeProduct a hB ha u‖ ≤ K*‖u‖ :=
  (ContinuousMap.norm_le (pointwiseScalarTimeProduct a hB ha u) (mul_nonneg hK (norm_nonneg u))).mpr fun t =>
    (norm_boundedContinuousScalarLpProduct_le (a t) (u t)).trans
      (mul_le_mul (hB t) (ContinuousMap.norm_coe_le_norm u t) (norm_nonneg _) hK)

/-- A square-time pivot multiplied by the same bounded time-varying price profile. -/
noncomputable def pointwiseScalarBochnerProduct (hT : 0 ≤ T) (a : Θ → A) {K : ℝ}
    (hB : ∀ t, ‖a t‖ ≤ K) (ha : ∀ x, Continuous (fun t => a t x)) (f : Lp E 2 τ) : Lp E 2 τ :=
  (exists_pointwiseScalarBochnerProduct hT a hB ha f).choose

/-- The Bochner product carries the same uniform multiplier constant. -/
theorem norm_pointwiseScalarBochnerProduct_le (hT : 0 ≤ T) (a : Θ → A) {K : ℝ}
    (hB : ∀ t, ‖a t‖ ≤ K) (ha : ∀ x, Continuous (fun t => a t x)) (f : Lp E 2 τ) :
    ‖pointwiseScalarBochnerProduct hT a hB ha f‖ ≤ K*‖f‖ :=
  (exists_pointwiseScalarBochnerProduct hT a hB ha f).choose_spec.1

/-- The Bochner product has the ordinary pointwise representative at almost every time. -/
theorem pointwiseScalarBochnerProduct_ae (hT : 0 ≤ T) (a : Θ → A) {K : ℝ}
    (hB : ∀ t, ‖a t‖ ≤ K) (ha : ∀ x, Continuous (fun t => a t x)) (f : Lp E 2 τ) :
    ∀ᵐ t ∂τ, pointwiseScalarBochnerProduct hT a hB ha f t =ᵐ[μ]
      fun x => a (clampTimeInterval hT t) x*f t x := by
  have gRep := (exists_pointwiseScalarBochnerProduct hT a hB ha f).choose_spec.2
  filter_upwards [gRep] with t ht
  have he : pointwiseScalarBochnerProduct hT a hB ha f t =
      boundedContinuousScalarLpProduct (a (clampTimeInterval hT t)) (f t) := ht
  rw [he]
  exact boundedContinuousScalarLpProduct_ae (a (clampTimeInterval hT t)) (f t)

/-- The time-continuous and Bochner products share their representatives
whenever the unmultiplied fields share their representatives. -/
theorem pointwiseScalarTimeProduct_bochner_ae (hT : 0 ≤ T) (a : Θ → A) {K : ℝ}
    (hB : ∀ t, ‖a t‖ ≤ K) (ha : ∀ x, Continuous (fun t => a t x))
    (u : C(Θ,E)) (f : Lp E 2 τ)
    (hf : (fun t => u (clampTimeInterval hT t)) =ᵐ[τ] f) :
    (fun t => pointwiseScalarTimeProduct a hB ha u (clampTimeInterval hT t)) =ᵐ[τ]
      pointwiseScalarBochnerProduct hT a hB ha f := by
  have gRep := (exists_pointwiseScalarBochnerProduct hT a hB ha f).choose_spec.2
  filter_upwards [gRep,hf] with t ht hu
  exact (congrArg (fun z : E => boundedContinuousScalarLpProduct (a (clampTimeInterval hT t)) z) hu).trans ht.symm

end DufetelleMath.Analysis

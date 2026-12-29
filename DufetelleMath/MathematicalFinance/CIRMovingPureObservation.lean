/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPurePivotSource
import DufetelleMath.MathematicalFinance.CIRPureSourceLinearObservation

/-! Reconstruction of the moving source from its time-dependent factor observation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

private theorem movingLpCombination {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (a d : ℝ) (u v : Lp X 2 μ) :
    ∀ᵐ t ∂μ, (a • u + d • v : Lp X 2 μ) t = a • u t + d • v t := by
  filter_upwards [Lp.coeFn_add (a • u) (d • v), Lp.coeFn_smul a u, Lp.coeFn_smul d v]
    with t ht hu hv
  exact ht.trans (congrArg₂ (· + ·) hu hv)

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool) (s : ℕ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Z" => cirScalarBochnerJetDomain hT s
local notation "U[" z "]" => cirScalarBochnerJet hT s z

variable (α : C(Icc (0:ℝ) T,ℝ)) (hα : ∀ t, α t ≤ rate/4)
attribute [local instance] cirPureSourceSmul cirPureSourceAdd
local notation "G[" t "]" => cirMovingRootFibrePath hν hr α hα heavy (projIcc 0 T hT t)
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
local notation "P[" j "]" => (Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) heavy) : Type)
local notation "Y" => (∀ i : ℤ, ℕ → Lp P[i] 2 τ)
local notation "S[" j "]" => cirProductPivotSections hν hr (j : ℝ) heavy
local notation "B" => (ℕ → ℝ → ℝ → ℝ)

private theorem movingPureSourceCombination {X : Type} [AddCommMonoid X] [Module ℝ X]
    (b c a d u₁ u₀ v₁ v₀ : ℝ) (g : X) :
    (b * (a*u₁ + d*v₁) + c * (a*u₀ + d*v₀)) • g =
      a • ((b * u₁ + c * u₀) • g) + d • ((b * v₁ + c * v₀) • g) := by
  rw [← mul_smul, ← mul_smul, ← add_smul]
  congr 1
  ring

/-- The order-zero observation of the pure source is linear in its scalar jet. -/
theorem cirMovingPureObservation_linearCombination (b c : B) (a d : ℝ) (z w : Z) (j : ℤ) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      (b 0 t x * U[a • z + d • w] j 1 t x + c 0 t x * U[a • z + d • w] j 0 t x) • G[t] =
      a • ((b 0 t x * U[z] j 1 t x + c 0 t x * U[z] j 0 t x) • G[t]) +
      d • ((b 0 t x * U[w] j 1 t x + c 0 t x * U[w] j 0 t x) • G[t]) := by
  filter_upwards [cirScalarBochnerJet_linearCombination_ae hT s a d z w j 1,
    cirScalarBochnerJet_linearCombination_ae hT s a d z w j 0] with t ht₁ ht₀
  filter_upwards [ht₁, ht₀] with x hx₁ hx₀
  rw [hx₁, hx₀]
  exact movingPureSourceCombination _ _ _ _ _ _ _ _ (G[t])

variable {hν hr hT heavy s α hα}

/-- Only the order-zero pivot is used to transfer the linear combination. -/
theorem IsCIRMovingPurePivotSource.linearCombination {b c : B} {z w : Z} {u v r : Y}
    (hu : IsCIRMovingPurePivotSource hν hr hT α hα heavy s z b c u)
    (hv : IsCIRMovingPurePivotSource hν hr hT α hα heavy s w b c v)
    (a d : ℝ) (he : ∀ j, r j 0 = a • u j 0 + d • v j 0) :
    IsCIRMovingPurePivotSource hν hr hT α hα heavy s (a • z + d • w) b c r := by
  intro j
  have hw' : Continuous (cirPriceBandWeight (j : ℝ)) := by unfold cirPriceBandWeight; fun_prop
  have hac : volume ≪ ω[j] :=
    withDensity_absolutelyContinuous' hw'.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  filter_upwards [hu j, hv j, movingLpCombination a d (u j 0) (v j 0),
    cirMovingPureObservation_linearCombination hν hr hT heavy s α hα b c a d z w j] with t ht hu' he' h
  have hs : S[j] (r j 0 t) = a • S[j] (u j 0 t) + d • S[j] (v j 0 t) := by
    rw [he j, he', map_add, map_smul, map_smul]
  filter_upwards [ht, hu', h, hac.ae_le (movingLpCombination a d (S[j] (u j 0 t)) (S[j] (v j 0 t)))]
    with x hx hy hz hxy
  rw [hs, hxy, hx, hy, hz]

/-- Two realizations of one pure source have the same zeroth pivot coordinate. -/
theorem IsCIRMovingPurePivotSource.value_eq {b c : B} {z : Z} {u v : Y}
    (hu : IsCIRMovingPurePivotSource hν hr hT α hα heavy s z b c u)
    (hv : IsCIRMovingPurePivotSource hν hr hT α hα heavy s z b c v)
    (j : ℤ) : u j 0 = v j 0 := by
  apply Lp.ext
  filter_upwards [hu j, hv j] with t ht ht'
  apply (S[j]).injective
  apply Lp.ext
  have hac : ω[j] ≪ volume := withDensity_absolutelyContinuous _ _
  apply hac.ae_eq
  filter_upwards [ht,ht'] with x hx hx'
  exact hx.trans hx'.symm

/-- Linearity of the zeroth physical pivot is both necessary and sufficient.
No condition on any other representative of the jet is needed. -/
theorem IsCIRMovingPurePivotSource.linearCombination_iff {b c : B} {z w : Z} {u v r : Y}
    (hu : IsCIRMovingPurePivotSource hν hr hT α hα heavy s z b c u)
    (hv : IsCIRMovingPurePivotSource hν hr hT α hα heavy s w b c v) (a d : ℝ) :
    IsCIRMovingPurePivotSource hν hr hT α hα heavy s (a • z + d • w) b c r ↔
      ∀ j, r j 0 = a • u j 0 + d • v j 0 := by
  refine ⟨?_, hu.linearCombination hv a d⟩
  intro h j
  let q : Y := fun i k => a • u i k + d • v i k
  exact h.value_eq (hu.linearCombination (r := q) hv a d (fun _ => rfl)) j

end DufetelleMath.MathematicalFinance

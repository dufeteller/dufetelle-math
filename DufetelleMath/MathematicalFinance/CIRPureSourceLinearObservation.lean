/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPurePivotSource
import DufetelleMath.MathematicalFinance.CIRUniformScalarBoundedEvaluation

/-! Linearity of the square-time scalar coordinates and physical pure source. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

private theorem coeLpCombination {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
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
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos
local notation "σ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

@[instance_reducible] private def pureSourceHSMul (X : Type) [AddCommMonoid X] [Module ℝ X] : HSMul ℝ X X := inferInstance

noncomputable local instance cirPureSourceSmul : HSMul ℝ Z Z :=
  @pureSourceHSMul Z (scalarUniformGroup hT (s := s)).toAddCommMonoid (scalarUniformModule hT (s := s))

noncomputable local instance cirPureSourceAdd : HAdd Z Z Z :=
  @instHAdd Z (scalarUniformGroup hT (s := s)).toAdd

private theorem coordCombination {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (a d : ℝ) (u v : X) :
    L (a • u + d • v) = a • L u + d • L v := by
  rw [map_add, map_smul, map_smul]

private theorem coordCombination_congr {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a d : ℝ) {u v u' v' : X} (hu : u = u') (hv : v = v') :
    a • u + d • v = a • u' + d • v' := by rw [hu,hv]

/-- All square-time coordinates, including the last weak derivative, are linear. -/
theorem cirScalarBochnerJet_linearCombination (a d : ℝ) (z w : Z) (j : ℤ) (k : ℕ) :
    U[a • z + d • w] j k = a • U[z] j k + d • U[w] j k := by
  by_cases hk : k ≤ s+1
  · let L := (weightedScalarPriceJet_coordinate (hw j) (hp j) (s+1) ⟨k,Nat.lt_succ_of_le hk⟩).compLpL 2 τ
    refine (cirScalarBochnerJet_apply hT s (a • z + d • w) j hk).trans ?_
    refine Eq.trans ?_ (coordCombination_congr a d (cirScalarBochnerJet_apply hT s z j hk).symm
      (cirScalarBochnerJet_apply hT s w j hk).symm)
    exact coordCombination L a d (z.val j).val.2 (w.val j).val.2
  · have h := lt_of_not_ge hk
    refine (cirScalarBochnerJet_eq_zero hT s (a • z + d • w) j h).trans ?_
    refine Eq.trans ?_ (coordCombination_congr a d (cirScalarBochnerJet_eq_zero hT s z j h).symm
      (cirScalarBochnerJet_eq_zero hT s w j h).symm)
    rw [smul_zero, smul_zero, add_zero]

/-- A common physical field identity for a fixed pair of scalar inputs. -/
theorem cirScalarBochnerJet_linearCombination_ae (a d : ℝ) (z w : Z) (j : ℤ) (k : ℕ) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      U[a • z + d • w] j k t x = a * U[z] j k t x + d * U[w] j k t x := by
  have hac : volume ≪ σ[j] :=
    withDensity_absolutelyContinuous' (hw j).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp j x)).ne')
  rw [cirScalarBochnerJet_linearCombination hT s a d z w j k]
  filter_upwards [coeLpCombination a d (U[z] j k) (U[w] j k)] with t ht
  rw [ht]
  exact hac.ae_le (coeLpCombination a d (U[z] j k t) (U[w] j k t))

local notation "G" => cirSquareRootGammaFibre hν hr heavy
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
local notation "P[" j "]" => (Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) heavy) : Type)
local notation "Y" => (∀ i : ℤ, ℕ → Lp P[i] 2 τ)
local notation "S[" j "]" => cirProductPivotSections hν hr (j : ℝ) heavy
local notation "B" => (ℕ → ℝ → ℝ → ℝ)

private theorem pureSourceCombination {X : Type} [AddCommMonoid X] [Module ℝ X]
    (b c a d u₁ u₀ v₁ v₀ : ℝ) (g : X) :
    (b * (a*u₁ + d*v₁) + c * (a*u₀ + d*v₀)) • g =
      a • ((b * u₁ + c * u₀) • g) + d • ((b * v₁ + c * v₀) • g) := by
  rw [← mul_smul, ← mul_smul, ← add_smul]
  congr 1
  ring

/-- The order-zero observation of the pure source is linear in its scalar jet. -/
theorem cirPurePivotObservation_linearCombination (b c : B) (a d : ℝ) (z w : Z) (j : ℤ) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      (b 0 t x * U[a • z + d • w] j 1 t x + c 0 t x * U[a • z + d • w] j 0 t x) • G =
      a • ((b 0 t x * U[z] j 1 t x + c 0 t x * U[z] j 0 t x) • G) +
      d • ((b 0 t x * U[w] j 1 t x + c 0 t x * U[w] j 0 t x) • G) := by
  filter_upwards [cirScalarBochnerJet_linearCombination_ae hT s a d z w j 1,
    cirScalarBochnerJet_linearCombination_ae hT s a d z w j 0] with t ht₁ ht₀
  filter_upwards [ht₁, ht₀] with x hx₁ hx₀
  rw [hx₁, hx₀]
  exact pureSourceCombination _ _ _ _ _ _ _ _ G

variable {hν hr hT heavy s}

/-- Only the order-zero pivot is used to transfer the linear combination. -/
theorem IsCIRPurePivotSource.linearCombination {b c : B} {z w : Z} {u v r : Y}
    (hu : IsCIRPurePivotSource hν hr hT heavy s z b c u)
    (hv : IsCIRPurePivotSource hν hr hT heavy s w b c v)
    (a d : ℝ) (he : ∀ j, r j 0 = a • u j 0 + d • v j 0) :
    IsCIRPurePivotSource hν hr hT heavy s (a • z + d • w) b c r := by
  intro j
  have hw' : Continuous (cirPriceBandWeight (j : ℝ)) := by unfold cirPriceBandWeight; fun_prop
  have hac : volume ≪ ω[j] :=
    withDensity_absolutelyContinuous' hw'.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  filter_upwards [hu j, hv j, coeLpCombination a d (u j 0) (v j 0),
    cirPurePivotObservation_linearCombination hν hr hT heavy s b c a d z w j] with t ht hu' he' h
  have hs : S[j] (r j 0 t) = a • S[j] (u j 0 t) + d • S[j] (v j 0 t) := by
    rw [he j, he', map_add, map_smul, map_smul]
  filter_upwards [ht, hu', h, hac.ae_le (coeLpCombination a d (S[j] (u j 0 t)) (S[j] (v j 0 t)))]
    with x hx hy hz hxy
  rw [hs, hxy, hx, hy, hz]

/-- Two realizations of one pure source have the same zeroth pivot coordinate. -/
theorem IsCIRPurePivotSource.value_eq {b c : B} {z : Z} {u v : Y}
    (hu : IsCIRPurePivotSource hν hr hT heavy s z b c u)
    (hv : IsCIRPurePivotSource hν hr hT heavy s z b c v)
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
theorem IsCIRPurePivotSource.linearCombination_iff {b c : B} {z w : Z} {u v r : Y}
    (hu : IsCIRPurePivotSource hν hr hT heavy s z b c u)
    (hv : IsCIRPurePivotSource hν hr hT heavy s w b c v) (a d : ℝ) :
    IsCIRPurePivotSource hν hr hT heavy s (a • z + d • w) b c r ↔
      ∀ j, r j 0 = a • u j 0 + d • v j 0 := by
  refine ⟨?_, hu.linearCombination hv a d⟩
  intro h j
  let q : Y := fun i k => a • u i k + d • v i k
  exact h.value_eq (hu.linearCombination (r := q) hv a d (fun _ => rfl)) j

end DufetelleMath.MathematicalFinance

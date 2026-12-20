import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimeRepresentatives
import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTraceCLM
import Foundations.Analysis.PaddedUniformScalarMultipliers

/-! Read all lower price derivatives as a compatible bounded multiplier sequence. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "A" => BoundedContinuousFunction ℝ ℝ
local notation "U" => (cirUniformScalarPriceTimeSpace hT s : Type)
local notation "w" => cirScalarPriceWeight
local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ w j)

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

/-- The multiplier estimates are uniform over all price centers. The last
derivative is reserved for the square-integrable factor of Leibniz's rule. -/
theorem exists_cirUniformScalarLowerMultiplierSeq (u : U) :
    ∃ a : ℕ → Θ → A,
      (∀ i t, ‖a i t‖ ≤ (2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)*‖u‖) ∧
      (∀ i x, Continuous (fun t => a i t x)) ∧ ∀ (i : Fin s) (j : ℤ) (t : Θ),
        a i t =ᵐ[μ[j]] cirUniformScalarPriceTraceCLM hT s j t i.castSucc u := by
  let B : ℝ := (2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)*‖u‖
  let Rel (i : Fin s) (a : Θ → A) := ∀ (j : ℤ) (t : Θ),
    a t =ᵐ[μ[j]] cirUniformScalarPriceTraceCLM hT s j t i.castSucc u
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have h (i : Fin s) : ∃ a : Θ → A, (∀ t, ‖a t‖ ≤ B) ∧ (∀ x, Continuous (fun t => a t x)) ∧ Rel i a := by
    obtain ⟨a,ha,hC,hRep⟩ := exists_cirUniformScalarPriceTimeSpace_multiplier hT s u i
    refine ⟨a,ha,hC,?_⟩
    intro j t
    have he := (withDensity_absolutelyContinuous (volume : Measure ℝ) (ENNReal.ofReal ∘ w j)).ae_eq (hRep j t)
    exact he
  exact exists_paddedUniformScalarMultipliers hB Rel h

end DufetelleMath.MathematicalFinance

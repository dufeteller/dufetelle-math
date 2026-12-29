/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MovingObservationGraph
import DufetelleMath.MathematicalFinance.CIRFixedFibreJet

/-! Multiplication of a scalar price jet by a continuous factor vector depending only on time. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : ℝ} (hT : 0 ≤ T)
local notation "Θ" => Icc (0:ℝ) T
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "π₀" => projIcc 0 T hT
local notation "μ[" i "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)
local notation "Z" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 (μ[i])) 2 τ)
local notation "V[" i "]" => (Lp (Lp E 2 (μ[i])) 2 τ : Type _)
local notation "A[" i "]" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip.compLpL₂ 2 (μ[i])

noncomputable def cirMovingFibreOperator (e : C(Θ,E)) (i : ℤ) :
    C(Θ,Lp ℝ 2 (μ[i]) →L[ℝ] Lp E 2 (μ[i])) :=
  ⟨fun t => (A[i]) (e t),(A[i]).continuous.comp e.continuous⟩

noncomputable def cirMovingFibreJet (e : C(Θ,E)) (z : Z) (i : ℤ) (d : ℕ) : V[i] :=
  compactTimeAction hT (cirMovingFibreOperator e i) (cirMovingFibreOperator e i).continuous (z i d)

theorem cirMovingFibreJet_ae (e : C(Θ,E)) (z : Z) (i : ℤ) (d : ℕ) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, cirMovingFibreJet hT e z i d t x = z i d t x • e (π₀ t) := by
  have ha : volume ≪ μ[i] :=
    withDensity_absolutelyContinuous' (continuous_cirScalarPriceWeight i).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (cirScalarPriceWeight_pos i x)).ne')
  filter_upwards [compactTimeAction_ae hT (cirMovingFibreOperator e i)
    (cirMovingFibreOperator e i).continuous (z i d)] with t ht
  change cirMovingFibreJet hT e z i d t = _ at ht
  rw [ht]
  exact ha.ae_eq (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip (e (π₀ t))).coeFn_compLpL _)

theorem norm_cirMovingFibreJet_le (e : C(Θ,E)) (z : Z) (i : ℤ) (d : ℕ) :
    ‖cirMovingFibreJet hT e z i d‖ ≤ ‖e‖ * ‖z i d‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cirMovingFibreJet_ae hT e z i d] with t ht
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le ht] with x hx
  rw [hx,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (e.norm_coe_le_norm (π₀ t)) (norm_nonneg _)

end DufetelleMath.MathematicalFinance

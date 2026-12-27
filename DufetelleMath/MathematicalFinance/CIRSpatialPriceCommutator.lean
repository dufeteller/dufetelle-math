/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceShiftSpatialForm
import DufetelleMath.MathematicalFinance.CIRSpatialCoefficientPerturbation
import DufetelleMath.MathematicalFinance.CIRCenteredPriceAdjoint
import DufetelleMath.MathematicalFinance.CIRStationarySpatialRestriction

/-! Bounds for the price commutator from the transformed physical coefficients. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirPriceCommutatorGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPriceCommutatorGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirPriceCommutatorFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j h : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "T" => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j h heavy
local notation "W" => cirClosedEnergyGraph_priceShiftAdjoint hν hr j h heavy
local notation "Q" => cirClosedEnergyGraph_priceShiftDual hν hr j h heavy
local notation "shift" => cirPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j h heavy
local notation "score" => cirPriceShiftTestScore hν hr j h heavy

/-- The price commutator is precisely the difference between the given
form and its translated physical form applied to the translated state. -/
theorem cirPriceFormCommutator_eq (A A' : V →L[ℝ] V →L[ℝ] ℝ)
    (hA : ∀ u v, A' (T u) v = A u (W v)) :
    A.comp T-(Q).comp A = (A-A').comp T := by
  ext u v : 2
  change A (T u) v-A u (W v) = A (T u) v-A' (T u) v
  rw [hA]

private theorem norm_cirPriceFormCommutator_le (A A' : V →L[ℝ] V →L[ℝ] ℝ)
    (hA : ∀ u v, A' (T u) v = A u (W v)) {K : ℝ} (hK : 0 ≤ K) (hAB : ‖A'-A‖ ≤ K) :
    ‖A.comp T-(Q).comp A‖ ≤ K*Real.exp (|h|/2) := by
  rw [cirPriceFormCommutator_eq hν hr j h heavy A A' hA]
  have hT : ‖T‖ ≤ Real.exp (|h|/2) :=
    (T).opNorm_le_bound (Real.exp_nonneg _) (cirClosedEnergyGraph_priceShift_norm_le (lt_trans zero_lt_one hν) hr j h heavy)
  have hA' : ‖A-A'‖ ≤ K := (norm_sub_rev A A').trans_le hAB
  exact ((A-A').opNorm_comp_le T).trans (mul_le_mul hA' hT (norm_nonneg _) hK)

/-- The local form commutator is controlled by the common defect of the
translated coefficient classes. -/
theorem norm_cirLocalSpatialForm_priceCommutator_le
    (a D c L σ q : B) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hb : ‖(a,D,c)‖ ≤ M) (hL : ‖score false L‖ ≤ M)
    (hbδ : ‖(shift a,shift D,shift c)-(a,D,c)‖ ≤ δ)
    (hLδ : ‖score false L-L‖ ≤ δ) (hσδ : ‖score true σ-σ‖ ≤ δ) (hqδ : ‖shift q-q‖ ≤ δ) :
    let A := cirLocalSpatialForm hν hr ξ j heavy a D c L σ q
    ‖A.comp T-(Q).comp A‖ ≤
      cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy
        (cirLocalHorizontalFluxCoefficientMap hν hr j heavy) M*δ*Real.exp (|h|/2) := by
  intro A
  let A' := cirLocalSpatialForm hν hr ξ j heavy (shift a) (shift D) (shift c) (score false L) (score true σ) (shift q)
  exact norm_cirPriceFormCommutator_le hν hr j h heavy A A'
    (cirLocalSpatialForm_priceShift hν hr j h heavy ξ a D c L σ q)
    (mul_nonneg (cirSpatialCoefficientPerturbationConstant_nonneg hν hr ξ j heavy _ hM) hδ)
    (norm_cirLocalSpatialForm_sub_le hν hr ξ j heavy (a,D,c) (shift a,shift D,shift c)
      L (score false L) σ (score true σ) q (shift q) hM hδ hb hL hbδ hLδ hσδ hqδ)

/-- The full physical form, including rank one, satisfies the same
commutator estimate with its own normalized current constant. -/
theorem norm_cirLinearizedSpatialForm_priceCommutator_le
    (a D c L σ q : B) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hb : ‖(a,D,c)‖ ≤ M) (hL : ‖score false L‖ ≤ M)
    (hbδ : ‖(shift a,shift D,shift c)-(a,D,c)‖ ≤ δ)
    (hLδ : ‖score false L-L‖ ≤ δ) (hσδ : ‖score true σ-σ‖ ≤ δ) (hqδ : ‖shift q-q‖ ≤ δ) :
    let A := cirLinearizedSpatialForm hν hr ξ j heavy a D c L σ q
    ‖A.comp T-(Q).comp A‖ ≤
      cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy
        (cirLinearizedHorizontalFluxCoefficientMap hν hr j heavy) M*δ*Real.exp (|h|/2) := by
  intro A
  let A' := cirLinearizedSpatialForm hν hr ξ j heavy (shift a) (shift D) (shift c) (score false L) (score true σ) (shift q)
  exact norm_cirPriceFormCommutator_le hν hr j h heavy A A'
    (cirLinearizedSpatialForm_priceShift hν hr j h heavy ξ a D c L σ q)
    (mul_nonneg (cirSpatialCoefficientPerturbationConstant_nonneg hν hr ξ j heavy _ hM) hδ)
    (norm_cirLinearizedSpatialForm_sub_le hν hr ξ j heavy (a,D,c) (shift a,shift D,shift c)
      L (score false L) σ (score true σ) q (shift q) hM hδ hb hL hbδ hLδ hσδ hqδ)

/-- Centering commutes with the form price commutator, without losing
the full graph bound. -/
theorem norm_cirCenteredSpatialRestriction_priceCommutator_le (A : V →L[ℝ] V →L[ℝ] ℝ) :
    let A₀ := cirCenteredSpatialRestriction hν hr j heavy A
    let T₀ := cirCenteredGraph_priceShift hν hr j h heavy
    let Q₀ := cirCenteredGraph_priceShiftDual hν hr j heavy h
    ‖A₀.comp T₀-Q₀.comp A₀‖ ≤ ‖A.comp T-(Q).comp A‖ := by
  intro A₀ T₀ Q₀
  have he : A₀.comp T₀-Q₀.comp A₀ =
      cirCenteredSpatialRestriction hν hr j heavy (A.comp T-(Q).comp A) := by
    ext u v : 2
    rfl
  rw [he]
  exact cirCenteredSpatialRestriction_norm_le hν hr j heavy _

end

end DufetelleMath.MathematicalFinance

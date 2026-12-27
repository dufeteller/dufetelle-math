/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceGraphShiftIdentity
import Foundations.Analysis.StrongGraphDerivativeWeakTests
import DufetelleMath.MathematicalFinance.CIRTimeGraphTranslationGroup
import DufetelleMath.MathematicalFinance.CIRBochnerFluxPriceGenerator

/-! Weak price tests for derivatives of the physical time translation orbit. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirShiftWeakGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirShiftWeakGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Vc" => (cirCenteredGraphSubmodule hν hr j heavy : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "Jc" => cirCenteredGraphMass hν hr j heavy
local notation "P" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy
local notation "Q" => fun d : ℝ => cirClosedEnergyGraph_priceShiftDual hν hr j d heavy
local notation "Pc" => fun d : ℝ => cirCenteredGraph_priceShift hν hr j d heavy
local notation "Qc" => cirCenteredGraph_priceShiftDual hν hr j heavy

/-- The state and weighted derivative jets are unchanged at zero displacement. -/
theorem cirClosedEnergyGraph_priceShift_zero : P 0 = ContinuousLinearMap.id ℝ V := by
  ext u : 1
  apply cirClosedEnergyGraph_state_injective hν hr j heavy
  change S (P 0 u) = S u
  apply Lp.ext
  simpa only [add_zero,Prod.mk.eta] using
    cirClosedEnergyGraph_priceShift_component_ae (lt_trans zero_lt_one hν) hr j 0 heavy 0 u

theorem cirCenteredGraph_priceShift_zero : Pc 0 = ContinuousLinearMap.id ℝ Vc := by
  ext u : 1
  apply Subtype.ext
  change P 0 u.val = u.val
  exact DFunLike.congr_fun (cirClosedEnergyGraph_priceShift_zero hν hr j heavy) u.val

private theorem hilbertPivotMass_injective_of_state {X Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (N : X →L[ℝ] Z) (hN : Function.Injective N) : Function.Injective (hilbertPivotMass N) := by
  intro x y he
  have hz : hilbertPivotMass N (x-y) = 0 := by rw [map_sub,he,sub_self]
  have hmass : hilbertPivotMass N (x-y) (x-y) = 0 := by rw [hz,zero_apply]
  rw [hilbertPivotMass_apply,real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at hmass
  exact sub_eq_zero.mp (hN (hmass.trans (map_zero N).symm))

private theorem cirClosedPriceDual_zero : Q 0 = ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ) := by
  let W := cirClosedEnergyGraph_priceShiftAdjoint hν hr j 0 heavy
  have hI := hilbertPivotMass_injective_of_state S (cirClosedEnergyGraph_state_injective hν hr j heavy)
  have he := adjoint_identity J hI (fun u v => real_inner_comm (S v) (S u)) (P 0) W
    (cirClosedEnergyGraph_priceShift_zero hν hr j heavy) (hilbertPivotMass_cirPriceShift hν hr j 0 heavy)
  ext f v : 2
  change f (W v) = f v
  rw [he,ContinuousLinearMap.id_apply]

private theorem cirCenteredPriceDual_zero : Qc 0 = ContinuousLinearMap.id ℝ (Vc →L[ℝ] ℝ) := by
  let W := cirCenteredGraph_priceShiftAdjoint hν hr j heavy 0
  have hPair (u v : Vc) : Jc (Pc 0 u) v = Jc u (W v) :=
    DFunLike.congr_fun (DFunLike.congr_fun (cirCenteredGraphMass_comp_cirPriceShift hν hr j heavy 0) u) v
  have he := adjoint_identity Jc (cirCenteredGraphMass_injective hν hr j heavy)
    (fun u v => real_inner_comm (S v.val) (S u.val)) (Pc 0) W (cirCenteredGraph_priceShift_zero hν hr j heavy) hPair
  ext f v : 2
  change f (W v) = f v
  rw [he,ContinuousLinearMap.id_apply]

/-- A strong full-graph translation derivative has the usual distributional
price derivative on the physical value coordinate. -/
theorem cirZeroTracePriceDerivative_weakTests (g gₓ : zeroTraceTimeGraph (μ := τ) J 0)
    (h : HasDerivAt (fun d => cirZeroTracePriceShift hν hr j heavy d g) gₓ 0) :
    ∀ φ : cirInteriorTests,
      (cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy φ).compLpL 2 τ gₓ.val.1 =
        (cirPriceWeakDerivativeTest (lt_trans zero_lt_one hν) hr j heavy φ).compLpL 2 τ g.val.1 := by
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  let hj (d : ℝ) := hilbertPivotMass_comp_cirPriceShift hν hr j d heavy
  have h₀ := zeroTraceTimeGraphMap_identity J 0 (P 0) (Q 0) (hj 0)
    (cirClosedEnergyGraph_priceShift_zero hν hr j heavy) (cirClosedPriceDual_zero hν hr j heavy) g
  exact strong_zeroTraceGraphDerivative_weakTests J 0 P Q hj g gₓ h₀ h
    (cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy)
    (cirPriceWeakDerivativeTest (lt_trans zero_lt_one hν) hr j heavy)
    (fun φ u => tendsto_cirPriceValueTest_difference (lt_trans zero_lt_one hν) hr j heavy u φ)

/-- Strong price differentiation in the centered time graph preserves the
usual physical weak price tests. -/
theorem cirCenteredZeroTracePriceDerivative_weakTests (g gₓ : zeroTraceTimeGraph (μ := τ) Jc 0)
    (h : HasDerivAt (fun d => cirCenteredZeroTracePriceShift hν hr j heavy d g) gₓ 0) :
    let I := (cirCenteredGraphSubmodule hν hr j heavy).subtypeL
    ∀ φ : cirInteriorTests,
      ((cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy φ).comp I).compLpL 2 τ gₓ.val.1 =
        ((cirPriceWeakDerivativeTest (lt_trans zero_lt_one hν) hr j heavy φ).comp I).compLpL 2 τ g.val.1 := by
  intro I
  let _ : CompleteSpace Vc := cirCenteredGraphSubmodule_completeSpace hν hr j heavy
  let hj := cirCenteredGraphMass_comp_cirPriceShift hν hr j heavy
  have h₀ := zeroTraceTimeGraphMap_identity Jc 0 (Pc 0) (Qc 0) (hj 0)
    (cirCenteredGraph_priceShift_zero hν hr j heavy) (cirCenteredPriceDual_zero hν hr j heavy) g
  refine strong_zeroTraceGraphDerivative_weakTests Jc 0 Pc Qc hj g gₓ h₀ h
    (fun φ => (cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy φ).comp I)
    (fun φ => (cirPriceWeakDerivativeTest (lt_trans zero_lt_one hν) hr j heavy φ).comp I) ?_
  intro φ u
  refine (tendsto_cirPriceValueTest_difference (lt_trans zero_lt_one hν) hr j heavy (I u) φ).congr fun d => ?_
  have he : I (Pc d u) = P d (I u) := rfl
  change cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy φ (d⁻¹ • (P d (I u)-I u)) =
    cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy φ (I (d⁻¹ • (Pc d u-u)))
  simp only [map_smul,map_sub,he]

end

end DufetelleMath.MathematicalFinance

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceSpatialDerivative
import DufetelleMath.MathematicalFinance.CIRBochnerPriceDerivative
import DufetelleMath.MathematicalFinance.CIRCenteredPriceAdjoint

/-! The weak price derivative in the physical zero-trace CIR evolution graph. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPriceTimeGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPriceTimeGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

/-- The forward price differences on the closed graph converge in each
scalar distributional price test. -/
theorem tendsto_cirPriceValueTest_difference {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) (φ : cirInteriorTests) :
    Tendsto (fun d : ℝ => cirPriceValueTest hν hr j heavy φ
      (d⁻¹ • (cirClosedEnergyGraph_priceShift hν hr j d heavy u-u))) (𝓝[>] 0)
      (𝓝 (cirPriceWeakDerivativeTest hν hr j heavy φ u)) := by
  let μ := cirEnergyMeasure ν rate j heavy
  let S := cirClosedEnergyGraph_component ν rate μ 0
  let ρ := cirEnergyDensity ν rate j heavy
  have e (d : ℝ) : S (d⁻¹ • (cirClosedEnergyGraph_priceShift hν hr j d heavy u-u)) =
      d⁻¹ • (cirPriceShiftLp hν hr j d heavy (S u)-S u) := by
    rw [map_smul,map_sub]
    congr 2
    exact Lp.ext ((cirClosedEnergyGraph_priceShift_component_ae hν hr j d heavy 0 u).trans
      (cirPriceShiftLp_ae hν hr j d heavy (S u)).symm)
  have h₀ (v : cirClosedEnergyGraph ν rate μ) :
      cirPriceValueTest hν hr j heavy φ v = ∫ z, S v z*(φ.val z/ρ z) ∂μ :=
    cirPriceTest_integral μ (memLp_cirInteriorTest_div_density hν hr j heavy φ) v
  have h₁ : cirPriceWeakDerivativeTest hν hr j heavy φ u =
      ∫ z, S u z*((-fderiv ℝ φ.val z (1,0))/ρ z) ∂μ :=
    cirPriceTest_integral μ (memLp_cirInteriorTest_neg_priceDerivative_div_density hν hr j heavy φ) u
  simp_rw [h₀,h₁,e]
  exact tendsto_cirPriceShift_difference_pairing hν hr j heavy (S u) φ

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Vc" => (cirCenteredGraphSubmodule hν hr j heavy : Type)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "Jc" => cirCenteredGraphMass hν hr j heavy

/-- A first-order bound in the full CIR time graph gives a price derivative
with a dual time derivative and with zero initial trace. -/
theorem exists_cirZeroTraceTimeGraph_priceDerivative
    (g : zeroTraceTimeGraph (μ := τ) J 0) {C : ℝ}
    (hG : ∀ᶠ d : ℝ in 𝓝[>] 0,
      ‖zeroTraceTimeGraphMap (μ := τ) J J 0 (cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy)
        (cirClosedEnergyGraph_priceShiftDual hν hr j d heavy) (hilbertPivotMass_comp_cirPriceShift hν hr j d heavy) g-g‖ ≤ C*d) :
    ∃ G : zeroTraceTimeGraph (μ := τ) J 0, ‖G‖ ≤ C ∧ ∀ φ : cirInteriorTests,
      (cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy φ).compLpL 2 τ G.val.1 =
        (cirPriceWeakDerivativeTest (lt_trans zero_lt_one hν) hr j heavy φ).compLpL 2 τ g.val.1 := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate μe))
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  let N : NormedAddCommGroup V := (cirClosedEnergyGraph ν rate μe).normedAddCommGroup
  let I : @InnerProductSpace ℝ V _ N.toSeminormedAddCommGroup :=
    inferInstanceAs (InnerProductSpace ℝ (cirClosedEnergyGraph ν rate μe))
  exact exists_zeroTraceTimeGraph_spatialDerivative_of_differenceBound J 0 g
    (fun d => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy)
    (fun d => cirClosedEnergyGraph_priceShiftDual hν hr j d heavy)
    (fun d => hilbertPivotMass_comp_cirPriceShift hν hr j d heavy) hG
    (cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy)
    (cirPriceWeakDerivativeTest (lt_trans zero_lt_one hν) hr j heavy)
    (fun φ u => tendsto_cirPriceValueTest_difference (lt_trans zero_lt_one hν) hr j heavy u φ)

/-- Weak price differentiation also retains the centered zero-trace graph. -/
theorem exists_cirCenteredZeroTraceTimeGraph_priceDerivative
    (g : zeroTraceTimeGraph (μ := τ) Jc 0) {C : ℝ}
    (hG : ∀ᶠ d : ℝ in 𝓝[>] 0,
      ‖zeroTraceTimeGraphMap (μ := τ) Jc Jc 0 (cirCenteredGraph_priceShift hν hr j d heavy)
        (cirCenteredGraph_priceShiftDual hν hr j heavy d) (cirCenteredGraphMass_comp_cirPriceShift hν hr j heavy d) g-g‖ ≤ C*d) :
    let I := (cirCenteredGraphSubmodule hν hr j heavy).subtypeL
    ∃ G : zeroTraceTimeGraph (μ := τ) Jc 0, ‖G‖ ≤ C ∧ ∀ φ : cirInteriorTests,
      ((cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy φ).comp I).compLpL 2 τ G.val.1 =
        ((cirPriceWeakDerivativeTest (lt_trans zero_lt_one hν) hr j heavy φ).comp I).compLpL 2 τ g.val.1 := by
  intro I
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate μe))
  let _ : SeparableSpace Vc := inferInstanceAs (SeparableSpace (cirCenteredGraphSubmodule hν hr j heavy))
  let _ : CompleteSpace Vc := cirCenteredGraphSubmodule_completeSpace hν hr j heavy
  let N : NormedAddCommGroup V := (cirClosedEnergyGraph ν rate μe).normedAddCommGroup
  let H : @InnerProductSpace ℝ V _ N.toSeminormedAddCommGroup :=
    inferInstanceAs (InnerProductSpace ℝ (cirClosedEnergyGraph ν rate μe))
  let Nc : NormedAddCommGroup Vc := cirCenteredGraphNormedGroup hν hr j heavy
  let Hc : @InnerProductSpace ℝ Vc _ Nc.toSeminormedAddCommGroup :=
    inferInstanceAs (InnerProductSpace ℝ (cirCenteredGraphSubmodule hν hr j heavy))
  let hν₀ := lt_trans zero_lt_one hν
  refine exists_zeroTraceTimeGraph_spatialDerivative_of_differenceBound Jc 0 g
    (fun d => cirCenteredGraph_priceShift hν hr j d heavy)
    (fun d => cirCenteredGraph_priceShiftDual hν hr j heavy d)
    (fun d => cirCenteredGraphMass_comp_cirPriceShift hν hr j heavy d) hG
    (fun φ => (cirPriceValueTest hν₀ hr j heavy φ).comp I)
    (fun φ => (cirPriceWeakDerivativeTest hν₀ hr j heavy φ).comp I) ?_
  intro φ u
  refine (tendsto_cirPriceValueTest_difference hν₀ hr j heavy (I u) φ).congr fun d => ?_
  have he : I (cirCenteredGraph_priceShift hν hr j d heavy u) =
      cirClosedEnergyGraph_priceShift hν₀ hr j d heavy (I u) := rfl
  change cirPriceValueTest hν₀ hr j heavy φ (d⁻¹ • (cirClosedEnergyGraph_priceShift hν₀ hr j d heavy (I u)-I u)) =
    cirPriceValueTest hν₀ hr j heavy φ (I (d⁻¹ • (cirCenteredGraph_priceShift hν hr j d heavy u-u)))
  rw [I.map_smul,I.map_sub,he]

end

end DufetelleMath.MathematicalFinance

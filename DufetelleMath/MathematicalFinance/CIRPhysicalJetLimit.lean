/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedGraphLimit
import DufetelleMath.MathematicalFinance.CIRPhysicalJetSystem

/-! Compatibility of the limiting solution on the two weights and across prices and times. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
section
variable {j : ℝ} [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "G[" w "]" => cirPhysicalJetTimeGraph ν rate j T w
local notation "J[" w "]" => cirPhysicalJetMass ν rate j w

private theorem physicalMatches_of_tendsto
    (u : ℕ → G[false] × G[true]) (x : G[false] × G[true])
    (hu : Tendsto u atTop (𝓝 x)) (h : ∀ i, cirPhysicalJetMatches hν hr j (u i).1 (u i).2) :
    cirPhysicalJetMatches hν hr j x.1 x.2 := by
  let R := (cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top
    (cirPhysicalJet_light_le_heavy hν hr j)).compLpL 2 (cirPhysicalJetTime T)
  have he : Continuous (fun p : G[false] × G[true] => R p.2.val.1) :=
    R.continuous.comp ((continuous_subtype_val.comp continuous_snd).fst)
  have hf : Continuous (fun p : G[false] × G[true] => p.1.val.1) :=
    (continuous_subtype_val.comp continuous_fst).fst
  exact tendsto_nhds_unique (((he.tendsto x).comp hu).congr' (Eventually.of_forall h))
    ((hf.tendsto x).comp hu)

/-- Strong limits of the two physical diagonal operators with their transposes
retain both graph estimates and the heavy-to-light state identity. -/
theorem nonempty_cirPhysicalJetResolution_of_limit
    {A : ℕ → CIRPhysicalJetEquation ν rate j T} {P : CIRPhysicalJetEquation ν rate j T}
    (h : PairedGraphLimit A P) {B₀ B₁ : ℝ} (h₀ : 0 ≤ B₀) (h₁ : 0 ≤ B₁)
    (R : ∀ i, CIRPhysicalJetResolution hν hr (A i) B₀ B₁) :
    Nonempty (CIRPhysicalJetResolution hν hr P B₀ B₁) := by
  let _ : CompleteSpace G[false] := completeSpace_zeroTraceTimeGraph J[false] 0
  let _ : CompleteSpace G[true] := completeSpace_zeroTraceTimeGraph J[true] 0
  exact h.nonempty_resolution R h₀ h₁ (physicalMatches_of_tendsto hν hr)

private theorem pairedLimit_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {u : ℕ → X × Y} {x : X × Y} (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun i => (u i).1) atTop (𝓝 x.1) := (continuous_fst.tendsto x).comp h

private theorem pairedLimit_right {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {u : ℕ → X × Y} {x : X × Y} (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun i => (u i).2) atTop (𝓝 x.2) := (continuous_snd.tendsto x).comp h

private theorem limitEq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {u : ℕ → X} {v : ℕ → Y} {x : X} {y : Y} {F : X → Y}
    (hf : Continuous F) (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (e : ∀ i, F (u i) = v i) : F x = y :=
  tendsto_nhds_unique (((hf.tendsto x).comp hu).congr' (Eventually.of_forall e)) hv

/-- Agreement on every initial interval is closed under strong approximation. -/
theorem cirPhysicalJetCausal_of_limit {t : ℝ} (htT : t ≤ T)
    {A : ℕ → CIRPhysicalJetEquation ν rate j T} {P : CIRPhysicalJetEquation ν rate j T}
    {D : ℕ → CIRPhysicalJetEquation ν rate j t} {Q : CIRPhysicalJetEquation ν rate j t}
    (h : PairedGraphLimit A P) (k : PairedGraphLimit D Q) {B₀ B₁ : ℝ}
    (R : ∀ i, CIRPhysicalJetResolution hν hr (A i) B₀ B₁)
    (U : ∀ i, CIRPhysicalJetResolution hν hr (D i) B₀ B₁)
    (hc : ∀ i, CIRPhysicalJetCausal hν hr j htT (A i) (D i)) :
    CIRPhysicalJetCausal hν hr j htT P Q := by
  intro _ _ S V f₀ g₀ f₁ g₁ hf hg h₀ h₁
  have H (i : ℕ) := hc i (R i) (U i) f₀ g₀ f₁ g₁ hf hg h₀ h₁
  have l := h.tendsto_solve R S f₁
  have z := k.tendsto_solve U V g₁
  exact ⟨limitEq (zeroTraceInitialIntervalRestriction htT J[false]).continuous
    (pairedLimit_left l) (pairedLimit_left z) (fun i => (H i).1),
    limitEq (zeroTraceInitialIntervalRestriction htT J[true]).continuous
    (pairedLimit_right l) (pairedLimit_right z) (fun i => (H i).2)⟩

end

variable [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

/-- Price-center compatibility survives the same approximation. -/
theorem cirPhysicalJetCentered_of_limit
    {A : ℕ → ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T}
    {P : ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T}
    (h : ∀ j, PairedGraphLimit (fun i => A i j) (P j)) {B₀ B₁ : ℝ}
    (R : ∀ i j, CIRPhysicalJetResolution hν hr (A i j) B₀ B₁)
    (hc : ∀ i, CIRPhysicalJetCentered hν hr (A i)) :
    CIRPhysicalJetCentered hν hr P := by
  intro _ _ S f₀ f₁ hf
  have H (i : ℕ) := hc i (R i) f₀ f₁ hf
  have l (j : ℤ) := (h j).tendsto_solve (fun i => R i j) (S j) (f₁.val.val j)
  exact ⟨fun j k => limitEq (cirZeroTraceTimeGraph_changeCenter hν hr j k false).continuous
    (pairedLimit_left (l j)) (pairedLimit_left (l k)) (fun i => (H i).1 j k),
    fun j k => limitEq (cirZeroTraceTimeGraph_changeCenter hν hr j k true).continuous
    (pairedLimit_right (l j)) (pairedLimit_right (l k)) (fun i => (H i).2 j k)⟩

end DufetelleMath.MathematicalFinance

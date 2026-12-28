/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ProductL2SectionIsometry
import Foundations.Analysis.ContinuousBandMixedProducts

/-! Compatibility of bounded price multipliers with the product-space factor sections. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

open DufetelleMath.MeasureTheory

section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (γ : Measure β) [SFinite μ] [SFinite γ]
  [SecondCountableTopology (Lp ℝ 2 γ)]

local notation "P" => (Lp ℝ 2 (μ.prod γ) : Type _)
local notation "H" => (Lp ℝ 2 γ : Type _)
local notation "S" => productL2SectionLinearIsometry μ γ

/-- A price-only scalar multiplier commutes with the factor-section map whenever
the product and the section candidate have the corresponding representatives. -/
theorem productL2Section_eq_of_scalarMul_ae (b : α → ℝ) (u w : P) (v : Lp H 2 μ)
    (hw : w =ᵐ[μ.prod γ] fun z => b z.1 • u z)
    (hv : v =ᵐ[μ] fun x => b x • S u x) : S w = v := by
  have hw' : ∀ᵐ x ∂μ, (fun y => w (x,y)) =ᵐ[γ] fun y => b x • u (x,y) :=
    Measure.ae_ae_of_ae_prod hw
  apply Lp.ext
  filter_upwards [productL2SectionLinearIsometry_apply_ae μ γ w,
    productL2SectionLinearIsometry_apply_ae μ γ u,hv,hw'] with x hWA hUA hP hW
  rw [hP]
  apply Lp.ext
  filter_upwards [hWA,hUA,hW,Lp.coeFn_smul (b x) (S u x)] with y hwy huy hxy hsmul
  exact hwy.trans (hxy.trans ((congrArg (fun a : ℝ => b x • a) huy.symm).trans hsmul.symm))

/-- The factor-section isometry intertwines the actual bounded scalar multiplications. -/
theorem productL2Section_bochnerScalarMul (b : Lp ℝ ⊤ μ) (B : Lp ℝ ⊤ (μ.prod γ)) (u : P)
    (hB : B =ᵐ[μ.prod γ] fun z => b z.1) :
    S (bochnerScalarMul B u) = bochnerScalarMul b (S u) :=
  productL2Section_eq_of_scalarMul_ae μ γ b u _ _
    ((bochnerScalarMul_ae B u).trans (hB.mono fun z hz => congrArg (fun c : ℝ => c • u z) hz))
    (bochnerScalarMul_ae b (S u))

end

variable {Band Factor : Type*} [TopologicalSpace Band] [CompactSpace Band] [MeasurableSpace Band]
  [BorelSpace Band] [SecondCountableTopology Band] [MeasurableSpace Factor]
  (μ : Measure Band) (γ : Measure Factor) [IsFiniteMeasure μ] [SFinite γ]
  [SecondCountableTopology (Lp ℝ 2 γ)]

local notation "P" => (Lp ℝ 2 (μ.prod γ) : Type _)
local notation "H" => (Lp ℝ 2 γ : Type _)
local notation "S" => productL2SectionLinearIsometry μ γ

omit [SecondCountableTopology Band] [IsFiniteMeasure μ] [SFinite γ]
  [SecondCountableTopology (Lp ℝ 2 γ)] in
private theorem memLp_productBandMultiplier (b : C(Band,ℝ)) :
    MemLp (fun z : Band × Factor => b z.1) ⊤ (μ.prod γ) :=
  memLp_top_of_bound (b.continuous.measurable.comp measurable_fst).aestronglyMeasurable ‖b‖
    (ae_of_all _ fun z => ContinuousMap.norm_coe_le_norm b z.1)

/-- The continuous band multiplier acting on price and factor jointly. -/
noncomputable def productBandScalarMul (b : C(Band,ℝ)) (u : P) : P :=
  bochnerScalarMul ((memLp_productBandMultiplier μ γ b).toLp _) u

omit [SecondCountableTopology Band] [IsFiniteMeasure μ] [SFinite γ]
  [SecondCountableTopology (Lp ℝ 2 γ)] in
/-- The joint product has the ordinary pointwise representative. -/
theorem productBandScalarMul_ae (b : C(Band,ℝ)) (u : P) :
    productBandScalarMul μ γ b u =ᵐ[μ.prod γ] fun z => b z.1 • u z := by
  let B := (memLp_productBandMultiplier μ γ b).toLp _
  filter_upwards [bochnerScalarMul_ae B u,(memLp_productBandMultiplier μ γ b).coeFn_toLp] with z hB hz
  exact hB.trans (congrArg (fun c : ℝ => c • u z) hz)

/-- Sectioning the physical product equals multiplying its factor-valued price field. -/
theorem productL2Section_productBandScalarMul (b : C(Band,ℝ)) (u : P) :
    S (productBandScalarMul μ γ b u) = continuousBandScalarMul b (S u) :=
  productL2Section_eq_of_scalarMul_ae μ γ b u _ _ (productBandScalarMul_ae μ γ b u)
    (continuousBandScalarMul_ae b (S u))

/-- The physical multiplier retains the product-space square budget by isometry. -/
theorem norm_productBandScalarMul_le (b : C(Band,ℝ)) (u : P) :
    ‖productBandScalarMul μ γ b u‖ ≤ ‖b‖*‖u‖ := by
  calc
    _ = ‖S (productBandScalarMul μ γ b u)‖ := ((productL2SectionLinearIsometry μ γ).norm_map _).symm
    _ = ‖continuousBandScalarMul b (S u)‖ := congrArg norm (productL2Section_productBandScalarMul μ γ b u)
    _ ≤ ‖b‖*‖S u‖ := norm_continuousBandScalarMul_le b (S u)
    _ = ‖b‖*‖u‖ := congrArg (‖b‖ * ·) ((productL2SectionLinearIsometry μ γ).norm_map u)

end DufetelleMath.Analysis

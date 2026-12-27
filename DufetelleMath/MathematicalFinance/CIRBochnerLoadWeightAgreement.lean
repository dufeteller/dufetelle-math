/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerLoad
import DufetelleMath.MathematicalFinance.CIRFluxWeightRestriction

/-! Compatible normalized flux data give compatible two-weight variational loads. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

noncomputable local instance cirBochnerLoadWeightGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirBochnerLoadWeightGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate μ[b] : Type)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "B[" b "]" => (Lp ℝ ⊤ μ[b] : Type)
local notation "W[" b "]" => (Lp B[b] ⊤ τ : Type)
local notation "H[" b "]" => (Lp ℝ 2 μ[b] : Type)
local notation "F[" b "]" => (Lp (H[b] × H[b]) 2 τ : Type)
local notation "Test[" b "," v "," c "]" =>
  cirEnergyFluxTestCoordinate hν hr j b v (Lp.aestronglyMeasurable c) (ae_norm_le_Lp_top c)

omit [IsLocallyFiniteMeasure μ[true]] in
/-- The factor form of the light test has no correction if the vertical
score vanishes in the light measure. -/
private theorem light_verticalTest_eq_zeroScore (σ : B[false])
    (hσ : σ =ᵐ[μ[false]] (0 : (ℝ × ℝ) → ℝ)) (u : V[false]) :
    Test[false,true,σ] u =
      cirEnergyFluxTestCoordinate hν hr j false true (B := 0)
        (b := (0 : (ℝ × ℝ) → ℝ)) aestronglyMeasurable_zero (ae_of_all _ fun _ => norm_zero.le) u := by
  apply Lp.ext
  have h₀ := cirEnergyFluxTestCoordinate_ae hν hr j false true
    (Lp.aestronglyMeasurable σ) (ae_norm_le_Lp_top σ) u
  have h₁ := cirEnergyFluxTestCoordinate_ae hν hr j false true (B := 0)
    (b := (0 : (ℝ × ℝ) → ℝ)) aestronglyMeasurable_zero (ae_of_all _ fun _ => norm_zero.le) u
  filter_upwards [h₀,h₁,hσ] with z hz hz' hσz
  exact hz.trans ((congrArg (fun c : ℝ => cirClosedEnergyGraph_component ν rate μ[false] 2 u z+
    c*Real.sqrt z.2*cirClosedEnergyGraph_component ν rate μ[false] 0 u z) hσz).trans hz'.symm)

/-- The same spatial flux pair gives the same load on a light test and
its divided heavy lift. -/
theorem cirPhysicalFluxPairSource_weight_agreement
    (L₀ σ₀ : B[false]) (L₁ σ₁ : B[true]) (f₀ : H[false] × H[false]) (f₁ : H[true] × H[true])
    (hL : L₁ =ᵐ[μ[false]] L₀) (hσ₀ : σ₀ =ᵐ[μ[false]] (0 : (ℝ × ℝ) → ℝ))
    (hσ₁ : σ₁ =ᵐ[μ[true]] fun z => (1+z.2)⁻¹)
    (hX : f₁.1 =ᵐ[μ[false]] f₀.1) (hY : f₁.2 =ᵐ[μ[false]] f₀.2) (v : cirInteriorTests) :
    cirPhysicalFluxPairSource hν hr j false L₀ σ₀ f₀ (cirInteriorTestOnGraph ν rate μ[false] v) =
      cirPhysicalFluxPairSource hν hr j true L₁ σ₁ f₁ (cirInteriorTestOnGraph ν rate μ[true] (cirHeavyDividedInteriorTest v)) := by
  let u := cirInteriorTestOnGraph ν rate μ[false] v
  let u' := cirInteriorTestOnGraph ν rate μ[true] (cirHeavyDividedInteriorTest v)
  have he := cirFluxFunctional_heavy_light_pairing hν hr j f₀.1 f₀.2 f₁.1 f₁.2
    (Lp.aestronglyMeasurable L₀) (Lp.aestronglyMeasurable L₁) (Lp.aestronglyMeasurable σ₁)
    (ae_norm_le_Lp_top L₀) (ae_norm_le_Lp_top L₁) (ae_norm_le_Lp_top σ₁) hX hY hL hσ₁ v
  let Z := cirEnergyFluxTestCoordinate hν hr j false true (B := 0)
    (b := (0 : (ℝ × ℝ) → ℝ)) aestronglyMeasurable_zero (ae_of_all _ fun _ => norm_zero.le)
  have hz : Test[false,true,σ₀] u = Z u := light_verticalTest_eq_zeroScore hν hr j σ₀ hσ₀ u
  change inner ℝ f₀.1 (Test[false,false,L₀] u)+inner ℝ f₀.2 (Test[false,true,σ₀] u) =
    inner ℝ f₁.1 (Test[true,false,L₁] u')+inner ℝ f₁.2 (Test[true,true,σ₁] u')
  rw [hz]
  exact he.symm

/-- The common physical normalized flux supplies the load compatibility
needed by the actual two-weight CIR inverse. -/
theorem cirBochnerFluxLoad_weight_agreement (L₀ : W[false]) (L₁ σ₁ : W[true]) (f₁ : F[true])
    (hL : ∀ᵐ t ∂τ, L₁ t =ᵐ[μ[false]] L₀ t)
    (hσ : ∀ᵐ t ∂τ, σ₁ t =ᵐ[μ[true]] fun z => (1+z.2)⁻¹) (v : cirInteriorTests) :
    let f₀ := cirBochnerFluxData_restrictHeavy hν hr j f₁
    let F₀ := cirBochnerTranslatedFluxLoad hν hr j false L₀ 0 f₀ 0
    let F₁ := cirBochnerTranslatedFluxLoad hν hr j true L₁ σ₁ f₁ 0
    ∀ᵐ t ∂τ, F₀ t (cirInteriorTestOnGraph ν rate μ[false] v) =
      F₁ t (cirInteriorTestOnGraph ν rate μ[true] (cirHeavyDividedInteriorTest v)) := by
  intro f₀ F₀ F₁
  filter_upwards [cirBochnerTranslatedFluxLoad_ae hν hr j false L₀ 0 f₀ 0,
    cirBochnerTranslatedFluxLoad_ae hν hr j true L₁ σ₁ f₁ 0,Lp.coeFn_zero B[false] ⊤ τ,
    hL,hσ,cirBochnerFluxData_restrictHeavy_ae hν hr j f₁] with t hp₀ hp₁ hZero hLt hσt hPair
  have h₀ : F₀ t = cirPhysicalFluxPairSource hν hr j false (L₀ t) 0 (f₀ t) := by
    simpa only [cirPriceShiftTestScore_zero,cirPriceShiftFluxPair_zero,ContinuousLinearMap.id_apply,
      show (0 : W[false]) t = 0 from hZero] using hp₀
  have h₁ : F₁ t = cirPhysicalFluxPairSource hν hr j true (L₁ t) (σ₁ t) (f₁ t) := by
    simpa only [cirPriceShiftTestScore_zero,cirPriceShiftFluxPair_zero,ContinuousLinearMap.id_apply] using hp₁
  rw [h₀,h₁]
  exact cirPhysicalFluxPairSource_weight_agreement hν hr j (L₀ t) 0 (L₁ t) (σ₁ t) (f₀ t) (f₁ t)
    hLt (Lp.coeFn_zero ℝ ⊤ μ[false]) hσt hPair.1.symm hPair.2.symm v

end DufetelleMath.MathematicalFinance

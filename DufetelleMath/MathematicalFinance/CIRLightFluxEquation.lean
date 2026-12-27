/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetTypes

/-! The two normalized test coordinates in the light physical source. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)

section Form

variable (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "H" => cirPhysicalJetPivot ν rate j false
local notation "V" => cirPhysicalJetGraph ν rate j false
local notation "F" => cirPhysicalJetSource ν rate j T false
local notation "W" => cirPhysicalJetCoefficient ν rate j T false
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe

/-- At translation zero the raw light source is the spatial pair of
normalized fluxes tested against the score-corrected energy coordinates. -/
theorem cirPhysicalJetLightLoad_ae (L : W) (f : F) :
    cirPhysicalJetLightLoad hν hr j L f =ᵐ[τ] fun t =>
      cirPhysicalFluxPairSource hν hr j false (L t) 0 (f t) := by
  filter_upwards [cirBochnerTranslatedFluxLoad_ae hν hr j false L 0 f 0,Lp.coeFn_zero B ⊤ τ]
    with t ht hz
  change (0 : W) t = 0 at hz
  simpa only [cirPriceShiftTestScore_zero,cirPriceShiftFluxPair_zero,ContinuousLinearMap.id_apply,hz]
    using ht

/-- Explicit action of the two components of a normalized light flux.
The test in the vertical direction has no score correction. -/
theorem cirPhysicalFluxPairSource_light_integral (L : B) (f : H × H) (v : V) :
    cirPhysicalFluxPairSource hν hr j false L 0 f v =
      ∫ z, f.1 z * (S 1 v z + L z * Real.sqrt (rate*z.2/ν) * S 0 v z) +
        f.2 z * S 2 v z ∂μe := by
  let X := cirEnergyFluxTestCoordinate hν hr j false false
    (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L)
  let Y := cirEnergyFluxTestCoordinate hν hr j false true
    (Lp.aestronglyMeasurable (0 : B)) (ae_norm_le_Lp_top (0 : B))
  refine (cirEnergyFluxFunctional_integral f.1 f.2 X Y v).trans (integral_congr_ae ?_)
  have hX : X v =ᵐ[μe] fun z => S 1 v z + L z * Real.sqrt (rate*z.2/ν) * S 0 v z :=
    cirEnergyFluxTestCoordinate_ae hν hr j false false (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L) v
  have hY : Y v =ᵐ[μe] fun z => S 2 v z + (0 : B) z * Real.sqrt z.2 * S 0 v z :=
    cirEnergyFluxTestCoordinate_ae hν hr j false true (Lp.aestronglyMeasurable (0 : B))
      (ae_norm_le_Lp_top (0 : B)) v
  filter_upwards [hX,hY,Lp.coeFn_zero ℝ ⊤ μe] with z hx hy hz
  rw [hx,hy,hz,Pi.zero_apply,zero_mul,zero_mul,add_zero]

end Form

end DufetelleMath.MathematicalFinance

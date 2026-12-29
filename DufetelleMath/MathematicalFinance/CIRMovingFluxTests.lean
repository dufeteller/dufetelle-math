/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFluxLoad
import DufetelleMath.MathematicalFinance.CIRMovingDividedGradient
import DufetelleMath.MathematicalFinance.CIRMovingCenterGradient

/-! The two physical flux components transform as one load under
both changes of test functions. -/
open MeasureTheory Set TopologicalSpace
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j k : ℤ)
local notation "μ[" i "," b "]" => cirEnergyMeasure ν rate (i:ℝ) b
local notation "H[" i "," b "]" => (Lp ℝ 2 (μ[i,b]) : Type)
local notation "V[" i "," b "]" => (cirClosedEnergyGraph ν rate (μ[i,b]) : Type)
local notation "T₀[" v "]" => cirInteriorTestOnGraph ν rate (μ[j,false]) v
local notation "T₁[" v "]" => cirInteriorTestOnGraph ν rate (μ[j,true]) (cirHeavyDividedInteriorTest v)

theorem cirMovingFluxLoad_dividedTest
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
    (d : CIRMovingDriftAt B) (α : ℝ)
    (f : H[j,false] × H[j,false]) (g : H[j,true] × H[j,true])
    (hx : f.1 =ᵐ[μ[j,false]] g.1) (hy : f.2 =ᵐ[μ[j,false]] g.2) (v : cirInteriorTests) :
    cirMovingFluxLoad hν hr j false d α f (T₀[v]) =
      cirMovingFluxLoad hν hr j true d α g (T₁[v]) := by
  rw [cirMovingFluxLoad_apply,cirMovingFluxLoad_apply]
  exact congrArg₂ (· + ·)
    (cirMovingWeight_inner hν hr (j:ℝ) _ _ _ _ hx (cirMovingDividedTest_horizontal hν hr (j:ℝ) d v))
    (cirMovingWeight_inner hν hr (j:ℝ) _ _ _ _ hy (cirMovingDividedTest_vertical hν hr (j:ℝ) α v))

theorem cirMovingFluxLoad_changeCenter (b : Bool)
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) b)]
    {d e : CIRMovingDriftAt B} (hd : CIRMovingRelatedDrifts j k d e)
    (α : ℝ) (f : H[j,b] × H[j,b]) (g : H[k,b] × H[k,b])
    (hx : g.1 =ᵐ[μ[j,b]] f.1) (hy : g.2 =ᵐ[μ[j,b]] f.2) :
    cirMovingFluxLoad hν hr k b e α g =
      cirEnergyGraph_changeCenterDual hν hr (j:ℝ) (k:ℝ) b (cirMovingFluxLoad hν hr j b d α f) := by
  ext v
  change _ = cirMovingFluxLoad hν hr j b d α f
    (cirEnergyGraph_changeCenterTestAdjoint hν hr (j:ℝ) (k:ℝ) b v)
  rw [cirMovingFluxLoad_apply,cirMovingFluxLoad_apply]
  exact congrArg₂ (· + ·)
    (cirMovingCenter_inner hν hr j k b _ _ _ _ hx (cirMovingCenterTest_horizontal hν hr j k b hd v))
    (cirMovingCenter_inner hν hr j k b _ _ _ _ hy (cirMovingCenterTest_vertical hν hr j k b α v))

end DufetelleMath.MathematicalFinance

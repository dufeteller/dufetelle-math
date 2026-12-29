/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFullCenterAgreement
import DufetelleMath.MathematicalFinance.CIRMovingLightDiagonal

/-! Order-zero resolution across all price bands for a common market.
There is no auxiliary price-space representative among the inputs. -/
open MeasureTheory Set TopologicalSpace
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ν rate a₀ a₁ r B T ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) true)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : ℤ → Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "Θ" => Icc (0:ℝ) T
local notation "U" => BoundedContinuousFunction ℝ ℝ

def HasCIRMovingFullResolution : Prop :=
  (∀ j, HasCIRMovingLightDiagonal hν hr j s (d j) hT hT') ∧
  (∀ j, HasCIRMovingFullTwoWeightInverse hν hr j s (d j) hT hT') ∧
  (∀ j k, HasCIRMovingFullCenterAgreement hν hr j k s (d j) (d k) hT hT')

theorem exists_cirMovingFullResolution (hξ : 0 < ξ)
    (h : ∀ j, HasCIRMovingPricePath s (d j))
    (hc : ∀ j, HasCIRMovingCovariance s (d j) ν rate ξ)
    (hd : ∀ j k t, CIRMovingRelatedDrifts j k (d j t) (d k t))
    (a D : C(Θ,U)) (ha : ∀ t x, a t x = (s t).a x) (hD : ∀ j t x, D t x = (d j t).D x) :
    HasCIRMovingFullResolution hν hr s d hT hT' := by
  let p (j : ℤ) := Classical.choice
    (exists_cirMovingScalarData j s (d j) hT (h j) a D ha (hD j))
  exact ⟨fun j => exists_cirMovingLightDiagonal hν hr j s (d j) hT hT' (p j) hξ (h j) (hc j),
    fun j => exists_cirMovingFullTwoWeightInverse hν hr j s (d j) hT hT' (p j) hξ (h j) (hc j),
    fun j k => cirMovingFullCenterAgreement hν hr j k s (d j) (d k) hT hT'
      (p k) (hc k) hξ (h k) (hd j k)⟩

end DufetelleMath.MathematicalFinance

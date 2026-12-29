/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingJetSolution
import DufetelleMath.MathematicalFinance.CIRMovingJetTransport
import DufetelleMath.MathematicalFinance.CIRPhysicalJetCenters

/-! Any choice of the local inverse maps preserves both centers on
compatible physical flux data. -/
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

theorem cirMovingJetCentered
    (hd : ∀ j k t, CIRMovingRelatedDrifts j k (d j t) (d k t))
    {P : ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j:ℝ) T}
    (hp : ∀ j, IsCIRMovingJetEquation hν hr j s (d j) hT hT' (P j)) :
    CIRPhysicalJetCentered hν hr P := by
  intro a b E f g hs
  have he (j : ℤ) := cirMovingJetSolution_iff hν hr j s (d j) hT hT' (hp j)
    (E j) (f.val.val j) (g.val.val j) (hs j)
  have heq (j k : ℤ) :
      (cirZeroTraceTimeGraph_changeCenter hν hr j k false ((E j).solve (g.val.val j)).1,
       cirZeroTraceTimeGraph_changeCenter hν hr j k true ((E j).solve (g.val.val j)).2) =
      (E k).solve (g.val.val k) := by
    let u := (E j).solve (g.val.val j)
    have hf := cirUniformFluxDataFamily_changeCenter_ae (T := T) (zero_lt_one.trans hν) hr false f j k
    have hg := cirUniformFluxDataFamily_changeCenter_ae (T := T) (zero_lt_one.trans hν) hr true g j k
    have h₀ := (he j u.1 u.2).mpr rfl
    have h₁ := cirMovingJetTransport hν hr j k s (d j) (d k) hT hT' (hd j k)
      (f.val.val j) (g.val.val j) (f.val.val k) (g.val.val k) u.1 u.2 hf hg h₀
    exact (he k _ _).mp h₁
  exact ⟨fun j k => congrArg Prod.fst (heq j k),fun j k => congrArg Prod.snd (heq j k)⟩

end DufetelleMath.MathematicalFinance

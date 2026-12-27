/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandStepMass
import DufetelleMath.MathematicalFinance.CIRMovingLightFamilies
import DufetelleMath.MathematicalFinance.CIRRegularReference

/-! Reference conditions on the clock used to price marked observations. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T T₀ : ℝ} (hT : 0 ≤ T)

local notation "Θ" => Icc (0 : ℝ) T
local notation "I" => Icc (0 : ℝ) T₀
local notation "at₀[" ι "," t "]" => ι (clampTimeInterval hT t)
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "W" => (I → ℝ → ℝ)

/-- The reference ratio and its two score identities on the physical
interval. The time selection agrees with the original market clock. -/
def HasCIRPricingReference (ν rate : ℝ) (Q : Path) (q c r : W) (ι : Θ → I) : Prop :=
  ∃ f g : Path, IsCIRBandReference ν rate T Q f ∧ IsCIRMovingRatio T f g ∧
    ∀ t : Θ, Continuous (c (ι t)) ∧
      (∀ x, deriv (f t.val) x = -(cirPriceBandScore 0 x - q (ι t) x) * f t.val x) ∧
      (∀ x, g t.val x = r (ι t) x * f t.val x)

theorem HasCIRPricingReference.profile {Q : Path} {q c r : W} {ι : Θ → I}
    (h : HasCIRPricingReference ν rate Q q c r ι)
    (w p : Θ → ℝ → ℝ) (hw : ∀ t, ContDiff ℝ 1 (w t)) (hp : ∀ t, Continuous (p t)) :
    ∃ f g : Path, IsCIRBandReference ν rate T Q f ∧
      IsCIRBandProfile T (fun t => q (at₀[ι,t])) (fun t => c (at₀[ι,t])) (fun t => r (at₀[ι,t]))
        (fun t => w (clampTimeInterval hT t)) (fun t => deriv (w (clampTimeInterval hT t)))
        (fun t => p (clampTimeInterval hT t)) f g := by
  obtain ⟨f,g,href,hm,hc⟩ := h
  refine ⟨f,g,href,hm,fun u hu => ?_⟩
  have hi := Ioo_subset_Icc_self hu
  simp only [clampTimeInterval_apply_of_mem hT hi]
  have h₀ := hc ⟨u,hi⟩
  exact ⟨hw _,fun _ => trivial,h₀.1,hp _,h₀.2⟩

end DufetelleMath.MathematicalFinance

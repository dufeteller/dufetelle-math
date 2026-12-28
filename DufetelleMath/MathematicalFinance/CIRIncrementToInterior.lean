/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalInteriorBranch

/-! Interior path law and pricing operators for a physical branch with analytic increments. -/

open MeasureTheory Set

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Mark[" n "]" => CIRWeakMarket T (n+1)
local notation "Θ" => Icc (0 : ℝ) T
local notation "I" => Icc (0 : ℝ) T₀
local notation "j₀" => ((0 : ℤ) : ℝ)

/-- The pricing reference already supplies the regularity of the density ratio.
A bounded Borel covariance then suffices for the continuous interior law. -/
theorem HasCIRPhysicalIncrementBranch.interior (n : ℕ) (hs : 2 ≤ n+1)
    (ε : ℝ) (Good : Mark[n] → X[n] → Prop) (a ξ : ℝ)
    (q c r : I → ℝ → ℝ) (incl : Θ → I) {η Q C N k β : ℝ}
    (hi : Measurable incl) (hk : 0 < k) (hβ : 0 ≤ β)
    (href : HasCIRFrozenBand hν hr ξ j₀ a q c r Q C N k β)
    (htol : IsCIRLightTolerance hν hr ξ j₀ a Q C k η)
    (Qp : ℝ → ℝ → ℝ) (hp : HasCIRPricingReference ν rate Qp q c r incl)
    (hc : IsCIRBoundedSlice (fun z : Θ × ℝ => c (incl z.1) z.2))
    (hb : HasCIRPhysicalIncrementBranch hν hr hT n hs ε (cirIncrementJetTolerance η) Good) :
    HasCIRPhysicalInteriorBranch hν hr hT n hs ε (cirIncrementJetTolerance η) Good a ξ
      Qp q c r incl := by
  have hpath : HasCIRPathReference ν rate Qp c incl := by
    obtain ⟨f,g,hbnd,hm,hc₀⟩ := hp
    refine ⟨?_,fun t => (hc₀ t).1,hc.2⟩
    obtain ⟨M,_,hM,_⟩ := hm.2.2.2.2
    have he (t : Θ) (x : ℝ) := (hbnd t.val t.prop).2 x
    refine ⟨fun t => (hbnd t.val t.prop).1,?_,?_,|M|,abs_nonneg _,?_⟩
    · intro t
      rw [← funext (he t)]
      exact (hm.1 t.val t.prop).continuous
    · intro x
      rw [← funext (fun t => he t x)]
      exact (hm.2.1 x).comp_continuous continuous_subtype_val (fun t => t.prop)
    · intro t x
      rw [← he t x]
      exact (hM t.val t.prop x).1.trans (le_abs_self _)
  have hmark := HasCIRPhysicalIncrementBranch.marked hν hr hT n hs ε Good a ξ q c r incl
    hi hk hβ href htol hb
  have hprice := HasCIRPhysicalMarkedBranch.pricing hν hr hT n hs ε _ Good a ξ Qp q c r incl hp hmark
  have hlaw := HasCIRPhysicalPricingBranch.paths hν hr hT n hs ε _ Good a ξ Qp q c r incl hpath hprice
  have hexp := HasCIRPhysicalPathBranch.expected hν hr hT n hs ε _ Good a ξ Qp q c r incl hpath.1 hlaw
  exact HasCIRPhysicalExpectedBranch.interior hν hr hT n hs ε _ Good a ξ Qp q c r incl hc hexp

end DufetelleMath.MathematicalFinance

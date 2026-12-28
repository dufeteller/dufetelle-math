/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPricingEvolution

/-! Positive physical evolution associated with the two observed increments. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ : ℝ)

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "I₀" => Icc (0 : ℝ) T₀
local notation "cl" => clampTimeInterval hT

/-- The steps are tied to the physical coefficients of this market,
and the signed forward equation uses those same increments. -/
def HasCIRPricingOperators (a : ℝ) (Q : Path) (q c r : I₀ → ℝ → ℝ) (ι : Θ → I₀)
    (w p : Θ → ℝ → ℝ) : Prop :=
  let _ := cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
  ∃ Z : ℝ → ℝ → Op,
    (∀ s t, s ≤ t → IsCIRBandStep hν hr ξ 0 a (q ∘ ι ∘ cl) (c ∘ ι ∘ cl) (r ∘ ι ∘ cl)
      (fun t => w (cl t)) (fun t => deriv (w (cl t))) (fun t => p (cl t)) s t (Z s t)) ∧
    IsCIRPricingEvolution T ξ Q (fun t x => a*(1+w (cl t) x))
      (fun t x => c (ι (cl t)) x*(1+p (cl t) x)) Z

theorem HasCIRBandPriceAdjoint.operators {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] (hj : j = 0)
    {a : ℝ} {Q : Path} {q c r : I₀ → ℝ → ℝ} {ι : Θ → I₀}
    (w p : D → Θ × ℝ → ℝ) (y : D)
    (h : HasCIRBandPriceAdjoint hν hr ξ j a q c r ι w
      (fun y z => deriv (fun x => w y (z.1,x)) z.2) p y)
    (href : HasCIRPricingReference ν rate Q q c r ι)
    (hw : ∀ t, ContDiff ℝ 1 (fun x => w y (t,x)))
    (hp : ∀ t, Continuous (fun x => p y (t,x))) :
    HasCIRPricingOperators hν hr hT ξ a Q q c r ι
      (fun t x => w y (t,x)) (fun t x => p y (t,x)) := by
  subst j
  exact HasCIRBandPriceAdjoint.pricingEvolution hν hr hT ξ
    (w := w) (p := p) (y₀ := y) (a := a) (q := q) (c := c) (r := r) (ι := ι) (@h) href hw hp

end DufetelleMath.MathematicalFinance

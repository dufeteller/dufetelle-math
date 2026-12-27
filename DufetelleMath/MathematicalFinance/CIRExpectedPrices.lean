/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPathPriceAdjoint

/-! A common choice of continuous laws for every signed observation grid. -/

open Filter MeasureTheory Set Metric
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ : ℝ)
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

local notation "Θ" => Icc (0 : ℝ) T
local notation "I₀" => Icc (0 : ℝ) T₀
local notation "Traj" => ContinuousMap (↥Θ) (ℝ × ℝ)

/-- The same law realizes the continuous dynamics and the marked prices
throughout the market ball. No measurable selection in the market is needed. -/
def HasCIRExpectedPrices (a : ℝ) (Q : ℝ → ℝ → ℝ) (q c r : I₀ → ℝ → ℝ) (ι : Θ → I₀)
    (w p : D → Θ × ℝ → ℝ) (ε : ℝ) : Prop :=
  let _ := cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
  ∃ R : D → Measure Traj, ∀ y ∈ ball (0 : D) ε,
    IsCIRRealizedPath hν hr hT ξ a Q q c r ι (fun t x => w y (t,x)) (fun t x => p y (t,x)) (R y) ∧
    HasCIRPathPriceAdjoint hν hr hT ξ a Q q c r ι w p R y

theorem hasCIRExpectedPrices_of_paths (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] (hj : j = 0)
    {a : ℝ} {Q : ℝ → ℝ → ℝ} {q c r : I₀ → ℝ → ℝ} {ι : Θ → I₀}
    (w p : D → Θ × ℝ → ℝ) {ε : ℝ} (hq : IsCIRRegularReference ν rate T Q)
    (h : ∀ y ∈ ball (0 : D) ε,
      HasCIRBandPriceAdjoint hν hr ξ j a q c r ι w
        (fun y z => deriv (fun x => w y (z.1,x)) z.2) p y ∧
      HasCIRPathOperators hν hr hT ξ a Q q c r ι
        (fun t x => w y (t,x)) (fun t x => p y (t,x))) :
    HasCIRExpectedPrices hν hr hT ξ a Q q c r ι w p ε := by
  subst j
  classical
  have hrp : ∀ y, ∃ R : Measure Traj, y ∈ ball (0 : D) ε →
      IsCIRRealizedPath hν hr hT ξ a Q q c r ι (fun t x => w y (t,x)) (fun t x => p y (t,x)) R := by
    intro y
    by_cases hy : y ∈ ball (0 : D) ε
    · have hv := HasCIRPathOperators.realization hν hr hT ξ (h y hy).2
      exact ⟨hv.choose,fun _ => hv.choose_spec⟩
    exact ⟨0,fun h' => (hy h').elim⟩
  choose R hR using hrp
  refine ⟨R,fun y hy => ⟨hR y hy,?_⟩⟩
  have he : ∀ᶠ u in 𝓝 y, u ∈ ball (0 : D) ε := isOpen_ball.mem_nhds hy
  intro n
  exact HasCIRBandPriceAdjoint.pathPrice hν hr hT ξ (w := w) (p := p) (h y hy).1 hq
    (he.mono fun u hu => hR u hu)

end DufetelleMath.MathematicalFinance

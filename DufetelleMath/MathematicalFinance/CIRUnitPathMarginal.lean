/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRealizedPath

/-! Marginals of the continuous realization obtained by evolving the unit density. -/

open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "Ω" => (Θ → State)
local notation "start" => (Subtype.mk 0 (And.intro le_rfl hT) : Θ)
local notation "law[" Q "," t "]" => cirPriceGammaLaw ν rate (Q (Subtype.val (t : Θ)))

include hν hr in
/-- The state law at each time has density given by the forward evolution
of the unit density relative to the reference law at that time. -/
theorem cirUnitPathMarginal {Q : ℝ → ℝ → ℝ} {Z : ℝ → ℝ → Op}
    {K : Θ → Θ → Kernel State State} {R : Measure Traj}
    (hq : IsCIRRegularReference ν rate T Q)
    (hK : IsL2KernelFlow (fun t : Θ => law[Q,t]) (fun s t => Z s.val t.val) K)
    (hp : HasTransitionLaw (fun t => K start t ∘ₘ law[Q,start]) K
      (R.map (fun w : Traj => (w : Ω))))
    (e : H) (he : ∀ᵐ z ∂μ, e z = 1) (t : Θ) :
    R.map (fun w => w t) =
      (law[Q,t]).withDensity (fun z => ENNReal.ofReal (Z 0 t.val e z)) := by
  have hc : Measurable (fun w : Traj => (w : Ω)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval i
  have hmap := hp.marginal t
  rw [Measure.map_map (measurable_pi_apply t) hc] at hmap
  have ha := (IsCIRRegularReference.pivotData hν hr hq).1 start
  have hu : (law[Q,start]).withDensity (fun z => ENNReal.ofReal (e z)) = law[Q,start] := by
    refine Eq.trans (withDensity_congr_ae ?_) withDensity_one
    filter_upwards [ha.ae_le he] with z hz
    rw [hz, ENNReal.ofReal_one, Pi.one_apply]
  have hn : ∀ᵐ z ∂μ, 0 ≤ e z := he.mono fun _ hz => hz.symm ▸ zero_le_one
  have ht := hK.transport start t t.prop.1 e hn
  rw [hu] at ht
  exact hmap.trans ht

end DufetelleMath.MathematicalFinance

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedHilbertPriceSobolevBand
import Foundations.Analysis.ContinuousClosedSubmoduleTimeLift

/-! Strong time-continuous band traces in the weighted Hilbert price graph. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)

local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "E" => (Lp H 2 μ : Type _)
local notation "K" => weightedHilbertPriceSobolevGraph (H := H) hw hp

/-- The state and derivative of a strong time trace have a bounded continuous
price-band representative when their weak identities hold almost everywhere in time. -/
theorem exists_continuousWeightedHilbertPriceBand {T : ℝ} (hT : 0 ≤ T)
    (a b : ℝ) (hb : 0 < b) (hB : ∀ x ∈ Ioc a (a+1), b ≤ w x)
    (u v : C(Icc (0 : ℝ) T,E)) (h₀ : (u ⟨0,le_rfl,hT⟩,v ⟨0,le_rfl,hT⟩) ∈ K)
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (u (clampTimeInterval hT t),v (clampTimeInterval hT t)) ∈ K) :
    ∃ r : C(Icc (0 : ℝ) T,C(Icc a (a+1),H)), ‖r‖ ≤ (2*(Real.sqrt b)⁻¹)*max ‖u‖ ‖v‖ ∧
      ∀ t, ∀ᵐ x ∂volume, ∀ hx : x ∈ Icc a (a+1), r t ⟨x,hx⟩ = u t x := by
  let p : C(Icc (0 : ℝ) T,E × E) := ⟨fun t => (u t,v t),u.continuous.prodMk v.continuous⟩
  let A := continuousTimePath_closedSubmoduleLift hT K (isClosed_weightedHilbertPriceSobolevGraph hw hp) p h₀ h
  have hAnorm : ‖A‖ ≤ max ‖u‖ ‖v‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change max ‖u t‖ ‖v t‖ ≤ max ‖u‖ ‖v‖
    exact max_le_max (ContinuousMap.norm_coe_le_norm u t) (ContinuousMap.norm_coe_le_norm v t)
  obtain ⟨L,hL,hRep⟩ := exists_weightedHilbertPriceSobolevBandOperator (H := H) hw hp a b hb hB
  let r : C(Icc (0 : ℝ) T,C(Icc a (a+1),H)) := ⟨fun t => L (A t),L.continuous.comp A.continuous⟩
  have hRnorm : ‖r‖ ≤ (2*(Real.sqrt b)⁻¹)*max ‖u‖ ‖v‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    exact (L.le_opNorm (A t)).trans (mul_le_mul hL ((ContinuousMap.norm_coe_le_norm A t).trans hAnorm)
      (norm_nonneg _) (by positivity))
  exact ⟨r,hRnorm,fun t => hRep (A t)⟩

end DufetelleMath.Analysis

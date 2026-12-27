/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRNegativePartLocality
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The exact negative-part test defines square-integrable Bochner paths. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0

include hν hr in
/-- Taking the exact negative part preserves strong measurability in the
physical energy graph. The pivot map is a measurable embedding. -/
theorem stronglyMeasurable_cirEnergyNegativePart {X : Type*} [MeasurableSpace X]
    {u : X → V} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun t => cirEnergyNegativePart j heavy (u t)) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μ) := inferInstance
  let : SecondCountableTopology V := inferInstanceAs (SecondCountableTopology (cirClosedEnergyGraph ν rate μ))
  let : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μ
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let J : V →L[ℝ] H := S
  have he : MeasurableEmbedding (J : V → H) := J.continuous.measurableEmbedding
    (cirClosedEnergyGraph_state_injective hν hr j heavy)
  apply Measurable.stronglyMeasurable
  apply he.measurable_comp_iff.mp
  have eq : ((J : V → H) ∘ fun t => cirEnergyNegativePart j heavy (u t)) =
      (fun z : H => Lp.negPart z) ∘ (J : V → H) ∘ u := by
    funext t
    exact cirEnergyNegativePart_value j heavy (u t)
  rw [eq]
  exact Lp.continuous_negPart.measurable.comp (J.continuous.measurable.comp hu.measurable)

include hν hr in
/-- Square-integrability in the physical Bochner graph is preserved by the exact negative part. -/
theorem memLp_cirEnergyNegativePart {X : Type*} [MeasurableSpace X] {m : Measure X}
    {u : X → V} (hu : MemLp u 2 m) :
    MemLp (fun t => cirEnergyNegativePart j heavy (u t)) 2 m := by
  let h := hu.aestronglyMeasurable
  have hm := stronglyMeasurable_cirEnergyNegativePart hν hr j heavy h.stronglyMeasurable_mk
  have hm' : AEStronglyMeasurable (fun t => cirEnergyNegativePart j heavy (u t)) m :=
    hm.aestronglyMeasurable.congr (h.ae_eq_mk.symm.fun_comp (cirEnergyNegativePart j heavy))
  exact hu.mono hm' (ae_of_all _ fun t => cirEnergyNegativePart_norm_le j heavy (u t))

end DufetelleMath.MathematicalFinance

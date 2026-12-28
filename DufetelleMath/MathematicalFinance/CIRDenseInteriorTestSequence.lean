/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMeanEnergyProjection
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Countable compact tests in the closed CIR energy graph. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace DufetelleMath.MathematicalFinance

/-- The compact interior test jets have a countable dense sequence in the
closed energy graph. -/
theorem exists_dense_cirInteriorTest_sequence (ν rate : ℝ)
    (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ] :
    ∃ v : ℕ → cirInteriorTests, DenseRange (fun n => cirInteriorTestOnGraph ν rate μ (v n)) := by
  let test := cirInteriorTestOnGraph ν rate μ
  let R := range test
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μ) := inferInstance
  let : SecondCountableTopology ↥(cirClosedEnergyGraph ν rate μ) := inferInstance
  let : Nonempty R := ⟨⟨test 0, ⟨0, rfl⟩⟩⟩
  obtain ⟨r, hr⟩ := exists_dense_seq R
  choose v hv using (fun n => (r n).property)
  refine ⟨v, ?_⟩
  have hd := (denseRange_cirInteriorTestOnGraph ν rate μ).denseRange_val.comp hr continuous_subtype_val
  have he : (fun n => test (v n)) = fun n => (r n).val := funext hv
  change DenseRange (fun n => test (v n))
  rwa [he]

end DufetelleMath.MathematicalFinance

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.CompletedConditionalExpectation
import Foundations.MeasureTheory.ConditionalLaw

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section

-- Keep the historical measurability and integrability arguments for existing callers.
set_option linter.unusedVariables false in
/-- Transfer a conditional mean from the joint law to any random pair
with that law. The conditioning sigma-algebra is exactly that generated
by the first coordinate on the new probability space. -/
theorem conditionalExpectation_of_pair_law
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsFiniteMeasure μ] (κ : Measure (X×Y)) [IsFiniteMeasure κ]
    (Z : Ω→X×Y) (hZ : Measurable Z) (hLaw : μ.map Z=κ)
    (V : X×Y→ℝ) (M : X→ℝ) (hVm : Measurable V) (hMm : Measurable M)
    (hVi : Integrable V κ) (hMi : Integrable (fun z : X×Y=>M z.1) κ)
    (he : (fun z : X×Y=>M z.1)=ᵐ[κ]
      κ[V|MeasurableSpace.comap (Prod.fst : X×Y→X) inferInstance]) :
    (fun ω=>M (Z ω).1)=ᵐ[μ]
      μ[fun ω=>V (Z ω)|MeasurableSpace.comap (fun ω=>(Z ω).1) inferInstance] :=
  DufetelleMath.MeasureTheory.conditional_expectation_of_observable_law μ κ Z hZ hLaw Prod.fst
    measurable_fst V M hMm.stronglyMeasurable hVi he

end
end LSV

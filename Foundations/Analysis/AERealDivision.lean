import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-! # AEReal Division -/

open MeasureTheory Set Filter

namespace LSV
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem ae_real_div {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => f x/g x) μ :=
  (hf.aemeasurable.div hg.aemeasurable).aestronglyMeasurable

end
end LSV

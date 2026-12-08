import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Process.Adapted
import Mathlib.Topology.Order.ProjIcc

/-! Progressive processes and their time primitives on a closed real interval. -/

open MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace DufetelleMath.Probability

noncomputable section

/-- Extend a process by its endpoint values outside the time interval. -/
def progressiveRealExtension {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} (U : Icc a b → Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  U (projIcc a b hab s) ω

theorem progressiveRealExtension_measurable
    {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))
    (U : Icc a b → Ω → ℝ) (hU : IsStronglyProgressive ℱ U) :
    Measurable (fun w : ℝ × Ω => progressiveRealExtension hab U w.1 w.2) := by
  let tT : Icc a b := ⟨b, hab, le_rfl⟩
  have hm : @Measurable (ℝ × Ω) (Iic tT × Ω)
      ((inferInstance : MeasurableSpace ℝ).prod (ℱ tT))
      ((inferInstance : MeasurableSpace (Iic tT)).prod (ℱ tT))
      (fun w => (⟨projIcc a b hab w.1, (projIcc a b hab w.1).2.2⟩, w.2)) :=
    (((continuous_projIcc (h := hab)).measurable.comp measurable_fst).subtype_mk).prodMk measurable_snd
  exact (((hU tT).comp_measurable hm).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.le tT)))).measurable

/-- The time integral of a progressive field up to each time is adapted. -/
theorem progressivePrimitive_adapted
    {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))
    (U : Icc a b → Ω → ℝ) (hU : IsStronglyProgressive ℱ U) :
    StronglyAdapted ℱ (fun t u => ∫ s in Ioc a t.1, progressiveRealExtension hab U s u) := by
  intro t
  let G := fun s u => U (min (projIcc a b hab s) t) u
  have hm : @Measurable (ℝ × Ω) (Iic t × Ω)
      ((inferInstance : MeasurableSpace ℝ).prod (ℱ t))
      ((inferInstance : MeasurableSpace (Iic t)).prod (ℱ t))
      (fun w => (⟨min (projIcc a b hab w.1) t, by exact min_le_right (projIcc a b hab w.1) t⟩, w.2)) :=
    (((continuous_projIcc (h := hab)).measurable.comp measurable_fst).min measurable_const).subtype_mk.prodMk measurable_snd
  have hG : StronglyMeasurable[((inferInstance : MeasurableSpace ℝ).prod (ℱ t))]
      (fun w : ℝ × Ω => G w.1 w.2) := (hU t).comp_measurable hm
  let : MeasurableSpace Ω := ℱ t
  have hi : StronglyMeasurable[ℱ t] (fun u => ∫ s in Ioc a t.1, G s u) := hG.integral_prod_left'
  convert hi using 1
  funext u
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  change U (projIcc a b hab s) u = U (min (projIcc a b hab s) t) u
  rw [min_eq_left]
  change max a (min b s) ≤ t.1
  exact max_le t.2.1 ((min_le_right _ _).trans hs.2)

end
end DufetelleMath.Probability

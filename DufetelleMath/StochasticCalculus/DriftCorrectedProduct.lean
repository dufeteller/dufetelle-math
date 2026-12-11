import DufetelleMath.Probability.ProgressivePrimitiveProduct
import DufetelleMath.StochasticCalculus.MartingalePrimitiveProduct

/-! Remove absolutely continuous drifts from a raw product compensator. -/

open MeasureTheory Set Filter
open DufetelleMath.Probability

namespace DufetelleMath.StochasticCalculus

/-- Raw product compensation for the two coordinates with their time primitives added. -/
noncomputable def driftAddedRawProduct {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} (M N U V c : Icc a b → Ω → ℝ) (t : Icc a b) (u : Ω) : ℝ :=
  (M t u + progressivePrimitive hab U t u) * (N t u + progressivePrimitive hab V t u) -
    ∫ s in Ioc a t.1,
      (progressiveRealExtension hab M s u +
        progressiveRealExtension hab (progressivePrimitive hab U) s u) *
          progressiveRealExtension hab V s u +
      (progressiveRealExtension hab N s u +
        progressiveRealExtension hab (progressivePrimitive hab V) s u) *
          progressiveRealExtension hab U s u + progressiveRealExtension hab c s u

/-- Subtracting the two primitive corrections leaves the compensated product.
The drift, compensator and cross terms need only be integrable on the given path. -/
theorem driftCorrectedProduct_eq {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} (M N U V c : Icc a b → Ω → ℝ) (u : Ω) (t : Icc a b)
    (hU : IntegrableOn (fun s => progressiveRealExtension hab U s u) (Ioc a b))
    (hV : IntegrableOn (fun s => progressiveRealExtension hab V s u) (Ioc a b))
    (hc : IntegrableOn (fun s => progressiveRealExtension hab c s u) (Ioc a b))
    (hUN : IntegrableOn (fun s => progressiveRealExtension hab U s u *
      progressiveRealExtension hab N s u) (Ioc a t.1))
    (hVM : IntegrableOn (fun s => progressiveRealExtension hab V s u *
      progressiveRealExtension hab M s u) (Ioc a t.1)) :
    M t u * N t u - progressivePrimitive hab c t u =
      driftAddedRawProduct hab M N U V c t u -
        martingalePrimitiveProduct hab N U t u - martingalePrimitiveProduct hab M V t u := by
  let F := fun s => progressiveRealExtension hab U s u
  let G := fun s => progressiveRealExtension hab V s u
  let X := fun s => progressiveRealExtension hab M s u
  let Y := fun s => progressiveRealExtension hab N s u
  let A := fun s => progressiveRealExtension hab (progressivePrimitive hab U) s u
  let B := fun s => progressiveRealExtension hab (progressivePrimitive hab V) s u
  let C := fun s => progressiveRealExtension hab c s u
  have hs : Ioc a t.1 ⊆ Ioc a b := Ioc_subset_Ioc le_rfl t.2.2
  have hA : Continuous A := (progressivePrimitive_continuous hab U u hU).comp continuous_projIcc
  have hB : Continuous B := (progressivePrimitive_continuous hab V u hV).comp continuous_projIcc
  have hAG := (hV.mono_set hs).continuousOn_mul_of_subset hA.continuousOn
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hBF := (hU.mono_set hs).continuousOn_mul_of_subset hB.continuousOn
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hCt : IntegrableOn C (Ioc a t.1) := hc.mono_set hs
  have hi : (∫ s in Ioc a t.1, (X s + A s) * G s + (Y s + B s) * F s + C s) =
      (∫ s in Ioc a t.1, F s * Y s) + (∫ s in Ioc a t.1, G s * X s) +
        (∫ s in Ioc a t.1, A s * G s + B s * F s) + (∫ s in Ioc a t.1, C s) := by
    calc
      _ = ∫ s in Ioc a t.1, ((F s * Y s + G s * X s) + (A s * G s + B s * F s)) + C s :=
        integral_congr_ae (ae_of_all _ fun s => by ring)
      _ = ((∫ s in Ioc a t.1, F s * Y s + G s * X s) +
          (∫ s in Ioc a t.1, A s * G s + B s * F s)) + (∫ s in Ioc a t.1, C s) :=
        (integral_add' ((hUN.add hVM).add (hAG.add hBF)) hCt).trans
          (congrArg (fun r : ℝ => r + ∫ s in Ioc a t.1, C s) (integral_add' (hUN.add hVM) (hAG.add hBF)))
      _ = _ := by rw [show (∫ s in Ioc a t.1, F s * Y s + G s * X s) = _ from integral_add' hUN hVM]
  have hp := progressivePrimitive_product hab U V u t hU hV
  change progressivePrimitive hab U t u * progressivePrimitive hab V t u =
    ∫ s in Ioc a t.1, A s * G s + B s * F s at hp
  change M t u * N t u - (∫ s in Ioc a t.1, C s) =
    ((M t u + progressivePrimitive hab U t u) * (N t u + progressivePrimitive hab V t u) -
      (∫ s in Ioc a t.1, (X s + A s) * G s + (Y s + B s) * F s + C s)) -
    (progressivePrimitive hab U t u * N t u - (∫ s in Ioc a t.1, F s * Y s)) -
    (progressivePrimitive hab V t u * M t u - (∫ s in Ioc a t.1, G s * X s))
  rw [hi, ← hp]
  ring

/-- Remove the two drift corrections from a raw product martingale.
Strongly progressive bounded martingale drivers may have discontinuous paths. -/
theorem driftCorrectedProduct_martingale {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ℱ : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)) [SigmaFiniteFiltration μ ℱ]
    (M N : Icc a b → Ω → ℝ) (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (hMp : IsStronglyProgressive ℱ M) (hNp : IsStronglyProgressive ℱ N)
    (K : ℝ) (hMb : ∀ᵐ u ∂μ, ∀ t, ‖M t u‖ ≤ K) (hNb : ∀ᵐ u ∂μ, ∀ t, ‖N t u‖ ≤ K)
    (U V c : Icc a b → Ω → ℝ)
    (hU : IsStronglyProgressive ℱ U) (hV : IsStronglyProgressive ℱ V) (hc : IsStronglyProgressive ℱ c)
    (hiU : Integrable (fun w : ℝ × Ω => progressiveRealExtension hab U w.1 w.2)
      ((volume.restrict (Ioc a b)).prod μ))
    (hiV : Integrable (fun w : ℝ × Ω => progressiveRealExtension hab V w.1 w.2)
      ((volume.restrict (Ioc a b)).prod μ))
    (hic : Integrable (fun w : ℝ × Ω => progressiveRealExtension hab c w.1 w.2)
      ((volume.restrict (Ioc a b)).prod μ))
    (hR : Martingale (driftAddedRawProduct hab M N U V c) ℱ μ) :
    Martingale (fun t u => M t u * N t u - progressivePrimitive hab c t u) ℱ μ := by
  have hNU := martingalePrimitiveProduct_martingale_of_progressive hab μ ℱ N hN hNp K hNb U hU hiU
  have hMV := martingalePrimitiveProduct_martingale_of_progressive hab μ ℱ M hM hMp K hMb V hV hiV
  have hUN := progressive_integrable_mul_bounded_process hab μ ℱ N hNp K hNb U hiU
  have hVM := progressive_integrable_mul_bounded_process hab μ ℱ M hMp K hMb V hiV
  apply ((hR.sub hNU).sub hMV).congr
    (fun t => ((hM.stronglyAdapted t).mul (hN.stronglyAdapted t)).sub
      (progressivePrimitive_adapted hab ℱ c hc t))
  intro t
  filter_upwards [hiU.prod_left_ae, hiV.prod_left_ae, hic.prod_left_ae,
    hUN.prod_left_ae, hVM.prod_left_ae] with u hu hv hcu hun hvm
  have hs : Ioc a t.1 ⊆ Ioc a b := Ioc_subset_Ioc le_rfl t.2.2
  exact (driftCorrectedProduct_eq hab M N U V c u t hu hv hcu
    (IntegrableOn.mono_set hun hs) (IntegrableOn.mono_set hvm hs)).symm

end DufetelleMath.StochasticCalculus

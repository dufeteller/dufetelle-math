/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Limits.CommonOccupation
import LSV.Heston.Approximation.ScalarMarginal
import LSV.Heston.Limits.CalibratedFluxes
import LSV.Heston.Model.PhysicalCoefficients
import LSV.Heston.Model.PathPositivity
import LSV.ConditionalExpectationLawTransport
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set
open scoped ENNReal
namespace LSV.Heston

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- Density obtained by keeping the first coordinate and exponentiating the second. -/
def exponentialPushforwardDensity (p : α × ℝ → ℝ) (w : α × ℝ) : ℝ :=
  if 0 < w.2 then p (w.1, Real.log w.2) / w.2 else 0

private def exponentialCoordinate (w : α × ℝ) : α × ℝ := (w.1, Real.exp w.2)

private theorem exponentialCoordinate_measurable : Measurable (exponentialCoordinate (α := α)) :=
  measurable_fst.prodMk measurable_snd.exp

theorem exponentialPushforwardDensity_measurable {p : α × ℝ → ℝ} (hp : Measurable p) :
    Measurable (exponentialPushforwardDensity p) :=
  ((hp.comp (measurable_fst.prodMk measurable_snd.log)).div measurable_snd).piecewise
    (measurableSet_Ioi.preimage measurable_snd) measurable_const

omit [MeasurableSpace α] in
theorem exponentialPushforwardDensity_nonnegative {p : α × ℝ → ℝ} (hp : 0 ≤ p) :
    0 ≤ exponentialPushforwardDensity p := by
  intro w
  unfold exponentialPushforwardDensity
  split
  · exact div_nonneg (hp _) (le_of_lt ‹0 < w.2›)
  · exact le_rfl

private theorem lintegral_comp_exponential (g : ℝ → ℝ≥0∞) :
    (∫⁻ y in Ioi (0 : ℝ), g y) = ∫⁻ z, ENNReal.ofReal (Real.exp z) * g (Real.exp z) := by
  rw [← Real.range_exp, ← Set.image_univ]
  simpa only [Measure.restrict_univ, abs_of_pos (Real.exp_pos _)] using
    (lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
      (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt) Real.exp_injective.injOn g)

private theorem lintegral_exponential_density_mul (μ : Measure α) [SFinite μ]
    {p : α × ℝ → ℝ} (hp : Measurable p) (f : α × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f w * ENNReal.ofReal (exponentialPushforwardDensity p w)
      ∂μ.prod (volume : Measure ℝ)) =
    ∫⁻ w, f (exponentialCoordinate w) * ENNReal.ofReal (p w) ∂μ.prod (volume : Measure ℝ) := by
  have hL : Measurable (fun w => f w * ENNReal.ofReal (exponentialPushforwardDensity p w)) :=
    hf.mul (exponentialPushforwardDensity_measurable hp).ennreal_ofReal
  have hR : Measurable (fun w => f (exponentialCoordinate w) * ENNReal.ofReal (p w)) :=
    (hf.comp exponentialCoordinate_measurable).mul hp.ennreal_ofReal
  rw [lintegral_prod _ hL.aemeasurable, lintegral_prod _ hR.aemeasurable]
  apply lintegral_congr
  intro x
  let g := fun y => f (x,y) * ENNReal.ofReal (p (x,Real.log y)/y)
  have he : (fun y => f (x,y) * ENNReal.ofReal (exponentialPushforwardDensity p (x,y))) =
      (Ioi (0 : ℝ)).indicator g := by
    funext y
    by_cases hy : 0 < y
    · simp [g, exponentialPushforwardDensity, hy]
    · simp [g, exponentialPushforwardDensity, hy]
  rw [he, lintegral_indicator measurableSet_Ioi, lintegral_comp_exponential]
  apply lintegral_congr
  intro z
  dsimp [g,exponentialCoordinate]
  rw [Real.log_exp, mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  field_simp [Real.exp_ne_zero]

/-- Change of variables with the correct Jacobian, including the zero extension
to the nonpositive factor states. -/
private theorem map_exponential_density (μ : Measure α) [SFinite μ]
    {p : α × ℝ → ℝ} (hp : Measurable p) :
    ((μ.prod (volume : Measure ℝ)).withDensity (fun w => ENNReal.ofReal (p w))).map exponentialCoordinate =
    (μ.prod (volume : Measure ℝ)).withDensity (fun w => ENNReal.ofReal (exponentialPushforwardDensity p w)) := by
  ext s hs
  rw [Measure.map_apply exponentialCoordinate_measurable hs, withDensity_apply _ hs,
    withDensity_apply _ (exponentialCoordinate_measurable hs)]
  have he := lintegral_exponential_density_mul μ hp (s.indicator (fun _ => 1))
    (measurable_const.indicator hs)
  have hl : (fun w => s.indicator (fun _ => (1 : ℝ≥0∞)) w *
      ENNReal.ofReal (exponentialPushforwardDensity p w)) =
      s.indicator (fun w => ENNReal.ofReal (exponentialPushforwardDensity p w)) := by
    funext w
    by_cases hw : w ∈ s <;> simp [hw]
  have hr : (fun w => s.indicator (fun _ => (1 : ℝ≥0∞)) (exponentialCoordinate w) *
      ENNReal.ofReal (p w)) =
      (exponentialCoordinate ⁻¹' s).indicator (fun w => ENNReal.ofReal (p w)) := by
    funext w
    by_cases hw : exponentialCoordinate w ∈ s <;> simp [hw]
  rw [hl, hr, lintegral_indicator hs, lintegral_indicator (exponentialCoordinate_measurable hs)] at he
  exact he.symm

private theorem exponentialPushforwardDensity_integrable (μ : Measure α) [SFinite μ]
    {p : α × ℝ → ℝ} (hm : Measurable p) (h0 : 0 ≤ p)
    (hi : Integrable p (μ.prod (volume : Measure ℝ))) :
    Integrable (exponentialPushforwardDensity p) (μ.prod (volume : Measure ℝ)) := by
  refine ⟨(exponentialPushforwardDensity_measurable hm).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (exponentialPushforwardDensity_nonnegative h0))).2 ?_⟩
  have he := lintegral_exponential_density_mul μ hm (fun _ => 1) measurable_const
  simp only [one_mul] at he
  rw [he]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).1 hi.2

/-- Reassociation of a weighted product measure follows the same
measure-preserving map as the underlying product. -/
private theorem map_density_of_measurePreserving
    {β : Type*} [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (f : β → ℝ≥0∞) :
    (μ.withDensity (f ∘ e)).map e = ν.withDensity f := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
  have hi : (e ⁻¹' s).indicator (f ∘ e) = (s.indicator f) ∘ e := by
    funext w
    by_cases hw : e w ∈ s <;> simp [hw]
  rw [hi]
  exact he.lintegral_comp_emb e.measurableEmbedding _

def spaceTimeExp (w : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (w.1, (w.2.1, Real.exp w.2.2))

theorem spaceTimeExp_measurable : Measurable spaceTimeExp :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.exp)

def physicalOccupationDensity (p : ℝ × (ℝ × ℝ) → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  if 0 < w.2.2 then p (w.1, (w.2.1, Real.log w.2.2)) / w.2.2 else 0

theorem physicalOccupationDensity_measurable {p : ℝ × (ℝ × ℝ) → ℝ} (hp : Measurable p) :
    Measurable (physicalOccupationDensity p) :=
  ((hp.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.log))).div
    measurable_snd.snd).piecewise (measurableSet_Ioi.preimage measurable_snd.snd) measurable_const

theorem physicalOccupationDensity_nonnegative {p : ℝ × (ℝ × ℝ) → ℝ} (hp : 0 ≤ p) :
    0 ≤ physicalOccupationDensity p := by
  intro w
  unfold physicalOccupationDensity
  split
  · exact div_nonneg (hp _) (le_of_lt ‹0 < w.2.2›)
  · exact le_rfl

theorem map_physical_occupation_density (μ : Measure ℝ) [SFinite μ]
    {p : ℝ × (ℝ × ℝ) → ℝ} (hp : Measurable p) :
    ((μ.prod (volume : Measure (ℝ × ℝ))).withDensity
      (fun w => ENNReal.ofReal (p w))).map spaceTimeExp =
    (μ.prod (volume : Measure (ℝ × ℝ))).withDensity
      (fun w => ENNReal.ofReal (physicalOccupationDensity p w)) := by
  let Ω := μ.prod (volume : Measure (ℝ × ℝ))
  let Ψ := μ.prod (volume : Measure ℝ)
  let e : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e (Ψ.prod (volume : Measure ℝ)) Ω := by
    simpa only [← Measure.volume_eq_prod] using measurePreserving_prodAssoc μ
      (volume : Measure ℝ) (volume : Measure ℝ)
  have H := map_exponential_density Ψ (hp.comp e.measurable)
  have heq : spaceTimeExp ∘ e = e ∘ exponentialCoordinate := rfl
  change (Ω.withDensity (fun w => ENNReal.ofReal (p w))).map spaceTimeExp =
    Ω.withDensity (fun w => ENNReal.ofReal (physicalOccupationDensity p w))
  rw [← map_density_of_measurePreserving e he (fun w => ENNReal.ofReal (p w)),
    Measure.map_map spaceTimeExp_measurable e.measurable, heq,
    ← Measure.map_map e.measurable exponentialCoordinate_measurable]
  change (( (Ψ.prod (volume : Measure ℝ)).withDensity (fun w => ENNReal.ofReal ((p ∘ e) w))
    ).map exponentialCoordinate).map e = _
  rw [H]
  exact map_density_of_measurePreserving e he
    (fun w => ENNReal.ofReal (physicalOccupationDensity p w))

theorem physicalOccupationDensity_integrable (μ : Measure ℝ) [SFinite μ]
    {p : ℝ × (ℝ × ℝ) → ℝ} (hm : Measurable p) (h0 : 0 ≤ p)
    (hi : Integrable p (μ.prod (volume : Measure (ℝ × ℝ)))) :
    Integrable (physicalOccupationDensity p) (μ.prod (volume : Measure (ℝ × ℝ))) := by
  let Ω := μ.prod (volume : Measure (ℝ × ℝ))
  refine ⟨(physicalOccupationDensity_measurable hm).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (physicalOccupationDensity_nonnegative h0))).2 ?_⟩
  have he := congrArg (fun m : Measure (ℝ × (ℝ × ℝ)) => m univ)
    (map_physical_occupation_density μ hm)
  rw [Measure.map_apply spaceTimeExp_measurable MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at he
  rw [← he]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).1 hi.2

end
end LSV.Heston

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace LSV.Heston

noncomputable section

open HestonPreparation

theorem physicalPath_continuous {T : ℝ} :
    Continuous (physicalPath : C(Icc (0 : ℝ) T, ℝ × ℝ) → C(Icc (0 : ℝ) T, ℝ × ℝ)) :=
  ContinuousMap.continuous_postcomp physicalState

theorem physicalPath_map_eval (T : ℝ) (P : ProbabilityMeasure C(Icc (0 : ℝ) T, ℝ × ℝ))
    (t : Icc (0 : ℝ) T) :
    (P.map physicalPath).map (fun u => u t) = (P.map (fun u => u t)).map physicalState := by
  apply Subtype.ext
  change Measure.map (fun u : C(Icc (0 : ℝ) T, ℝ × ℝ) => u t)
      ((P : Measure C(Icc (0 : ℝ) T, ℝ × ℝ)).map physicalPath) =
    Measure.map physicalState ((P : Measure C(Icc (0 : ℝ) T, ℝ × ℝ)).map (fun u => u t))
  rw [Measure.map_map (ContinuousMap.measurable_eval _) physicalPath_continuous.measurable,
    Measure.map_map physicalState.continuous.measurable (ContinuousMap.measurable_eval _)]
  rfl

theorem physicalPath_occupation_map (T : ℝ) (hT : 0 ≤ T)
    (P : ProbabilityMeasure C(Icc (0 : ℝ) T, ℝ × ℝ)) :
    let Q := P.map physicalPath
    (compactTimeMeasure T)⊗ₘ narrowContinuousKernel (planarPathMarginal T hT Q)
      (planarPathMarginal_continuous T hT Q) =
    ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel (planarPathMarginal T hT P)
      (planarPathMarginal_continuous T hT P)).map spaceTimeExp := by
  intro Q
  rw [planarPathOccupation_eq_map T hT Q, planarPathOccupation_eq_map T hT P]
  let ev := fun w : ℝ × C(Icc (0 : ℝ) T, ℝ × ℝ) => (w.1, w.2 (scalarTimeClamp T hT w.1))
  have hev : Measurable ev := by dsimp [ev]; fun_prop
  have hΦ : Measurable (physicalPath : C(Icc (0 : ℝ) T, ℝ × ℝ) → C(Icc (0 : ℝ) T, ℝ × ℝ)) :=
    physicalPath_continuous.measurable
  change ((compactTimeMeasure T).prod ((P : Measure _).map physicalPath)).map ev =
    (((compactTimeMeasure T).prod (P : Measure _)).map ev).map spaceTimeExp
  have hProd := Measure.map_prod_map (compactTimeMeasure T) (P : Measure _) measurable_id hΦ
  rw [Measure.map_id] at hProd
  rw [hProd, Measure.map_map hev (measurable_id.prodMap hΦ),
    Measure.map_map spaceTimeExp_measurable hev]
  rfl

theorem physicalPath_pushforward_occupation_density (T : ℝ) (hT : 0 ≤ T)
    (P : ProbabilityMeasure C(Icc (0 : ℝ) T, ℝ × ℝ)) (p : ℝ × (ℝ × ℝ) → ℝ)
    (hp : Measurable p)
    (hocc : (compactTimeMeasure T)⊗ₘ narrowContinuousKernel (planarPathMarginal T hT P)
      (planarPathMarginal_continuous T hT P) =
      ((compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ))).withDensity
        (fun w => ENNReal.ofReal (p w))) :
    let Q := P.map physicalPath
    (compactTimeMeasure T)⊗ₘ narrowContinuousKernel (planarPathMarginal T hT Q)
      (planarPathMarginal_continuous T hT Q) =
      ((compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ))).withDensity
        (fun w => ENNReal.ofReal (physicalOccupationDensity p w)) := by
  dsimp only
  rw [physicalPath_occupation_map T hT P, hocc, map_physical_occupation_density _ hp]

theorem physicalPath_map_positive (T : ℝ)
    (P : ProbabilityMeasure C(Icc (0 : ℝ) T, ℝ × ℝ)) :
    ∀ᵐ u ∂(P.map physicalPath : Measure C(Icc (0 : ℝ) T, ℝ × ℝ)),
      ∀ t : Icc (0 : ℝ) T, 0 < (u t).2 := by
  let V : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioi 0
  have hV : IsOpen V := isOpen_Ioi.preimage continuous_snd
  have hS : MeasurableSet {u : C(Icc (0 : ℝ) T, ℝ × ℝ) | ∀ t, 0 < (u t).2} := by
    simpa only [Set.range_subset_iff, V, Set.mem_preimage, Set.mem_Ioi] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Icc (0 : ℝ) T) hV).measurableSet
  exact (ae_map_iff physicalPath_continuous.measurable.aemeasurable hS).2
    (ae_of_all _ (fun u t => physicalPath_factor_positive u t))

end
end LSV.Heston

open MeasureTheory Set Filter
open scoped ENNReal
namespace LSV.Heston

noncomputable section

/-- The conditional quotient formed in log coordinates is the conditional
expectation of the positive factor on any realization of the same law. -/
theorem conditional_exp_of_realized_log_density
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ × ℝ) (hZ : Measurable Z) (p : ℝ × ℝ → ℝ)
    (hpm : Measurable p) (h0 : 0 ≤ p) (hp : Integrable p (volume : Measure (ℝ × ℝ)))
    (hV : Integrable (fun z => Real.exp z.2 * p z) (volume : Measure (ℝ × ℝ)))
    (hLaw : μ.map Z = (volume : Measure (ℝ × ℝ)).withDensity (fun z => ENNReal.ofReal (p z))) :
    let M := Calibration.completedConditionalMoment (ν := (volume : Measure ℝ)) p
      (fun z => Real.exp z.2)
    Integrable (fun ω => Real.exp (Z ω).2) μ ∧ Integrable (fun ω => M (Z ω).1) μ ∧
    (fun ω => M (Z ω).1) =ᵐ[μ]
      μ[fun ω => Real.exp (Z ω).2 | MeasurableSpace.comap (fun ω => (Z ω).1) inferInstance] := by
  intro M
  let V := fun z : ℝ × ℝ => Real.exp z.2
  have hVm : Measurable V := measurable_snd.exp
  have hMm : Measurable M :=
    Calibration.completedConditionalMoment_measurable p V hpm hVm
  let κ := μ.map Z
  let : IsProbabilityMeasure κ := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have hp' : Integrable p ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using hp
  have hV' : Integrable (fun z => V z * p z) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using hV
  have hκ : κ = ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
      (fun z => ENNReal.ofReal (p z)) := by simpa only [← Measure.volume_eq_prod] using hLaw
  have hi := Calibration.completedConditionalMoment_law_integrability p V hpm hVm hp' h0
    (fun z => Real.exp_pos z.2) hV'
  have he := Calibration.completedConditionalMoment_condExp p V hpm hVm hp' h0
    (fun z => Real.exp_pos z.2) hV'
  change Integrable V _ ∧ Integrable (fun z : ℝ × ℝ => M z.1) _ at hi
  change (fun z : ℝ × ℝ => M z.1) =ᵐ[_] _ at he
  rw [← hκ] at hi he
  refine ⟨(integrable_map_measure hVm.aestronglyMeasurable hZ.aemeasurable).1 hi.1,
    (integrable_map_measure (hMm.comp measurable_fst).aestronglyMeasurable hZ.aemeasurable).1 hi.2,
    conditionalExpectation_of_pair_law μ κ Z hZ rfl V M hVm hMm hi.1 hi.2 he⟩

end
end LSV.Heston

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
namespace LSV.Heston

noncomputable section

open HestonPreparation CommonDensityPathLimit

variable {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2}
  {hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))}

namespace CommonDensityPathLimit

def physicalLaw (C : CommonDensityPathLimit A P μ hpos hprice) :
    ProbabilityMeasure (Path A.T) :=
  C.pathLaw.map physicalPath

def M (C : CommonDensityPathLimit A P μ hpos hprice) : ℝ × ℝ → ℝ :=
  (regularized_coefficients A P 0).wholeSpaceConditionalMoment C.density

theorem M_measurable (C : CommonDensityPathLimit A P μ hpos hprice) : Measurable C.M := by
  let e : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  exact Calibration.completedConditionalMoment_measurable (ν := volume)
    (C.density ∘ e) (fun w : (ℝ × ℝ) × ℝ => Real.exp w.2)
    (C.measurable.comp e.measurable) measurable_snd.exp

theorem M_positive (C : CommonDensityPathLimit A P μ hpos hprice) (tx : ℝ × ℝ) :
    0 < C.M tx :=
  Calibration.completedConditionalMoment_positive _ _ tx

def physicalCoefficients (C : CommonDensityPathLimit A P μ hpos hprice) : PlanarCoefficientField :=
  physicalField (regularized_coefficients A P 0) P.kappa P.theta P.xi P.rho C.M C.M_measurable

private theorem physical_integrable_of_log_weighted
    (C : CommonDensityPathLimit A P μ hpos hprice) (f : ℝ × (ℝ × ℝ) → ℝ)
    (hm : Measurable f)
    (hi : Integrable (fun w => f (spaceTimeExp w) * C.density w)
      ((compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ)))) :
    Integrable f (HestonPreparation.occupation A.T A.T_pos.le C.physicalLaw) := by
  unfold HestonPreparation.occupation
  rw [physicalLaw, physicalPath_occupation_map A.T A.T_pos.le C.pathLaw, C.occupation]
  apply (integrable_map_measure hm.aestronglyMeasurable spaceTimeExp_measurable.aemeasurable).2
  rw [integrable_withDensity_iff C.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal (C.nonnegative _)] using hi

theorem physical_fields_pullback
    (C : CommonDensityPathLimit A P μ hpos hprice) (w : ℝ × (ℝ × ℝ))
    (ht : w.1 ∈ Icc 0 A.T) :
    let a := effectiveVariance A P C.density w
    let B := limitPhysicalFactorVariance P w
    let v := spaceTimeExp w
    let c := C.physicalCoefficients
    c.drift 0 v = -a/2 ∧ c.drift 1 v = physicalFactorDrift P w ∧
    c.covariance 0 v = a ∧ c.covariance 1 v = P.rho * Real.sqrt a * Real.sqrt B ∧
    c.covariance 2 v = B := by
  have ha : effectivePhysicalVariance (regularized_coefficients A P 0) C.M (spaceTimeExp w) =
      effectiveVariance A P C.density w :=
    physicalField_actual_variance (regularized_coefficients A P 0) C.M w.1 w.2.1
      (Real.exp w.2.2) ht (Real.exp_pos _)
  have hy : repairFactor (spaceTimeExp w).2.2 = Real.exp w.2.2 :=
    repairFactor_eq _ (Real.exp_pos _)
  intro a B v c
  let V := effectivePhysicalVariance (regularized_coefficients A P 0) C.M (spaceTimeExp w)
  let Y := repairFactor (spaceTimeExp w).2.2
  change -V/2 = -a/2 ∧ P.kappa*(P.theta-Y) = physicalFactorDrift P w ∧
    V = a ∧ P.rho*Real.sqrt V*Real.sqrt (P.xi^2*Y) = P.rho*Real.sqrt a*Real.sqrt B ∧
    P.xi^2*Y = B
  exact ⟨congrArg (fun z : ℝ => -z/2) ha,
    congrArg (fun z : ℝ => P.kappa*(P.theta-z)) hy, ha,
    congrArg₂ (fun v y : ℝ => P.rho*Real.sqrt v*Real.sqrt (P.xi^2*y)) ha hy,
    congrArg (fun y : ℝ => P.xi^2*y) hy⟩

private theorem physical_coefficient_budgets
    (C : CommonDensityPathLimit A P μ hpos hprice) (L : PhysicalFluxLimits C) :
    (∀ i, Integrable (C.physicalCoefficients.drift i) (HestonPreparation.occupation A.T A.T_pos.le C.physicalLaw)) ∧
    (∀ i, Integrable (C.physicalCoefficients.covariance i) (HestonPreparation.occupation A.T A.T_pos.le C.physicalLaw)) := by
  let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
  have htime : ∀ᵐ w ∂Ω, w.1 ∈ Icc 0 A.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  constructor
  · intro i
    apply C.physical_integrable_of_log_weighted _ (C.physicalCoefficients.drift_measurable i)
    fin_cases i
    · apply (L.price.integrable.const_mul (-1/2)).congr
      filter_upwards [htime] with w hw
      calc
        _ = (-effectiveVariance A P C.density w/2)*C.density w := by ring
        _ = _ := congrArg (fun z : ℝ => z*C.density w) (C.physical_fields_pullback w hw).1.symm
    · exact L.factor_drift.integrable.congr (htime.mono (fun w hw =>
        congrArg (fun z : ℝ => z*C.density w) (C.physical_fields_pullback w hw).2.1.symm))
  · intro i
    apply C.physical_integrable_of_log_weighted _ (C.physicalCoefficients.covariance_measurable i)
    fin_cases i
    · exact L.price.integrable.congr (htime.mono (fun w hw =>
        congrArg (fun z : ℝ => z*C.density w) (C.physical_fields_pullback w hw).2.2.1.symm))
    · exact L.mixed.integrable.congr (htime.mono (fun w hw =>
        congrArg (fun z : ℝ => z*C.density w) (C.physical_fields_pullback w hw).2.2.2.1.symm))
    · exact L.factor_variance.integrable.congr (htime.mono (fun w hw =>
        congrArg (fun z : ℝ => z*C.density w) (C.physical_fields_pullback w hw).2.2.2.2.symm))

private theorem physical_factor_conditional
    (C : CommonDensityPathLimit A P μ hpos hprice) (L : PhysicalFluxLimits C) :
    let Q := (C.physicalLaw : Measure (Path A.T))
    let Z := fun (t : ℝ) (u : Path A.T) => u (scalarTimeClamp A.T A.T_pos.le t)
    ∀ᵐ t ∂compactTimeMeasure A.T,
      Integrable (fun u => (Z t u).2) Q ∧ Integrable (fun u => C.M (t,(Z t u).1)) Q ∧
      (fun u => C.M (t,(Z t u).1)) =ᵐ[Q]
        Q[fun u => (Z t u).2 | MeasurableSpace.comap (fun u => (Z t u).1) inferInstance] := by
  intro Q Z
  filter_upwards [C.density_slices, C.integrable.prod_right_ae,
    L.factor_weight.integrable.prod_right_ae] with t ht hp hV
  let f := fun u : Path A.T => ((Z t u).1,Real.log (Z t u).2)
  have hf : Measurable f := (ContinuousMap.measurable_eval _).fst.prodMk
    ((ContinuousMap.measurable_eval _).snd.log)
  have hmap : Q.map f = (volume : Measure (ℝ × ℝ)).withDensity
      (fun z => ENNReal.ofReal (C.density (t,z))) := by
    change ((C.pathLaw : Measure (Path A.T)).map physicalPath).map f = _
    rw [Measure.map_map hf physicalPath_continuous.measurable]
    have he : f ∘ physicalPath = Z t := by
      funext u
      simp [f,Z,physicalPath_apply,Real.log_exp]
    rw [he]
    exact ht
  have hhh := conditional_exp_of_realized_log_density Q f hf (fun z => C.density (t,z))
    (C.measurable.comp (measurable_const.prodMk measurable_id)) (fun z => C.nonnegative (t,z)) hp hV hmap
  dsimp only at hhh
  have he : (fun u => Real.exp (f u).2) =ᵐ[Q] (fun u => (Z t u).2) :=
    (physicalPath_map_positive A.T C.pathLaw).mono (fun u hu => Real.exp_log (hu _))
  exact ⟨hhh.1.congr he, hhh.2.1, hhh.2.2.trans (condExp_congr_ae he)⟩

end CommonDensityPathLimit

theorem completed_physical_coefficients
    (C : CommonDensityPathLimit A P μ hpos hprice) (L : PhysicalFluxLimits C) :
    Measurable C.M ∧ (∀ tx, 0 < C.M tx) ∧
    (∀ i, Integrable (C.physicalCoefficients.drift i) (HestonPreparation.occupation A.T A.T_pos.le C.physicalLaw)) ∧
    (∀ i, Integrable (C.physicalCoefficients.covariance i) (HestonPreparation.occupation A.T A.T_pos.le C.physicalLaw)) ∧
    (let Q := (C.physicalLaw : Measure (Path A.T))
     let Z := fun (t : ℝ) (u : Path A.T) => u (scalarTimeClamp A.T A.T_pos.le t)
     ∀ᵐ t ∂compactTimeMeasure A.T,
       Integrable (fun u => (Z t u).2) Q ∧ Integrable (fun u => C.M (t,(Z t u).1)) Q ∧
       (fun u => C.M (t,(Z t u).1)) =ᵐ[Q]
         Q[fun u => (Z t u).2 | MeasurableSpace.comap (fun u => (Z t u).1) inferInstance]) := by
  obtain ⟨hD,hK⟩ := C.physical_coefficient_budgets L
  exact ⟨C.M_measurable,C.M_positive,hD,hK,C.physical_factor_conditional L⟩

end
end LSV.Heston

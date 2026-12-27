/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMeanEnergyProjection
import Foundations.MeasureTheory.ProductL2Mean
import Foundations.Analysis.GalerkinStrongConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The kernel of the graph projection is the physical zero gamma marginal. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace DufetelleMath.MathematicalFinance

private theorem cirPriceMeasure_locallyFinite (j : ℝ) :
    IsLocallyFiniteMeasure (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)

private theorem cirFactorMeasure_locallyFinite {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (heavy : Bool) :
    IsLocallyFiniteMeasure ((gammaMeasure ν rate).withDensity
      (fun y => ENNReal.ofReal (if heavy then 1+y else 1))) := by
  let : IsProbabilityMeasure (gammaMeasure ν rate) := isProbabilityMeasure_gammaMeasure hν hr
  exact IsLocallyFiniteMeasure.withDensity_ofReal (by cases heavy <;> simp <;> fun_prop)

/-- The physical gamma marginal as a bounded map from the spatial energy graph
into the weighted square-integrable price space. At both levels it averages
with the original gamma law. -/
noncomputable def cirClosedEnergyMarginal {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let : IsLocallyFiniteMeasure w := cirPriceMeasure_locallyFinite j
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hμ : w.prod γ ≤ (1 : ℝ≥0∞) • cirEnergyMeasure ν rate j heavy := by
    simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  exact (DufetelleMath.MeasureTheory.productL2Mean w γ).comp
    ((Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ).comp
      (cirClosedEnergyGraph_component ν rate _ 0))

/-- For an arbitrary state in the closed graph, the marginal map agrees almost
everywhere with the integral in the factor coordinate. -/
theorem cirClosedEnergyMarginal_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    cirClosedEnergyMarginal hν hr j heavy u
      =ᵐ[volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)]
      fun x => ∫ y, cirClosedEnergyGraph_component ν rate _ 0 u (x,y) ∂gammaMeasure ν rate := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let : IsLocallyFiniteMeasure w := cirPriceMeasure_locallyFinite j
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hμ : w.prod γ ≤ (1 : ℝ≥0∞) • cirEnergyMeasure ν rate j heavy := by
    simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  let state := cirClosedEnergyGraph_component ν rate _ 0 u
  let f := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top hμ state
  refine (DufetelleMath.MeasureTheory.productL2Mean_ae w γ f).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ state)] with x hx
  exact integral_congr_ae hx

private theorem cirClosedEnergyMarginal_on_test {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirInteriorTests) :
    cirClosedEnergyMarginal hν hr j heavy (cirInteriorTestOnGraph ν rate _ u)
      =ᵐ[volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)]
      fun x => ∫ y, u.val (x,y) ∂gammaMeasure ν rate := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let : IsLocallyFiniteMeasure w := cirPriceMeasure_locallyFinite j
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have h := (Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j heavy)).ae_eq
    (cirClosedEnergyGraph_component_on_test ν rate (cirEnergyMeasure ν rate j heavy) 0 u)
  refine (cirClosedEnergyMarginal_ae hν hr j heavy (cirInteriorTestOnGraph ν rate _ u)).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  apply integral_congr_ae
  exact hx

/-- A compact section of mean one induces the closed zero-marginal subspace.
For both weights, its kernel is exactly the kernel of the physical gamma mean. -/
theorem cirClosedMeanProjection_eq_zero_iff_marginal_eq_zero {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηC : HasCompactSupport η) (hηSupp : tsupport η ⊆ Ioi 0)
    (hηMass : (∫ y, η y ∂gammaMeasure ν rate) = 1)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    cirClosedMeanProjection hν hr j heavy η hη hηC hηSupp u = 0 ↔
      cirClosedEnergyMarginal hν hr j heavy u = 0 := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let τ := γ.withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
  let μ := cirEnergyMeasure ν rate j heavy
  let : IsLocallyFiniteMeasure w := cirPriceMeasure_locallyFinite j
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  let : IsLocallyFiniteMeasure τ := cirFactorMeasure_locallyFinite (by linarith : 0 < ν) hr heavy
  have hηLp : MemLp η 2 τ := hη.continuous.memLp_of_hasCompactSupport hηC
  let P := cirClosedMeanProjection hν hr j heavy η hη hηC hηSupp
  let M := cirClosedEnergyMarginal hν hr j heavy
  let S := cirClosedEnergyGraph_component ν rate μ 0
  let T : Lp ℝ 2 w →L[ℝ] Lp ℝ 2 μ :=
    DufetelleMath.MeasureTheory.productL2TensorRight w hηLp
  let jet := cirInteriorTestOnGraph ν rate μ
  let p := cirInteriorMeanProjection ν rate (by linarith) hr η hη hηC hηSupp
  have hDense := denseRange_cirInteriorTestOnGraph ν rate μ
  have hP (v : cirInteriorTests) : P (jet v) = jet (p v) :=
    cirClosedMeanProjection_on_test hν hr j heavy η hη hηC hηSupp v
  have hTensor (v : cirInteriorTests) (z : ℝ × ℝ) :
      (p v).val z = (∫ y, v.val (z.1,y) ∂γ)*η z.2 := rfl
  have hMP : M (P u) = M u := by
    refine hDense.induction_on u (isClosed_eq (M.continuous.comp P.continuous) M.continuous) ?_
    intro v
    change M (P (jet v)) = M (jet v)
    rw [hP]
    apply Lp.ext
    filter_upwards [cirClosedEnergyMarginal_on_test hν hr j heavy (p v),
      cirClosedEnergyMarginal_on_test hν hr j heavy v] with x hx hx'
    change M (jet (p v)) x = _ at hx
    change M (jet v) x = _ at hx'
    rw [hx, hx']
    simp [hTensor, integral_const_mul, hηMass, γ]
  have hSP : S (P u) = T (M u) := by
    refine hDense.induction_on u
      (isClosed_eq (S.continuous.comp P.continuous) (T.continuous.comp M.continuous)) ?_
    intro v
    change S (P (jet v)) = T (M (jet v))
    rw [hP]
    apply Lp.ext
    have hM := Measure.quasiMeasurePreserving_fst (μ := w) (ν := τ) |>.ae
      (cirClosedEnergyMarginal_on_test hν hr j heavy v)
    filter_upwards [cirClosedEnergyGraph_component_on_test ν rate μ 0 (p v),
      DufetelleMath.MeasureTheory.productL2TensorRight_ae w hηLp (M (jet v)), hM]
      with z hz ht hm
    change S (jet (p v)) z = (p v).val z at hz
    change T (M (jet v)) z = M (jet v) z.1 * η z.2 at ht
    change M (jet v) z.1 = (∫ y, v.val (z.1,y) ∂γ) at hm
    rw [hz, ht, hm, hTensor]
  change P u = 0 ↔ M u = 0
  constructor
  · intro h
    simpa [h] using hMP.symm
  · intro h
    apply cirClosedEnergyGraph_state_injective hν hr j heavy
    simpa [h, S] using hSP

/-- At either weight, finite spans of compact interior jets centered under
the original gamma law exhaust the closed zero-marginal energy subspace. -/
theorem exists_cirCenteredEnergyGraph_galerkin_spans {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    let μ := cirEnergyMeasure ν rate j heavy
    let jet := cirInteriorTestOnGraph ν rate μ
    let M := cirClosedEnergyMarginal hν hr j heavy
    ∃ u : ℕ → cirInteriorTests, (∀ n, M (jet (u n)) = 0) ∧
      let V (n : ℕ) := Submodule.span ℝ ((fun i : Fin n => jet (u i)) '' univ)
      Monotone V ∧ (∀ n, FiniteDimensional ℝ (V n)) ∧ (∀ n, V n ≤ M.ker) ∧
        closure (⋃ n, (V n : Set (cirClosedEnergyGraph ν rate μ))) = (M.ker : Set _) := by
  intro μ jet M
  obtain ⟨η, hη, hηC, hηSupp, -, -, hηMass⟩ := exists_cirCompactMeanLift (by linarith : 0 < ν) hr
  let P := cirClosedMeanProjection hν hr j heavy η hη hηC hηSupp
  let R := P.toLinearMap.range
  let m := P.codRestrict R (LinearMap.mem_range_self P.toLinearMap)
  let lift := R.subtypeL
  have hId (u : R) : m (lift u) = u := by
    obtain ⟨v, hv⟩ := u.property
    apply Subtype.ext
    change P u.val = u.val
    rw [← hv]
    exact cirClosedMeanProjection_idempotent hν hr j heavy η hη hηC hηSupp hηMass v
  have hKer : m.ker = M.ker := by
    ext v
    change m v = 0 ↔ M v = 0
    have he : m v = 0 ↔ P v = 0 := Subtype.ext_iff
    exact he.trans (cirClosedMeanProjection_eq_zero_iff_marginal_eq_zero
      hν hr j heavy η hη hηC hηSupp hηMass v)
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μ) := inferInstance
  let : TopologicalSpace.SeparableSpace (cirClosedEnergyGraph ν rate μ) := inferInstance
  obtain ⟨e, he, hSpans⟩ := DufetelleMath.Analysis.exists_centered_galerkin_test_spans
    (E := ↥(cirClosedEnergyGraph ν rate μ)) (F := ↥R)
    m lift (show Function.RightInverse lift m from hId)
    (denseRange_cirInteriorTestOnGraph ν rate μ)
  choose v hv using he
  let p := cirInteriorMeanProjection ν rate (by linarith) hr η hη hηC hηSupp
  let u (n : ℕ) := v n - p (v n)
  have hCentered (n : ℕ) : e n - lift (m (e n)) = jet (u n) := by
    have hvn : jet (v n) = e n := hv n
    rw [← hvn]
    change jet (v n) - P (jet (v n)) = _
    rw [cirClosedMeanProjection_on_test hν hr j heavy η hη hηC hηSupp, show u n = v n - p (v n) from rfl,
      map_sub]
  let V (n : ℕ) := Submodule.span ℝ ((fun i : Fin n => jet (u i)) '' univ)
  have hV : (fun n : ℕ => Submodule.span ℝ ((fun i : Fin n => e i - lift (m (e i))) '' univ)) = V :=
    funext fun n => by simp only [V, hCentered]
  have hSpansV : Monotone V ∧ (∀ n, FiniteDimensional ℝ (V n)) ∧
      (∀ n, V n ≤ m.ker) ∧ closure (⋃ n, (V n : Set ↥(cirClosedEnergyGraph ν rate μ))) = (m.ker : Set ↥(cirClosedEnergyGraph ν rate μ)) :=
    Eq.mp (congrArg (fun W : ℕ → Submodule ℝ ↥(cirClosedEnergyGraph ν rate μ) =>
      Monotone W ∧ (∀ n, FiniteDimensional ℝ (W n)) ∧
        (∀ n, W n ≤ m.ker) ∧ closure (⋃ n, (W n : Set ↥(cirClosedEnergyGraph ν rate μ))) = (m.ker : Set ↥(cirClosedEnergyGraph ν rate μ))) hV) hSpans
  rw [hKer] at hSpansV
  refine ⟨u, fun n => ?_, hSpansV⟩
  change jet (u n) ∈ M.ker
  have hi : jet (u n) ∈ (fun i : Fin (n+1) => jet (u i)) '' univ :=
    ⟨⟨n, Nat.lt_succ_self n⟩, mem_univ _, rfl⟩
  exact hSpansV.2.2.1 (n+1) (Submodule.subset_span hi)

end DufetelleMath.MathematicalFinance

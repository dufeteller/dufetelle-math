/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PlanarNaturalPathFiltration
import Mathlib.Probability.Martingale.Basic

/-! A martingale criterion from events at finitely many planar observation times. -/

open MeasureTheory ProbabilityTheory Set Filter

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem setIntegral_eq_of_finite_history {ι Ω E : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E] (R : Measure Ω)
    (X : ι → Ω → E) (S : Set ι) {m : MeasurableSpace Ω}
    (hle : m ≤ mΩ)
    (he : m = ⨆ i ∈ S, MeasurableSpace.comap (X i) inferInstance)
    {f g : Ω → ℝ} (hf : Integrable f R) (hg : Integrable g R)
    (h : ∀ B : ι → Set E, (∀ i, MeasurableSet (B i)) →
      ∀ I : Finset ι, (∀ i ∈ I, i ∈ S) →
      (∫ w in {w | ∀ i ∈ I, X i w ∈ B i}, f w ∂R) =
        ∫ w in {w | ∀ i ∈ I, X i w ∈ B i}, g w ∂R)
    (A : Set Ω) (hA : MeasurableSet[m] A) :
    (∫ w in A, f w ∂R) = ∫ w in A, g w ∂R := by
  let J (i : ι) := MeasurableSpace.comap (X i) inferInstance
  let C (i : ι) := {a : Set Ω | MeasurableSet[J i] a}
  have hgen : m = MeasurableSpace.generateFrom (piiUnionInter C S) :=
    he.trans (generateFrom_piiUnionInter_measurableSet J S).symm
  have hpi : IsPiSystem (piiUnionInter C S) :=
    isPiSystem_piiUnionInter C (fun i => (J i).isPiSystem_measurableSet) S
  induction A, hA using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp only [Measure.restrict_empty, integral_zero_measure]
  | basic A hA =>
    obtain ⟨I, hI, U, hU, rfl⟩ := hA
    have hu (i : ι) : ∃ D : Set E, MeasurableSet D ∧ (i ∈ I → X i ⁻¹' D = U i) := by
      by_cases hi : i ∈ I
      · obtain ⟨D, hD, e⟩ := hU i hi
        exact ⟨D, hD, fun _ => e⟩
      exact ⟨univ, MeasurableSet.univ, fun h' => (hi h').elim⟩
    choose B hB hb using hu
    have eq : (⋂ i ∈ I, U i) = {w | ∀ i ∈ I, X i w ∈ B i} := by
      ext w
      simp only [mem_iInter, mem_ofPred_eq]
      exact forall_congr' fun i => forall_congr' fun hi => by rw [← hb i hi]; rfl
    rw [eq]
    exact h B hB I fun _ hi => hI hi
  | compl A hA ih =>
    have hu : (∫ w, f w ∂R) = ∫ w, g w ∂R := by
      simpa using h (fun _ => univ) (fun _ => MeasurableSet.univ) ∅ (by simp)
    rw [setIntegral_compl (hle _ hA) hf, setIntegral_compl (hle _ hA) hg, hu, ih]
  | iUnion U hd hm ih =>
    rw [integral_iUnion (fun i => hle _ (hm i)) hd hf.integrableOn,
      integral_iUnion (fun i => hle _ (hm i)) hd hg.integrableOn]
    exact tsum_congr ih

variable {T : ℝ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State

/-- For an integrable Borel process depending only on the past, it suffices to
test the martingale identity on events involving finitely many past coordinates. -/
theorem planarMartingale_of_finite_history (R : Measure Traj) [IsProbabilityMeasure R]
    (M : Θ → Traj → ℝ) (hm : ∀ t, Measurable (M t))
    (hpast : ∀ t : Θ, LSV.PlanarPathPast t (M t))
    (hi : ∀ t, Integrable (M t) R)
    (h : ∀ B : Θ → Set State, (∀ i, MeasurableSet (B i)) →
      ∀ (I : Finset Θ) (s t : Θ), (∀ i ∈ I, i ≤ s) → s ≤ t →
        (∫ w in {w : Traj | ∀ i ∈ I, w i ∈ B i}, M t w ∂R) =
          ∫ w in {w : Traj | ∀ i ∈ I, w i ∈ B i}, M s w ∂R) :
    Martingale M (LSV.planarNaturalPathFiltration T) R := by
  have had : StronglyAdapted (LSV.planarNaturalPathFiltration T) M :=
    fun t => LSV.planarPathPast_stronglyMeasurable_of_measurable t (M t) (hm t) (hpast t)
  refine ⟨had, ?_⟩
  intro s t hst
  have hle := (LSV.planarNaturalPathFiltration T).le s
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hle (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (had s).aestronglyMeasurable
  intro A hA _
  exact (setIntegral_eq_of_finite_history R (fun i : Θ => fun w : Traj => w i)
    (Iic s) hle rfl (hi t) (hi s)
    (fun B hB I hI => h B hB I s t hI hst) A hA).symm

end DufetelleMath.MathematicalFinance

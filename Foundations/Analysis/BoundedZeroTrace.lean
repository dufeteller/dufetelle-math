/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeEnergyOperator
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Boundedness of a continuous zero-trace representative of a Bochner field. -/

open MeasureTheory Set

namespace DufetelleMath.Analysis

noncomputable section

private abbrev Time (T : ℝ) := ↥(Icc 0 T)
private abbrev timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private def traceToLp {T : ℝ} (hT : 0 ≤ T) : C(Time T, V) →L[ℝ] Lp V 2 (timeMeasure T) :=
  (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ).comp
    ((BoundedContinuousFunction.compContinuousCLM V ℝ (clampTimeInterval hT)).comp
      (ContinuousMap.linearIsometryBoundedOfCompact (Time T) V ℝ).toContinuousLinearEquiv.toContinuousLinearMap)

omit [CompleteSpace V] in
private theorem traceToLp_ae {T : ℝ} (hT : 0 ≤ T) (f : C(Time T, V)) :
    traceToLp hT f =ᵐ[timeMeasure T] fun t => f (clampTimeInterval hT t) :=
  BoundedContinuousFunction.coeFn_toLp 2 (timeMeasure T) ℝ _

omit [CompleteSpace V] in
private theorem eq_of_traceToLp_eq_of_zero {T : ℝ} (hT : 0 ≤ T)
    (f g : C(Time T, V)) (hz : f ⟨0,left_mem_Icc.mpr hT⟩ = g ⟨0,left_mem_Icc.mpr hT⟩)
    (he : traceToLp hT f = traceToLp hT g) : f = g := by
  apply ContinuousMap.ext
  intro t
  rcases hT.eq_or_lt with rfl | hp
  · have h : t = (⟨0,left_mem_Icc.mpr hT⟩ : Time 0) := Subtype.ext (le_antisymm t.prop.2 t.prop.1)
    exact h ▸ hz
  · let U (t : ℝ) := f (clampTimeInterval hT t)
    let W (t : ℝ) := g (clampTimeInterval hT t)
    have cU : Continuous U := f.continuous.comp (clampTimeInterval hT).continuous
    have cW : Continuous W := g.continuous.comp (clampTimeInterval hT).continuous
    have h : U =ᵐ[timeMeasure T] W := (traceToLp_ae hT f).symm.trans (he ▸ traceToLp_ae hT g)
    have ho : U =ᵐ[volume.restrict (Ioo 0 T)] W := by
      rwa [restrict_Ioo_eq_restrict_Ioc]
    have eq := Measure.eqOn_Ioo_of_ae_eq volume ho cU.continuousOn cW.continuousOn
    have cl := eq.of_subset_closure cU.continuousOn cW.continuousOn Ioo_subset_Icc_self
      (by rw [closure_Ioo hp.ne])
    have e : U t.val = W t.val := cl t.prop
    simpa only [U, W, clampTimeInterval_apply_of_mem hT t.prop, Subtype.coe_eta] using e

omit [CompleteSpace V] in
/-- A continuous time representative is determined by its Bochner values and initial trace. -/
theorem eq_of_ae_eq_clamped_of_eq_initial {T : ℝ} (hT : 0 ≤ T) (f g : C(Time T, V))
    (hz : f ⟨0,left_mem_Icc.mpr hT⟩ = g ⟨0,left_mem_Icc.mpr hT⟩)
    (h : (fun t => f (clampTimeInterval hT t)) =ᵐ[timeMeasure T]
      fun t => g (clampTimeInterval hT t)) : f = g :=
  eq_of_traceToLp_eq_of_zero hT f g hz
    (Lp.ext ((traceToLp_ae hT f).trans (h.trans (traceToLp_ae hT g).symm)))

/-- If every image under a Bochner map has a continuous zero-trace
representative, taking that representative is bounded and linear. -/
theorem exists_bounded_zeroTrace_of_continuous_representatives {T : ℝ} (hT : 0 ≤ T)
    (R : E →L[ℝ] Lp V 2 (timeMeasure T))
    (htrace : ∀ u, ∃ f : C(Time T, V), f ⟨0,left_mem_Icc.mpr hT⟩ = 0 ∧
      (fun t => f (clampTimeInterval hT t)) =ᵐ[timeMeasure T] R u) :
    ∃ B : E →L[ℝ] C(Time T, V), ∀ u,
      B u ⟨0,left_mem_Icc.mpr hT⟩ = 0 ∧ (fun t => B u (clampTimeInterval hT t)) =ᵐ[timeMeasure T] R u := by
  let t₀ : Time T := ⟨0,left_mem_Icc.mpr hT⟩
  let Z := (ContinuousMap.evalCLM ℝ t₀ : C(Time T, V) →L[ℝ] V).ker
  let q := (traceToLp (V := V) hT).comp Z.subtypeL
  let fst := ContinuousLinearMap.fst ℝ E Z
  let snd := ContinuousLinearMap.snd ℝ E Z
  let G := (q.comp snd - R.comp fst).ker
  let _ : CompleteSpace Z := (ContinuousMap.evalCLM ℝ t₀ : C(Time T, V) →L[ℝ] V).isClosed_ker.completeSpace_coe
  let _ : CompleteSpace G := (q.comp snd - R.comp fst).isClosed_ker.completeSpace_coe
  let proj : G →L[ℝ] E := fst.comp G.subtypeL
  have eq (u : G) : traceToLp hT u.val.2.val = R u.val.1 :=
    sub_eq_zero.mp u.prop
  have zero (u : G) : u.val.2.val t₀ = 0 := u.val.2.prop
  have hb : Function.Bijective proj := by
    constructor
    · intro u v huv
      have e : u.val.1 = v.val.1 := huv
      apply Subtype.ext
      apply Prod.ext e
      apply Subtype.ext
      apply eq_of_traceToLp_eq_of_zero hT _ _ ((zero u).trans (zero v).symm)
      rw [eq, eq, e]
    · intro u
      obtain ⟨f,hf,ef⟩ := htrace u
      let f₀ : Z := ⟨f,hf⟩
      have e : traceToLp hT f = R u := Lp.ext ((traceToLp_ae hT f).trans ef)
      have hp : (u,f₀) ∈ G := sub_eq_zero.mpr e
      exact ⟨⟨(u,f₀),hp⟩, rfl⟩
  obtain ⟨e, he⟩ := @isInvertible_of_bijective G E
    (inferInstanceAs (NormedAddCommGroup G)) (inferInstanceAs (NormedSpace ℝ G))
    inferInstance inferInstance (inferInstanceAs (CompleteSpace G)) inferInstance proj hb
  let B := (Z.subtypeL.comp <| snd.comp G.subtypeL).comp e.symm.toContinuousLinearMap
  refine ⟨B,fun u => ⟨zero (e.symm u), ?_⟩⟩
  have hp : (e.symm u).val.1 = u :=
    (DFunLike.congr_fun he.symm (e.symm u)).trans (e.apply_symm_apply u)
  have hBu : traceToLp hT (B u) = R u := (eq (e.symm u)).trans (congrArg (fun z : E => R z) hp)
  exact (traceToLp_ae hT (B u)).symm.trans (hBu ▸ Filter.EventuallyEq.rfl)

end
end DufetelleMath.Analysis

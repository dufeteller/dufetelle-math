/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicSobolevFourierTests
import Foundations.Analysis.ForcedFourierSource
import Foundations.Analysis.BoundedZeroTrace
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The continuous intermediate Sobolev trace of the periodic parabolic graph. -/

open MeasureTheory Set intervalIntegral LSV LSV.CommonMarginal
open scoped InnerProductSpace ENNReal NNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

private abbrev timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

private def traceIndex {r : ℕ} (a b : ℕ) (h : a + b ≤ r) : PeriodicDerivativeIndex r :=
  ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), h⟩

private abbrev weight {Lx Ly : ℝ} {r : ℕ} (α : PeriodicDerivativeIndex r) (i : Fin 2 → ℤ) :=
  rectangleDerivativeMultiplier Lx (i 0) ^ α.val.1.val *
    rectangleDerivativeMultiplier Ly (i 1) ^ α.val.2.val

private theorem trace_coordinate_primitive {Lx Ly T : ℝ} (s : ℕ)
    (g : periodicHigherEnergyGraph Lx Ly T s) (β : PeriodicDerivativeIndex s) :
    ∀ᵐ t ∂timeMeasure T, (g.val.1 t).val (traceIndex β.val.1.val β.val.2.val (by have := β.prop; omega)) =
      ∫ q in 0..t, (g.val.2 q).val β ∂timeMeasure T := by
  let E := PeriodicRectangleL2 Lx Ly
  let Z := periodicSobolevHn Lx Ly s
  let _ : CompleteSpace Z := completeSpace_periodicSobolevHn Lx Ly s
  let P : Z →L[ℝ] E := (ContinuousLinearMap.proj β).comp Z.subtypeL
  have h := (Analysis.mem_zeroTraceTimeGraph
    (periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)) 0 g.val.1 g.val.2).mp g.prop
  have hw : Integrable (fun q => g.val.2 q) (timeMeasure T) := (Lp.memLp g.val.2).integrable (by norm_num)
  filter_upwards [h] with t ht
  exact (congrArg P ht).trans (P.intervalIntegral_comp_comm hw.intervalIntegrable).symm

private theorem integral_timeMeasure_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T t : ℝ} (ht : t ∈ Icc 0 T) (f : ℝ → H) :
    (∫ q in 0..t, f q ∂timeMeasure T) = ∫ q in 0..t, f q := by
  rw [integral_of_le ht.1, integral_of_le ht.1,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right ht.2)]

private theorem exists_trace_coordinate_of_step {Lx Ly T : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T)
    (s : ℕ) (g : periodicHigherEnergyGraph Lx Ly T s)
    (α γ : PeriodicDerivativeIndex (s + 2)) (β : PeriodicDerivativeIndex s) (m : (Fin 2 → ℤ) → ℂ)
    (hα : ∀ i, weight (Lx := Lx) (Ly := Ly) α i = m i * weight
      (Lx := Lx) (Ly := Ly) (traceIndex β.val.1.val β.val.2.val (r := s + 2) (by have := β.prop; omega)) i)
    (hγ : ∀ i, weight (Lx := Lx) (Ly := Ly) γ i = m i * weight (Lx := Lx) (Ly := Ly) α i) :
    ∃ U : ℝ → PeriodicRectangleL2 Lx Ly, ContinuousOn U (Icc 0 T) ∧ U 0 = 0 ∧
      U =ᵐ[timeMeasure T] fun t => (g.val.1 t).val α := by
  let ν := (cellMeasure Lx).prod (cellMeasure Ly)
  let C := Complex.ofRealCLM.compLpL 2 ν
  let R := Complex.reCLM.compLpL 2 ν
  let b := rectangleFourierBasis hx hy
  let W := periodicSobolevHn Lx Ly (s + 2)
  let Z := periodicSobolevHn Lx Ly s
  let M i := ((innerSL ℂ (b i)).restrictScalars ℝ).comp C
  let v t := C ((g.val.1 t).val γ)
  let w t := C ((g.val.2 t).val β)
  let f i t := m i * ⟪b i, w t⟫_ℂ
  have hv : MemLp v 2 (timeMeasure T) :=
    (C.comp ((ContinuousLinearMap.proj γ).comp W.subtypeL)).comp_memLp' (Lp.memLp g.val.1)
  have hw : MemLp w 2 (timeMeasure T) :=
    (C.comp ((ContinuousLinearMap.proj β).comp Z.subtypeL)).comp_memLp' (Lp.memLp g.val.2)
  have hf i : IntervalIntegrable (f i) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    exact (((innerSL ℂ (b i)).comp_memLp' hw).const_mul (m i)).integrable (by norm_num)
  have mul_coordinates (i : Fin 2 → ℤ) (u : W) {δ ε : PeriodicDerivativeIndex (s + 2)}
      (h : weight (Lx := Lx) (Ly := Ly) δ i = m i * weight (Lx := Lx) (Ly := Ly) ε i) :
      M i (u.val δ) = m i * M i (u.val ε) := by
    have hδ := periodicSobolevHn_fourier_tests hx hy (s + 2) u δ i
    have hε := periodicSobolevHn_fourier_tests hx hy (s + 2) u ε i
    dsimp only at hδ hε
    change ⟪b i, C (u.val δ)⟫_ℂ = m i * ⟪b i, C (u.val ε)⟫_ℂ
    rw [hδ, hε]
    simp only [weight, ← mul_assoc] at h ⊢
    rw [h]
  have ep (i : Fin 2 → ℤ) : ∀ᵐ t ∂timeMeasure T, (∫ q in 0..t, f i q) = M i ((g.val.1 t).val α) := by
    filter_upwards [trace_coordinate_primitive s g β, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht htI
    let L : Z →L[ℝ] ℂ := (M i).comp ((ContinuousLinearMap.proj β).comp Z.subtypeL)
    have iw : Integrable (fun q => g.val.2 q) (timeMeasure T) := (Lp.memLp g.val.2).integrable (by norm_num)
    change (∫ q in 0..t, m i * L (g.val.2 q)) = _
    rw [← integral_timeMeasure_eq (Ioc_subset_Icc_self htI), intervalIntegral.integral_const_mul]
    have comm := (M i).intervalIntegral_comp_comm (a := 0) (b := t)
      (((ContinuousLinearMap.proj β).comp Z.subtypeL).integrable_comp iw).intervalIntegrable
    change (∫ q in 0..t, L (g.val.2 q) ∂timeMeasure T) =
      M i (∫ q in 0..t, (g.val.2 q).val β ∂timeMeasure T) at comm
    rw [comm, ← ht]
    exact (mul_coordinates i (g.val.1 t) (hα i)).symm
  have budget (i : Fin 2 → ℤ) : ∀ᵐ t ∂timeMeasure T,
      ‖∫ q in 0..t, f i q‖ * ‖f i t‖ ≤ ‖⟪b i, v t⟫_ℂ‖ * ‖⟪b i, w t⟫_ℂ‖ := by
    filter_upwards [ep i] with t ht
    have hγt : ⟪b i, v t⟫_ℂ = m i * M i ((g.val.1 t).val α) := mul_coordinates i (g.val.1 t) (hγ i)
    simp only [ht, hγt, f, norm_mul]
    apply le_of_eq
    ac_rfl
  obtain ⟨V, cV, Vzero, eV⟩ := Analysis.exists_continuous_modal_primitive b hT f v w hv hw hf budget
  refine ⟨fun t => R (V t), R.continuous.comp_continuousOn cV, ?_, ?_⟩
  · change R (V 0) = 0
    rw [Vzero, map_zero]
  · have hall := ae_all_iff.mpr ep
    filter_upwards [hall, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht htI
    have e : V t = C ((g.val.1 t).val α) := by
      apply b.repr.injective
      apply lp.ext
      funext i
      rw [b.repr_apply_apply, b.repr_apply_apply, eV t (Ioc_subset_Icc_self htI) i]
      exact ht i
    rw [e]
    let u := (g.val.1 t).val α
    change (R (C u) : Lp ℝ 2 ν) = u
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL u, Complex.reCLM.coeFn_compLpL (C u)] with x hC hR
    rw [hR, hC]
    rfl

private theorem exists_trace_coordinate {Lx Ly T : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T)
    (s : ℕ) (g : periodicHigherEnergyGraph Lx Ly T s) (a b : ℕ) (hab : a + b ≤ s + 1) :
    ∃ U : ℝ → PeriodicRectangleL2 Lx Ly, ContinuousOn U (Icc 0 T) ∧ U 0 = 0 ∧
      U =ᵐ[timeMeasure T] fun t => (g.val.1 t).val (traceIndex a b (by omega)) := by
  by_cases hlo : a + b ≤ s
  · let β := traceIndex a b hlo
    let U (t : ℝ) := ∫ q in 0..t, (g.val.2 q).val β ∂timeMeasure T
    let Z := periodicSobolevHn Lx Ly s
    have iw : Integrable (fun q => (g.val.2 q).val β) (timeMeasure T) :=
      ((ContinuousLinearMap.proj β).comp Z.subtypeL).integrable_comp ((Lp.memLp g.val.2).integrable (by norm_num))
    exact ⟨U, (iw.continuous_primitive 0).continuousOn, intervalIntegral.integral_same,
      (trace_coordinate_primitive s g β).mono (fun _ ht => ht.symm)⟩
  · cases a with
    | zero =>
      cases b with
      | zero => exact (hlo (by omega)).elim
      | succ b =>
        let β := traceIndex 0 b (r := s) (by omega)
        let γ := traceIndex 0 (b + 2) (r := s + 2) (by omega)
        exact exists_trace_coordinate_of_step hx hy hT s g (traceIndex 0 (b + 1) (by omega)) γ β
          (fun i => rectangleDerivativeMultiplier Ly (i 1))
          (fun i => by simp only [β, weight, traceIndex, pow_zero, one_mul, pow_succ]; ac_rfl)
          (fun i => by simp only [γ, weight, traceIndex, pow_zero, one_mul, pow_succ, mul_assoc]; ac_rfl)
    | succ a =>
      let β := traceIndex a b (r := s) (by omega)
      let γ := traceIndex (a + 2) b (r := s + 2) (by omega)
      exact exists_trace_coordinate_of_step hx hy hT s g (traceIndex (a + 1) b (by omega)) γ β
        (fun i => rectangleDerivativeMultiplier Lx (i 0))
        (fun i => by simp only [β, weight, traceIndex, pow_succ, mul_assoc]; ac_rfl)
        (fun i => by simp only [γ, weight, traceIndex, pow_succ, mul_assoc]; ac_rfl)

/-- The order-`s` parabolic graph has a continuous, zero-initial-trace
representative in the intermediate space `H^(s+1)`. It represents the
restriction of the value field on the actual Bochner time interval. -/
theorem exists_periodicHigherEnergyGraph_continuous_trace {Lx Ly T : ℝ}
    (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T) (s : ℕ)
    (g : periodicHigherEnergyGraph Lx Ly T s) :
    ∃ U : ℝ → periodicSobolevHn Lx Ly (s + 1), ContinuousOn U (Icc 0 T) ∧ U 0 = 0 ∧
      U =ᵐ[timeMeasure T] fun t => periodicSobolevHnRestrict Lx Ly (Nat.le_succ (s + 1)) (g.val.1 t) := by
  classical
  let E := PeriodicRectangleL2 Lx Ly
  let J := PeriodicDerivativeIndex (s + 1)
  let W := periodicSobolevHn Lx Ly (s + 1)
  let P := periodicSobolevHnRestrict Lx Ly (Nat.le_succ (s + 1))
  have he (α : J) : ∃ U : ℝ → E, ContinuousOn U (Icc 0 T) ∧ U 0 = 0 ∧
      U =ᵐ[timeMeasure T] fun t => (P (g.val.1 t)).val α :=
    exists_trace_coordinate hx hy hT s g α.val.1.val α.val.2.val α.prop
  choose U cU zU eU using he
  let V (t : ℝ) (α : J) := U α t
  have cV : ContinuousOn V (Icc 0 T) := continuousOn_pi.mpr cU
  have zV : V 0 = 0 := funext zU
  have eV : V =ᵐ[timeMeasure T] fun t => (P (g.val.1 t)).val := by
    filter_upwards [ae_all_iff.mpr eU] with t ht
    exact funext ht
  have hV : MapsTo V (Icc 0 T) (W : Set (J → E)) := by
    rcases hT.eq_or_lt with rfl | hp
    · intro t ht
      rw [show t = 0 from le_antisymm ht.2 ht.1, zV]
      exact W.zero_mem
    · let F t := Metric.infDist (V t) (W : Set (J → E))
      have cF : ContinuousOn F (Icc 0 T) := (Metric.continuous_infDist_pt (s := (W : Set (J → E)))).comp_continuousOn cV
      have eF : F =ᵐ[timeMeasure T] fun _ => 0 := eV.mono fun t ht => by
        change Metric.infDist (V t) (W : Set (J → E)) = 0
        rw [ht]
        exact Metric.infDist_zero_of_mem (P (g.val.1 t)).prop
      have eFo : F =ᵐ[volume.restrict (Ioo 0 T)] fun _ => 0 := by
        rwa [restrict_Ioo_eq_restrict_Ioc]
      have eq := Measure.eqOn_Ioo_of_ae_eq volume eFo (cF.mono Ioo_subset_Icc_self) continuousOn_const
      have eq' := eq.of_subset_closure cF continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo hp.ne])
      intro t ht
      exact ((Submodule.isClosed_topologicalClosure _).mem_iff_infDist_zero ⟨0, W.zero_mem⟩).mpr (eq' ht)
  let trace (t : ℝ) : W := if ht : t ∈ Icc 0 T then ⟨V t, hV ht⟩ else 0
  have ctrace : ContinuousOn trace (Icc 0 T) := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact cV.congr (fun t ht => by
      change (trace t).val = V t
      dsimp only [trace]
      rw [dite_eq_left ht])
  refine ⟨trace, ctrace, ?_, ?_⟩
  · apply Subtype.ext
    simpa [trace, hT] using zV
  · filter_upwards [eV, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht hti
    apply Subtype.ext
    dsimp only [trace]
    rw [dite_eq_left (Ioc_subset_Icc_self hti)]
    exact ht

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 5800000 in
/-- The order-`s` parabolic graph admits a bounded linear trace into the
continuous intermediate Sobolev space. The trace is initially zero and
represents the restriction of the value field. -/
theorem exists_periodicHigherEnergyGraph_bounded_trace {Lx Ly T : ℝ}
    (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T) (s : ℕ) :
    ∃ B : periodicHigherEnergyGraph Lx Ly T s →L[ℝ] C(↥(Icc 0 T), periodicSobolevHn Lx Ly (s + 1)),
      ∀ u, B u ⟨0,left_mem_Icc.mpr hT⟩ = 0 ∧
        (fun t => B u (Analysis.clampTimeInterval hT t)) =ᵐ[volume.restrict (Ioc 0 T)]
          fun t => periodicSobolevHnRestrict Lx Ly (Nat.le_succ (s + 1)) (u.val.1 t) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let Y := periodicHigherEnergyGraph Lx Ly T s
  let W := periodicSobolevHn Lx Ly (s + 2)
  let Z := periodicSobolevHn Lx Ly s
  let V := periodicSobolevHn Lx Ly (s + 1)
  let P := periodicSobolevHnRestrict Lx Ly (Nat.le_succ (s + 1))
  let fst := ContinuousLinearMap.fst ℝ (Lp W 2 μ) (Lp Z 2 μ)
  let R := (P.compLpL 2 μ).comp (fst.comp Y.subtypeL)
  let _ : CompleteSpace Y := completeSpace_periodicHigherEnergyGraph Lx Ly T s
  let _ : CompleteSpace V := completeSpace_periodicSobolevHn Lx Ly (s + 1)
  have he (u : Y) : R u =ᵐ[μ] fun t => P (u.val.1 t) := P.coeFn_compLpL u.val.1
  have ht (u : Y) : ∃ f : C(↥(Icc 0 T), V), f ⟨0,left_mem_Icc.mpr hT⟩ = 0 ∧
      (fun t => f (Analysis.clampTimeInterval hT t)) =ᵐ[μ] R u := by
    obtain ⟨U,cU,zU,eU⟩ := exists_periodicHigherEnergyGraph_continuous_trace hx hy hT s u
    let f : C(↥(Icc 0 T), V) :=
      ⟨fun t => U t.val, (continuousOn_iff_continuous_domRestrict.mp cU)⟩
    refine ⟨f, zU, ?_⟩
    filter_upwards [eU, he u, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t hu hr hi
    have e : f (Analysis.clampTimeInterval hT t) = U t := by
      rw [Analysis.clampTimeInterval_apply_of_mem hT (Ioc_subset_Icc_self hi)]
      rfl
    exact e.trans (hu.trans hr.symm)
  obtain ⟨B,hB⟩ := @Analysis.exists_bounded_zeroTrace_of_continuous_representatives Y V
    (inferInstanceAs (NormedAddCommGroup Y)) (inferInstanceAs (NormedSpace ℝ Y))
    (inferInstanceAs (CompleteSpace Y))
    (inferInstanceAs (NormedAddCommGroup V)) (inferInstanceAs (NormedSpace ℝ V))
    (inferInstanceAs (CompleteSpace V)) T hT R ht
  refine ⟨B,fun u => ⟨(hB u).1,?_⟩⟩
  have ea : (fun t => B u (Analysis.clampTimeInterval hT t)) =ᵐ[μ] R u := (hB u).2
  exact ea.trans (he u)

set_option maxHeartbeats 2100000 in
/-- The uniform-in-time intermediate Sobolev norm is controlled by one
constant times the higher parabolic graph norm. -/
theorem exists_periodicHigherEnergyGraph_trace_bound {Lx Ly T : ℝ}
    (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T) (s : ℕ) :
    ∃ C : ℝ≥0, ∀ u : periodicHigherEnergyGraph Lx Ly T s,
      ∃ U : C(↥(Icc 0 T), periodicSobolevHn Lx Ly (s + 1)),
        U ⟨0,left_mem_Icc.mpr hT⟩ = 0 ∧
        (fun t => U (Analysis.clampTimeInterval hT t)) =ᵐ[volume.restrict (Ioc 0 T)]
          (fun t => periodicSobolevHnRestrict Lx Ly (Nat.le_succ (s + 1)) (u.val.1 t)) ∧
        ‖U‖ ≤ (C : ℝ) * ‖u‖ := by
  obtain ⟨B,hB⟩ := exists_periodicHigherEnergyGraph_bounded_trace hx hy hT s
  let G := periodicHigherEnergyGraph Lx Ly T s
  let V := C(↥(Icc 0 T), periodicSobolevHn Lx Ly (s + 1))
  obtain ⟨C₀,h₀,hC₀⟩ := @ContinuousLinearMap.bound ℝ ℝ G V
    (inferInstanceAs (SeminormedAddCommGroup G)) (inferInstanceAs (SeminormedAddCommGroup V))
    inferInstance inferInstance (inferInstanceAs (NormedSpace ℝ G))
    (inferInstanceAs (NormedSpace ℝ V)) (RingHom.id ℝ) inferInstance B
  exact ⟨⟨C₀,h₀.le⟩, fun u => ⟨B u, (hB u).1, (hB u).2, hC₀ u⟩⟩

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The sum of the three norms in the manuscript is bounded by the
higher graph norm. The continuous representative has zero trace. -/
theorem exists_periodicHigherEnergyGraph_trace_sum_bound {Lx Ly T : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (hT : 0 ≤ T) (s : ℕ) :
    ∃ C : ℝ≥0, ∀ u : periodicHigherEnergyGraph Lx Ly T s,
      ∃ U : C(↥(Icc 0 T), periodicSobolevHn Lx Ly (s + 1)),
        U ⟨0,left_mem_Icc.mpr hT⟩ = 0 ∧
        (fun t => U (Analysis.clampTimeInterval hT t)) =ᵐ[volume.restrict (Ioc 0 T)]
          (fun t => periodicSobolevHnRestrict Lx Ly (Nat.le_succ (s + 1)) (u.val.1 t)) ∧
        ‖U‖ + ‖u.val.1‖ + ‖u.val.2‖ ≤ (C : ℝ) * ‖u‖ := by
  obtain ⟨C,hC⟩ := exists_periodicHigherEnergyGraph_trace_bound hx hy hT s
  refine ⟨C + 2, fun u => ?_⟩
  obtain ⟨U,h0,he,hU⟩ := hC u
  refine ⟨U,h0,he,?_⟩
  have h1 : ‖u.val.1‖ ≤ ‖u‖ := norm_fst_le u.val
  have h2 : ‖u.val.2‖ ≤ ‖u‖ := norm_snd_le u.val
  push_cast
  linarith only [h1,h2,hU]

end

end DufetelleMath.MathematicalFinance

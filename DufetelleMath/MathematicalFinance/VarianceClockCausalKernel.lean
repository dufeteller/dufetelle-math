/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockCausalL2Extension
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Jointly measurable causal kernels for L² height shocks. -/

open MeasureTheory Set
open scoped ENNReal Interval InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace DufetelleMath.MathematicalFinance

private theorem norm_varianceClockPrefix_toLp {T : ℝ} (hT : 0 ≤ T)
    (t : Icc (0 : ℝ) T) (k : C(Icc (0 : ℝ) T,ℝ)) :
    let ν := (varianceClockTimeMeasure T).restrict (Iic t)
    ‖ContinuousMap.toLp 2 ν ℝ k‖ =
      Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),(k (projIcc 0 T hT s))^2) := by
  intro ν
  have hRep : (ContinuousMap.toLp 2 ν ℝ k : Icc (0 : ℝ) T → ℝ) =ᵐ[ν] k :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν k
  rw [Lp.norm_def,eLpNorm_congr_ae hRep,toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) k.continuous.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
  rw [← one_div,Real.sqrt_eq_rpow]
  congr 1
  have hMeas : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) T → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hEqν : ν = (volume.restrict (Ioc (0 : ℝ) (t : ℝ))).comap Subtype.val := by
    change ((volume.restrict (Ioc (0 : ℝ) T)).comap Subtype.val).restrict (Iic t) = _
    have hset : (Subtype.val : Icc (0 : ℝ) T → ℝ) ⁻¹' Iic (t : ℝ) = Iic t := rfl
    have hInter : Iic (t : ℝ) ∩ Ioc (0 : ℝ) T = Ioc (0 : ℝ) t.val := by
      ext x
      change (x ≤ t.val ∧ 0 < x ∧ x ≤ T) ↔ (0 < x ∧ x ≤ t.val)
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans t.2.2⟩⟩
    rw [← hset,← hMeas.comap_restrict,Measure.restrict_restrict measurableSet_Iic,hInter]
  have hEq (s : Icc (0 : ℝ) T) : (k s)^2 = (k (projIcc 0 T hT s.val))^2 := by rw [projIcc_val]
  rw [hEqν]
  let F := fun s : ℝ => (k (projIcc 0 T hT s))^2
  calc
    _ = ∫ s : Icc (0 : ℝ) T,F s.val ∂(volume.restrict (Ioc (0 : ℝ) t.val)).comap Subtype.val :=
      integral_congr_ae (ae_of_all _ hEq)
    _ = ∫ s in Icc (0 : ℝ) T,F s ∂volume.restrict (Ioc (0 : ℝ) t.val) := integral_subtype_comap measurableSet_Icc F
    _ = _ := by
      have hSet : Ioc (0 : ℝ) t.val ⊆ Icc (0 : ℝ) T := fun _ hs => ⟨hs.1.le,hs.2.trans t.2.2⟩
      rw [Measure.restrict_restrict measurableSet_Icc,inter_eq_right.mpr hSet,intervalIntegral.integral_of_le t.2.1]

/-- Each fixing-time evaluation of the occupation derivative has an
L² representer supported on the calendar prefix up to that fixing. -/
theorem exists_varianceClock_causal_kernel_sections
    {T : ℝ} (hT : 0 ≤ T) (D : C(Icc (0 : ℝ) T,ℝ) →L[ℝ] C(Icc (0 : ℝ) T,ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ k t, |D k t| ≤ K*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),(k (projIcc 0 T hT s))^2)) :
    let ν := varianceClockTimeMeasure T
    ∃ R : Icc (0 : ℝ) T → Icc (0 : ℝ) T → ℝ, ∀ t,
      MemLp (R t) 2 ν ∧ eLpNorm (R t) 2 ν ≤ ENNReal.ofReal K ∧
      (∀ s, t < s → R t s = 0) ∧ ∀ k, D k t = ∫ s,R t s*k s ∂ν := by
  intro ν
  have hExist (t : Icc (0 : ℝ) T) : ∃ R : Icc (0 : ℝ) T → ℝ,
      MemLp R 2 ν ∧ eLpNorm R 2 ν ≤ ENNReal.ofReal K ∧
      (∀ s, t < s → R s = 0) ∧ ∀ k, D k t = ∫ s,R s*k s ∂ν := by
    let νt := ν.restrict (Iic t)
    let Dt := (ContinuousMap.evalCLM ℝ t).comp D
    have hDt (k : C(Icc (0 : ℝ) T,ℝ)) : ‖Dt k‖ ≤ K*‖ContinuousMap.toLp 2 νt ℝ k‖ := by
      rw [norm_varianceClockPrefix_toLp hT t k]
      exact hBound k t
    obtain ⟨a,⟨ha,hFormula⟩,_⟩ := DufetelleMath.MeasureTheory.existsUnique_L2_adjoint_of_continuousMap_bound
      νt Dt hK hDt
    let R := (Iic t).indicator (a : Icc (0 : ℝ) T → ℝ)
    have hMem : MemLp R 2 ν := (memLp_indicator_iff_restrict measurableSet_Iic).mpr (Lp.memLp a)
    refine ⟨R,hMem,?_,?_,?_⟩
    · change eLpNorm ((Iic t).indicator _) 2 ν ≤ _
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Iic,← Lp.enorm_def]
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal ha
    · intro s hs
      exact indicator_of_notMem (s := Iic t) (not_le.mpr hs) _
    · intro k
      calc
        D k t = ∫ s,a s*k s ∂νt := hFormula k
        _ = ∫ s,R s*k s ∂ν := by
          rw [← integral_indicator measurableSet_Iic]
          apply integral_congr_ae
          exact ae_of_all _ (fun s => by
            by_cases hs : s ∈ Iic t <;> simp [R,hs])
  choose R hR using hExist
  exact ⟨R,hR⟩

/-- The causal kernel for the occupation differential can be chosen
jointly measurable in the fixing time and the shock time. -/
theorem exists_varianceClock_joint_causal_kernel
    {T : ℝ} (hT : 0 ≤ T) (D : C(Icc (0 : ℝ) T,ℝ) →L[ℝ] C(Icc (0 : ℝ) T,ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ k t, |D k t| ≤ K*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),(k (projIcc 0 T hT s))^2)) :
    let I := Icc (0 : ℝ) T
    let ν := varianceClockTimeMeasure T
    ∃ R : I × I → ℝ, Measurable R ∧ ∀ t,
      MemLp (fun s => R (t,s)) 2 ν ∧ eLpNorm (fun s => R (t,s)) 2 ν ≤ ENNReal.ofReal K ∧
      (∀ s, t < s → R (t,s) = 0) ∧ ∀ k, D k t = ∫ s,R (t,s)*k s ∂ν := by
  intro I ν
  let H := Lp ℝ 2 ν
  let e := ContinuousMap.toLp (E := ℝ) 2 ν ℝ
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have : IsFiniteMeasure ν := varianceClockTimeMeasure_isFinite T
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology H := by dsimp only [H]; infer_instance
  obtain ⟨A,_,hA⟩ := exists_varianceClock_causalL2_extension hT D hK hBound
  obtain ⟨Q,hQ⟩ := exists_varianceClock_causal_kernel_sections hT D hK hBound
  let Φ := InnerProductSpace.toDual ℝ H
  let a := fun t : I => Φ.symm ((ContinuousMap.evalCLM ℝ t).comp A)
  have hInner (t : I) (k : H) : ⟪a t,k⟫_ℝ = A k t :=
    InnerProductSpace.toDual_symm_apply ..
  have ha : Measurable a := DufetelleMath.MeasureTheory.measurable_of_measurable_real_inner_right a
    (fun k => by simpa only [hInner] using (A k).continuous.measurable)
  obtain ⟨R₀,hR₀,hRep⟩ := DufetelleMath.MeasureTheory.exists_measurable_L2_representatives ν a ha
  let B : Set (I × I) := {p | p.2 ≤ p.1}
  let R := B.indicator R₀
  refine ⟨R,hR₀.indicator (measurableSet_le measurable_snd measurable_fst),?_⟩
  intro t
  let b := (hQ t).1.toLp (Q t)
  have hPair (k : C(I,ℝ)) : ⟪b,e k⟫_ℝ = D k t := by
    rw [L2.inner_def,(hQ t).2.2.2 k]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (hQ t).1,ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν k]
      with s hs hk
    rw [hs,hk,Real.inner_apply,mul_comm]
  have hEq : a t = b := by
    apply Φ.injective
    apply ContinuousLinearMap.ext
    apply congrFun
    exact (ContinuousMap.toLp_denseRange ℝ ν ℝ (by norm_num)).equalizer (Φ (a t)).continuous (Φ b).continuous
      (funext (fun k => by
        change Φ (a t) (e k) = Φ b (e k)
        dsimp only [Φ]
        rw [InnerProductSpace.toDual_apply_apply,InnerProductSpace.toDual_apply_apply,hInner,hA,hPair]))
  have he : (fun s => R₀ (t,s)) =ᵐ[ν] Q t := (hRep t).trans
    (by rw [hEq]; exact MemLp.coeFn_toLp (hQ t).1)
  have he' : (fun s => R (t,s)) =ᵐ[ν] Q t := by
    filter_upwards [he] with s hs
    by_cases hst : s ≤ t
    · exact (indicator_of_mem (show (t,s) ∈ B from hst) R₀).trans hs
    · change B.indicator R₀ (t,s) = Q t s
      rw [indicator_of_notMem (show (t,s) ∉ B from hst) R₀,(hQ t).2.2.1 s (lt_of_not_ge hst)]
  refine ⟨(hQ t).1.ae_eq he'.symm,?_,?_,?_⟩
  · rw [eLpNorm_congr_ae he']
    exact (hQ t).2.1
  · intro s hs
    exact indicator_of_notMem (show (t,s) ∉ B from not_le.mpr hs) R₀
  · intro k
    rw [(hQ t).2.2.2 k]
    apply integral_congr_ae
    filter_upwards [he'] with s hs
    rw [hs]

end DufetelleMath.MathematicalFinance

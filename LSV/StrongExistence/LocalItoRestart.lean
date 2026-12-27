/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.StochasticTimeRestart
import LSV.StrongExistence.FiniteItoFromBrackets
import LSV.StrongExistence.CanonicalLocalItoIntegral
import LSV.OriginalScalarRestart

/-! A deterministic restart preserves the actual local integral and its
clock, including when a localizing time precedes the restart. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Re-centre a genuine local Itô integral on a shorter time interval.
The restarted integral is the same increment of the original path. -/
theorem IsContinuousLocalUnitClockItoIntegral.restart
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W U : Icc (0 : ℝ) d.T → Ω → ℝ} {J : Ω → C(Icc (0 : ℝ) d.T, ℝ)}
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W (d.progressiveRealExtension hT.le U) J)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (hU : IsStronglyProgressive ℱ U)
    (r : ℝ) (hr : 0 ≤ r) (hrT : r < d.T) :
    let e := d.scalarRestart r ⟨hr,hrT.le⟩
    let ℱ' := restartFiltration hr (relativeCompletedFiltration μ ℱ)
    e.IsContinuousLocalUnitClockItoIntegral (sub_nonneg.mpr hrT.le) μ ℱ'
      (restartDisplacement hr hrT.le W)
      (e.progressiveRealExtension (sub_nonneg.mpr hrT.le) (U ∘ restartTime hr))
      (restartIntegralPath hr hrT.le ∘ J) := by
  intro e ℱ'
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let : Fact (0 ≤ e.T) := ⟨sub_nonneg.mpr hrT.le⟩
  have heT : 0 < e.T := sub_pos.mpr hrT
  let ℱc := relativeCompletedFiltration μ ℱ
  have hcc : relativeCompletedFiltration μ ℱc = ℱc := relativeCompletedFiltration_idempotent μ ℱ
  have hcc' : relativeCompletedFiltration μ ℱ' = ℱ' := restartFiltration_relativeComplete hr hcc
  have hUc : IsStronglyProgressive ℱc U := fun t =>
    (hU t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hUr := LSV.IsStronglyProgressive.restartTime hr hUc
  have hJc := hJ.relativeCompleted (hT := hT) hW hWc hU
  have hWc' := hW.relativeCompleted
  let F := d.progressiveRealExtension hT.le U
  let F' := e.progressiveRealExtension heT.le (U ∘ restartTime hr)
  let W' := restartDisplacement hr hrT.le W
  let J' := restartIntegralPath hr hrT.le ∘ J
  let ξ := volume.restrict (Ioc 0 d.T)
  let ξ' := volume.restrict (Ioc 0 e.T)
  have hW' : FiniteHorizonBrownian e.T heT.le μ ℱ' W' := DufetelleMath.StochasticCalculus.brownian_restart hr hrT.le hWc'
  have hW'c (w : Ω) : Continuous (W' · w) :=
    ((hWc w).comp (continuous_restartTime hr)).sub continuous_const
  have hFm := d.progressiveRealExtension_measurable hT.le ℱc U hUc
  have hF'm := e.progressiveRealExtension_measurable heT.le ℱ' (U ∘ restartTime hr) hUr
  have htranslate (s : ℝ) (hs : s ∈ Ioc 0 e.T) (w : Ω) : F' s w = F (r+s) w := by
    change U (restartTime hr (scalarTimeClamp e.T heT.le s)) w =
      U (scalarTimeClamp d.T hT.le (r+s)) w
    have hsT : s ≤ d.T-r := hs.2
    have hz : r+s ∈ Icc 0 d.T := ⟨add_nonneg hr hs.1.le,by linarith⟩
    have ht : restartTime hr (scalarTimeClamp e.T heT.le s) = scalarTimeClamp d.T hT.le (r+s) := by
      apply Subtype.ext
      change r+(scalarTimeClamp e.T heT.le s).val = (scalarTimeClamp d.T hT.le (r+s)).val
      rw [scalarTimeClamp_value _ _ _ (Ioc_subset_Icc_self hs),scalarTimeClamp_value _ _ _ hz]
    rw [ht]
  have hiShift (g g' : ℝ → Ω → ℝ)
      (hin : Integrable (fun z : Ω × ℝ => g z.2 z.1) (μ.prod ξ))
      (he : ∀ w s, s ∈ Ioc 0 e.T → g (r+s) w = g' s w) :
      Integrable (fun z : Ω × ℝ => g' z.2 z.1) (μ.prod ξ') := by
    have hπ := (MeasurePreserving.id μ).prod (restart_time_measurePreserving d.T r)
    have hle : volume.restrict (Ioc r d.T) ≤ ξ :=
      Measure.restrict_mono (Ioc_subset_Ioc hr le_rfl) le_rfl
    have h := hπ.integrable_comp_of_integrable (hin.mono_measure (Measure.prod_mono le_rfl hle))
    apply h.congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with z hz
    exact he z.1 z.2 hz
  have hi' : StronglyAdapted ℱ' (fun t w => J' w t) := by
    intro t
    exact (hJc.stronglyAdapted (restartTime hr t)).sub
      ((hJc.stronglyAdapted ⟨r,hr,hrT.le⟩).mono (ℱc.mono (by
        change r ≤ r+t.val
        linarith [t.2.1])))
  have hJm : Measurable J' := ContinuousMap.measurable_iff_eval.2
    (fun t => ((hi' t).mono (ℱ'.le t)).measurable)
  obtain ⟨σ,hσ,hmono,hend,hpieces⟩ := hJc
  let τ (n : ℕ) (w : Ω) := restartStop hrT.le (σ n w)
  have hτ (n : ℕ) : IsStoppingTime ℱ' (fun w => (τ n w : WithTop (Icc (0 : ℝ) (d.T-r)))) :=
    restartStop_isStoppingTime hr hrT.le ℱc (σ n) (hσ n)
  have hPiece (n : ℕ) :
      let S' := fun t w => W' (min t (τ n w)) w
      let Z' := fun t w => J' w (min t (τ n w))
      let θ' := e.stoppedBracketDensity (fun _ _ => 1) (τ n)
      Martingale Z' ℱ' μ ∧ e.IsFiniteBracketEnergyItoIntegral heT.le μ ℱ' S' θ' F' Z' ∧
        Martingale (fun t w => (Z' t w)^2 - ∫ s in Ioc 0 t.val,(F' s w)^2*θ' s w) ℱ' μ := by
    let S := fun t w => W (min t (σ n w)) w
    let Z := fun t w => J w (min t (σ n w))
    intro S' Z' θ'
    let θ := d.stoppedBracketDensity (fun _ _ => 1) (σ n)
    obtain ⟨hSM,hS₂,hθi,hSQ⟩ := d.unitClock_stopped_driver_data hT μ ℱc W hWc'.martingale
      hWc'.square_martingale hWc'.memLp_two hWc (σ n) (hσ n)
    obtain ⟨hS'M,hS'₂,hθ'i,hS'Q⟩ := e.unitClock_stopped_driver_data heT μ ℱ' W' hW'.martingale
      hW'.square_martingale hW'.memLp_two hW'c (τ n) (hτ n)
    have hZc (w : Ω) : Continuous (Z · w) := (J w).continuous.comp (continuous_id.min continuous_const)
    have hSc (w : Ω) : Continuous (S · w) := (hWc w).comp (continuous_id.min continuous_const)
    have hS'c (w : Ω) : Continuous (S' · w) := (hW'c w).comp (continuous_id.min continuous_const)
    have hZ'c (w : Ω) : Continuous (Z' · w) := (J' w).continuous.comp (continuous_id.min continuous_const)
    have hθm := d.stoppedBracketDensity_measurable (fun _ _ => 1) measurable_const (σ n)
      (d.finite_stoppingTime_measurable ℱc (σ n) (hσ n))
    have hθ'm := e.stoppedBracketDensity_measurable (fun _ _ => 1) measurable_const (τ n)
      (e.finite_stoppingTime_measurable ℱ' (τ n) (hτ n))
    have hθ₀ (s : ℝ) (w : Ω) : 0 ≤ θ s w := indicator_nonneg (fun _ _ => zero_le_one) _
    have hθ'₀ (s : ℝ) (w : Ω) : 0 ≤ θ' s w := indicator_nonneg (fun _ _ => zero_le_one) _
    have hS₀ : S ⊥ =ᵐ[μ] 0 :=
      hWc'.zero_ae.mono (fun w hw => by
        change W (min (⊥ : Icc (0 : ℝ) d.T) (σ n w)) w = 0
        rw [min_eq_left bot_le]
        exact hw)
    have hSI := d.unitField_isFiniteBracketEnergyIntegral hT μ ℱc S θ hSM.stronglyAdapted hS₂ hS₀ hθi
    have hZ₂ := (hpieces.integral_property n).integral_memLp
    have hZM := hpieces.integral_martingale n
    have hZZ := hpieces.integral_compensator n
    have hSS : Martingale (fun t w => S t w*S t w-d.bracketDensityPrimitive θ t w) ℱc μ := by
      simpa only [pow_two] using hSQ
    obtain ⟨hFi,hSZ⟩ := d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱc S S θ θ θ
      hSM hSM hθm hθm hθm hθi hθi (ae_of_all _ (fun z => ⟨hθ₀ _ _,hθ₀ _ _,by rw [pow_two]⟩))
      hSQ hSQ hSS hS₂ hS₂ hSc hSc (fun _ _ => 1) U S Z (fun _ => stronglyMeasurable_const)
      hUc hSI (hpieces.integral_property n) hSM hZM
    rw [hcc] at hSZ
    simp only [progressiveRealExtension,one_mul] at hFi hSZ
    have hF₂ := d.bracketEnergy_memLp_integrable_square μ θ F hθm
      (ae_of_all _ (fun z => hθ₀ z.2 z.1)) (hpieces.integral_property n).integrand_memLp
    have hθeq (w : Ω) (s : ℝ) (hs : s ∈ Ioc 0 e.T) : θ (r+s) w = θ' s w := by
      by_cases h : s ≤ (τ n w).val
      · have ht := (restartStop_allows_time hrT.le (σ n w) hs.1).1 h
        simp [θ,θ',stoppedBracketDensity,h,ht]
      · have ht : ¬r+s ≤ (σ n w).val := fun ht => h ((restartStop_allows_time hrT.le (σ n w) hs.1).2 ht)
        simp [θ,θ',stoppedBracketDensity,h,ht]
    have hQ (w : Ω) (s : ℝ) (hs : s ∈ Ioc 0 e.T) :
        (F (r+s) w)^2*θ (r+s) w = (F' s w)^2*θ' s w := by rw [htranslate s hs w,hθeq w s hs]
    have hC (w : Ω) (s : ℝ) (hs : s ∈ Ioc 0 e.T) :
        F (r+s) w*θ (r+s) w = F' s w*θ' s w := by rw [htranslate s hs w,hθeq w s hs]
    have hSr : restartDisplacement hr hrT.le S = S' := by
      funext t w
      exact restartDisplacement_stopped hr hrT.le W (σ n) t w
    have hZr : restartDisplacement hr hrT.le Z = Z' := by
      funext t w
      exact restartDisplacement_stopped hr hrT.le (fun t w => J w t) (σ n) t w
    have hZ'M := martingale_restartDisplacement hr hrT.le hZM
    rw [hZr] at hZ'M
    have hZ'₂ (t : Icc (0 : ℝ) e.T) : MemLp (Z' t) 2 μ := by
      rw [← hZr]
      exact (hZ₂ _).sub (hZ₂ _)
    have hZ'₀ : Z' ⟨0,le_rfl,heT.le⟩ =ᵐ[μ] 0 := by
      rw [← hZr]
      exact ae_of_all _ (fun _ => by simp [restartDisplacement,restartTime])
    have hZ'Q := martingale_restart_mixed_density hr hrT.le hcc hZM hZM hZ₂ hZ₂
      (fun s w => (F s w)^2*θ s w) (fun s w => (F' s w)^2*θ' s w)
      (((hF'm.pow_const 2).mul hθ'm).comp measurable_swap) hF₂
      (ae_of_all _ (fun w => (ae_restrict_mem measurableSet_Ioc).mono (fun s hs => hQ w s hs)))
      (by simpa only [pow_two] using hZZ)
    have hS'Z' := martingale_restart_mixed_density hr hrT.le hcc hSM hZM hS₂ hZ₂
      (fun s w => F s w*θ s w) (fun s w => F' s w*θ' s w) ((hF'm.mul hθ'm).comp measurable_swap)
      hFi (ae_of_all _ (fun w => (ae_restrict_mem measurableSet_Ioc).mono (fun s hs => hC w s hs))) hSZ
    rw [hZr] at hZ'Q
    rw [hSr,hZr] at hS'Z'
    have hZ'Q' : Martingale (fun t w => (Z' t w)^2 -
        e.bracketDensityPrimitive (fun s w => (F' s w)^2*θ' s w) t w) ℱ' μ := by
      simpa only [pow_two,bracketDensityPrimitive] using hZ'Q
    have hqi := hiShift (fun s w => (F s w)^2*θ s w) (fun s w => (F' s w)^2*θ' s w) hF₂ hQ
    refine ⟨hZ'M,?_,hZ'Q'⟩
    exact finiteBracketEnergy_integral_of_actual_brackets (hT := heT)
      μ ℱ' hcc' S' Z' (U ∘ restartTime hr) hS'M hZ'M hS'c hZ'c hS'₂ hZ'₂ hZ'₀ hUr θ'
      hθ'm hθ'i (ae_of_all _ (fun z => hθ'₀ z.2 z.1)) hqi hS'Q hZ'Q' hS'Z'
  refine ⟨τ,hτ,hmono.mono (fun w hw => (restartStop_monotone hrT.le).comp hw),
    hend.mono (fun w hw => ⟨hw.choose,fun n hn => restartStop_terminal hrT.le _ (hw.choose_spec n hn)⟩),
    hJm,hi',fun n => (hPiece n).1,fun n => (hPiece n).2.1,fun n => (hPiece n).2.2⟩

end LSV.OriginalLSVCoefficientValues

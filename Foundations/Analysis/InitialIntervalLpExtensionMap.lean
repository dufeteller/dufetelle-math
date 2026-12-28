/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.InitialIntervalGraphRestriction

/-! Isometric extension of a Bochner source by zero from an initial interval. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {t T : ℝ} (htT : t ≤ T)

local notation "μ[" s "]" => volume.restrict (Ioc 0 s)
local notation "I" => Ioc 0 t

include htT

private theorem initialIntervalMeasure_restrict : (μ[T]).restrict I = μ[t] :=
  Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right htT)

private theorem initialIntervalIndicator_ae_eq {A : Type*} [Zero A] {f g : ℝ → A}
    (h : f =ᵐ[μ[t]] g) : Set.indicator I f =ᵐ[μ[T]] Set.indicator I g := by
  have hr : f =ᵐ[(μ[T]).restrict I] g := by rwa [initialIntervalMeasure_restrict htT]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hr] with x hx
  by_cases hm : x ∈ I
  · rw [indicator_of_mem hm,indicator_of_mem hm,hx hm]
  · rw [indicator_of_notMem hm,indicator_of_notMem hm]

omit [NormedSpace ℝ E] in
private theorem memLp_initialIntervalIndicator (f : Lp E 2 μ[t]) :
    MemLp (Set.indicator I (f : ℝ → E)) 2 μ[T] := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioc,initialIntervalMeasure_restrict htT]
  exact Lp.memLp f

/-- Extending by zero is a linear isometry on square-integrable Bochner sources. -/
noncomputable def initialIntervalLpExtensionMap :
    Lp E 2 μ[t] →ₗᵢ[ℝ] Lp E 2 μ[T] where
  toFun f := (memLp_initialIntervalIndicator htT f).toLp _
  map_add' f g := by
    let e (f : Lp E 2 μ[t]) := (memLp_initialIntervalIndicator htT f).toLp _
    change e (f+g) = e f+e g
    apply Lp.ext
    have h₀ := (memLp_initialIntervalIndicator htT (f+g)).coeFn_toLp
    have h₁ := (memLp_initialIntervalIndicator htT f).coeFn_toLp
    have h₂ := (memLp_initialIntervalIndicator htT g).coeFn_toLp
    have h := initialIntervalIndicator_ae_eq htT (Lp.coeFn_add f g)
    filter_upwards [h₀,h₁,h₂,h,Lp.coeFn_add (e f) (e g)] with x he hf hg hs ha
    rw [he,hs,ha,Pi.add_apply,hf,hg]
    by_cases hm : x ∈ I
    · simp only [indicator_of_mem hm, Pi.add_apply]
    · simp only [indicator_of_notMem hm,add_zero]
  map_smul' c f := by
    let e (f : Lp E 2 μ[t]) := (memLp_initialIntervalIndicator htT f).toLp _
    change e (c • f) = c • e f
    apply Lp.ext
    have h₀ := (memLp_initialIntervalIndicator htT (c • f)).coeFn_toLp
    have h₁ := (memLp_initialIntervalIndicator htT f).coeFn_toLp
    have h := initialIntervalIndicator_ae_eq htT (Lp.coeFn_smul c f)
    filter_upwards [h₀,h₁,h,Lp.coeFn_smul c (e f)] with x he hf hs ha
    rw [he,hs,ha,Pi.smul_apply,hf]
    by_cases hm : x ∈ I
    · simp only [indicator_of_mem hm,Pi.smul_apply]
    · simp only [indicator_of_notMem hm,smul_zero]
  norm_map' f := by
    let e := (memLp_initialIntervalIndicator htT f).toLp _
    change ‖e‖ = ‖f‖
    rw [Lp.norm_def,eLpNorm_congr_ae (memLp_initialIntervalIndicator htT f).coeFn_toLp,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc,initialIntervalMeasure_restrict htT,← Lp.norm_def]

/-- The extension is the original source on the initial interval and zero afterwards. -/
theorem initialIntervalLpExtensionMap_ae (f : Lp E 2 μ[t]) :
    initialIntervalLpExtensionMap htT f =ᵐ[μ[T]] Set.indicator I (f : ℝ → E) :=
  (memLp_initialIntervalIndicator htT f).coeFn_toLp

/-- Restricting the zero extension recovers the original data. -/
theorem initialIntervalLpRestriction_extensionMap (f : Lp E 2 μ[t]) :
    initialIntervalLpRestriction E htT (initialIntervalLpExtensionMap htT f) = f := by
  let e := initialIntervalLpExtensionMap htT f
  apply Lp.ext
  have hm : μ[t] ≤ μ[T] := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right htT)
  filter_upwards [initialIntervalLpRestriction_ae htT e, ae_mono hm (initialIntervalLpExtensionMap_ae htT f),
    ae_restrict_mem (μ := volume) (s := I) measurableSet_Ioc] with x h₁ h₂ hx
  exact h₁.trans (h₂.trans (indicator_of_mem hx _))

/-- The zero extension commutes with square-time lifting of a bounded spatial map. -/
theorem initialIntervalLpExtensionMap_compLpL (L : E →L[ℝ] F) (f : Lp E 2 μ[t]) :
    initialIntervalLpExtensionMap htT (L.compLpL 2 μ[t] f) =
      L.compLpL 2 μ[T] (initialIntervalLpExtensionMap htT f) := by
  apply Lp.ext
  have h := initialIntervalIndicator_ae_eq htT (L.coeFn_compLpL f)
  filter_upwards [initialIntervalLpExtensionMap_ae htT (L.compLpL 2 μ[t] f),h,
    initialIntervalLpExtensionMap_ae htT f,L.coeFn_compLpL (initialIntervalLpExtensionMap htT f)]
    with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₄,h₃]
  by_cases hm : x ∈ I
  · simp only [indicator_of_mem hm]
  · simp only [indicator_of_notMem hm,map_zero]

end DufetelleMath.Analysis

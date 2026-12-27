/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.StochasticCalculus.BrownianMartingales
import Foundations.Probability.RelativeCompletion
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic time restriction for Brownian drivers and martingale
brackets on finite intervals. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

noncomputable section

namespace LSV

/-- Embed the translated time interval into the original interval. -/
def restartTime {T r : ℝ} (hr : 0 ≤ r) (t : Icc (0 : ℝ) (T-r)) : Icc (0 : ℝ) T :=
  ⟨r+t.val,⟨by linarith [t.2.1],by linarith [t.2.2]⟩⟩

theorem restartTime_monotone {T r : ℝ} (hr : 0 ≤ r) : Monotone (restartTime (T := T) hr) :=
  fun _ _ ht => add_le_add_right (show (_ : ℝ) ≤ _ from ht) r

theorem continuous_restartTime {T r : ℝ} (hr : 0 ≤ r) : Continuous (restartTime (T := T) hr) :=
  (continuous_const.add continuous_subtype_val).subtype_mk _

/-- Filtration on the shifted interval, retaining the original past at the
restart time. -/
def restartFiltration {Ω : Type*} [MeasurableSpace Ω] {T r : ℝ} (hr : 0 ≤ r)
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)) :
    Filtration (Icc (0 : ℝ) (T-r)) (inferInstance : MeasurableSpace Ω) where
  seq t := ℱ (restartTime hr t)
  mono' := fun _ _ h => ℱ.mono (restartTime_monotone hr h)
  le' t := ℱ.le (restartTime hr t)

/-- The martingale restricted to the restarted interval is still a martingale. -/
theorem martingale_restart {Ω : Type*} [MeasurableSpace Ω] {T r : ℝ} (hr : 0 ≤ r)
    {μ : Measure Ω} {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) T → Ω → ℝ} (hW : Martingale W ℱ μ) :
    Martingale (W ∘ restartTime hr) (restartFiltration hr ℱ) μ :=
  ⟨fun _ => hW.stronglyAdapted _,fun _ _ hst => hW.condExp_ae_eq (restartTime_monotone hr hst)⟩

/-- Original time on the shifted interval, re-centred at the initial value.
Only differences are transported, so the state at the restart is retained
in the initial sigma algebra. -/
def restartDisplacement {Ω : Type*} {T r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
    (W : Icc (0 : ℝ) T → Ω → ℝ) (t : Icc (0 : ℝ) (T-r)) (w : Ω) : ℝ :=
  W (restartTime hr t) w - W ⟨r,hr,hrT⟩ w

theorem martingale_restartDisplacement {Ω : Type*} [MeasurableSpace Ω] {T r : ℝ}
    (hr : 0 ≤ r) (hrT : r ≤ T) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) T → Ω → ℝ} (hW : Martingale W ℱ μ) :
    Martingale (restartDisplacement hr hrT W) (restartFiltration hr ℱ) μ := by
  let : Fact (0 ≤ T-r) := ⟨sub_nonneg.mpr hrT⟩
  let t₀ : Icc (0 : ℝ) (T-r) := ⟨0,le_rfl,sub_nonneg.mpr hrT⟩
  have he : restartTime hr t₀ = ⟨r,hr,hrT⟩ := Subtype.ext (add_zero _)
  have ha : StronglyMeasurable[(restartFiltration hr ℱ) ⊥] (W ⟨r,hr,hrT⟩) := by
    change StronglyMeasurable[ℱ (restartTime hr t₀)] _
    rw [he]
    exact hW.stronglyAdapted _
  exact (martingale_restart hr hW).sub (martingale_const_fun _ _ ha (hW.integrable _))

/-- Multiplication by a square-integrable initial variable preserves a
square-integrable real martingale. -/
theorem martingale_mul_initial
    {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι] [OrderBot ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)} {X : ι → Ω → ℝ}
    (hX : Martingale X ℱ μ) (hX₂ : ∀ t, MemLp (X t) 2 μ)
    (B : Ω → ℝ) (hB : StronglyMeasurable[ℱ ⊥] B) (hB₂ : MemLp B 2 μ) :
    Martingale (fun t w => B w*X t w) ℱ μ := by
  refine ⟨fun t => (hB.mono (ℱ.mono bot_le)).mul (hX.stronglyAdapted t),?_⟩
  intro s t hst
  filter_upwards [condExp_mul_of_stronglyMeasurable_left
    (hB.mono (ℱ.mono bot_le : ℱ ⊥ ≤ ℱ s)) (hB₂.integrable_mul (hX₂ t)) (hX.integrable t),
    hX.condExp_ae_eq hst] with w h₁ h₂
  exact h₁.trans (congrArg (fun x => B w*x) h₂)

/-- Re-centering two martingales at a deterministic restart also
re-centers their mixed compensator. -/
theorem martingale_restart_mixed_compensator
    {Ω : Type*} [MeasurableSpace Ω] {T r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W Y B : Icc (0 : ℝ) T → Ω → ℝ} (hW : Martingale W ℱ μ) (hY : Martingale Y ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hY₂ : ∀ t, MemLp (Y t) 2 μ)
    (hC : Martingale (fun t w => W t w * Y t w-B t w) ℱ μ) :
    Martingale (fun t w => restartDisplacement hr hrT W t w*restartDisplacement hr hrT Y t w -
      restartDisplacement hr hrT B t w) (restartFiltration hr ℱ) μ := by
  let : Fact (0 ≤ T-r) := ⟨sub_nonneg.mpr hrT⟩
  let s : Icc (0 : ℝ) T := ⟨r,hr,hrT⟩
  have he : restartTime hr (⊥ : Icc (0 : ℝ) (T-r)) = s := Subtype.ext (add_zero _)
  have hw : StronglyMeasurable[(restartFiltration hr ℱ) ⊥] (W s) := by
    change StronglyMeasurable[ℱ (restartTime hr ⊥)] _
    rw [he]
    exact hW.stronglyAdapted _
  have hy : StronglyMeasurable[(restartFiltration hr ℱ) ⊥] (Y s) := by
    change StronglyMeasurable[ℱ (restartTime hr ⊥)] _
    rw [he]
    exact hY.stronglyAdapted _
  have hw₂ (t : Icc (0 : ℝ) (T-r)) : MemLp (restartDisplacement hr hrT W t) 2 μ :=
    (hW₂ _).sub (hW₂ s)
  have hy₂ (t : Icc (0 : ℝ) (T-r)) : MemLp (restartDisplacement hr hrT Y t) 2 μ :=
    (hY₂ _).sub (hY₂ s)
  have hwY := martingale_mul_initial (martingale_restartDisplacement hr hrT hY) hy₂ (W s) hw (hW₂ s)
  have hyW := martingale_mul_initial (martingale_restartDisplacement hr hrT hW) hw₂ (Y s) hy (hY₂ s)
  convert ((martingale_restartDisplacement hr hrT hC).sub hwY).sub hyW using 1
  funext t w
  dsimp only [restartDisplacement,Pi.sub_apply,s]
  ring

/-- The Brownian motion translated by the deterministic restart time is
Brownian relative to the shifted filtration. -/
theorem _root_.DufetelleMath.StochasticCalculus.brownian_restart
    {Ω : Type*} [MeasurableSpace Ω] {T r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
    {μ : Measure Ω} {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) T → Ω → ℝ} {hT : 0 ≤ T}
    (hW : FiniteHorizonBrownian T hT μ ℱ W) :
    FiniteHorizonBrownian (T-r) (sub_nonneg.mpr hrT) μ (restartFiltration hr ℱ)
      (restartDisplacement hr hrT W) := by
  let t₀ : Icc (0 : ℝ) (T-r) := ⟨0,le_rfl,sub_nonneg.mpr hrT⟩
  have hz : restartTime hr t₀ = ⟨r,hr,hrT⟩ := Subtype.ext (add_zero _)
  have hi (s t : Icc (0 : ℝ) (T-r)) :
      (fun w => restartDisplacement hr hrT W t w-restartDisplacement hr hrT W s w) =
        fun w => W (restartTime hr t) w-W (restartTime hr s) w := by
    funext w
    unfold restartDisplacement
    ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t
    exact (hW.stronglyAdapted (restartTime hr t)).sub
      ((hW.stronglyAdapted ⟨r,hr,hrT⟩).mono (ℱ.mono (by change r ≤ r+t.val; linarith [t.2.1])))
  · exact hW.continuous_ae.mono (fun w hw => (hw.comp (continuous_restartTime hr)).sub continuous_const)
  · exact ae_of_all _ (fun w => by simp [restartDisplacement,hz,t₀])
  · intro s t hst
    rw [hi]
    have hδ : (⟨(restartTime hr t).val-(restartTime hr s).val,
        sub_nonneg.mpr (restartTime_monotone hr hst)⟩ : ℝ≥0) = ⟨t.val-s.val,sub_nonneg.mpr hst⟩ :=
      Subtype.ext (by dsimp [restartTime]; ring)
    simpa only [hδ] using hW.increment_law _ _ (restartTime_monotone hr hst)
  · intro s t hst
    rw [hi]
    exact hW.increment_indep _ _ (restartTime_monotone hr hst)

/-- Lebesgue measure on the restarted time interval is translated
without changing the time integration convention. -/
theorem restart_time_measurePreserving (T r : ℝ) :
    MeasurePreserving (fun t : ℝ => r+t) (volume.restrict (Ioc 0 (T-r))) (volume.restrict (Ioc r T)) := by
  have hp := (measurePreserving_add_left volume r).restrict_preimage (s := Ioc r T) measurableSet_Ioc
  have he : (fun t : ℝ => r+t) ⁻¹' Ioc r T = Ioc 0 (T-r) := by
    ext t
    simp only [mem_preimage,mem_Ioc]
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
  rwa [he] at hp

/-- If the original stop is before the restart, the translated stop is zero. -/
def restartStop {T r : ℝ} (hrT : r ≤ T) (s : Icc (0 : ℝ) T) : Icc (0 : ℝ) (T-r) :=
  ⟨max 0 (s.val-r),⟨le_max_left ..,max_le (sub_nonneg.mpr hrT) (sub_le_sub_right s.2.2 r)⟩⟩

theorem restartStop_le_iff {T r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
    (s : Icc (0 : ℝ) T) (t : Icc (0 : ℝ) (T-r)) :
    restartStop hrT s ≤ t ↔ s ≤ restartTime hr t := by
  change max 0 (s.val-r) ≤ t.val ↔ s.val ≤ r+t.val
  rw [max_le_iff, and_iff_right t.2.1, sub_le_iff_le_add, add_comm r]

theorem restartStop_isStoppingTime {Ω : Type*} [MeasurableSpace Ω] {T r : ℝ}
    (hr : 0 ≤ r) (hrT : r ≤ T)
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (τ : Ω → Icc (0 : ℝ) T) (hτ : IsStoppingTime ℱ (fun w => (τ w : WithTop (Icc (0 : ℝ) T)))) :
    IsStoppingTime (restartFiltration hr ℱ) (fun w => (restartStop hrT (τ w) : WithTop (Icc (0 : ℝ) (T-r)))) := by
  intro t
  change MeasurableSet[ℱ (restartTime hr t)]
    {w | (↑(restartStop hrT (τ w)) : WithTop (Icc (0 : ℝ) (T-r))) ≤ (t : WithTop (Icc (0 : ℝ) (T-r)))}
  have he : {w | restartStop hrT (τ w) ≤ t} = {w | τ w ≤ restartTime hr t} := by
    ext w
    exact restartStop_le_iff hr hrT (τ w) t
  simp only [WithTop.coe_le_coe,he]
  simpa only [WithTop.coe_le_coe] using hτ (restartTime hr t)

theorem restartStop_monotone {T r : ℝ} (hrT : r ≤ T) : Monotone (restartStop hrT) := by
  intro s t h
  change max (0 : ℝ) (s.val-r) ≤ max 0 (t.val-r)
  exact max_le_max le_rfl (sub_le_sub_right (show s.val ≤ t.val from h) r)

theorem restartStop_terminal {T r : ℝ} (hrT : r ≤ T) (s : Icc (0 : ℝ) T) (hs : s.val = T) :
    (restartStop hrT s).val = T-r := by
  simp only [restartStop,hs,max_eq_right (sub_nonneg.mpr hrT)]

theorem restartDisplacement_stopped {Ω : Type*} {T r : ℝ}
    (hr : 0 ≤ r) (hrT : r ≤ T) (W : Icc (0 : ℝ) T → Ω → ℝ)
    (τ : Ω → Icc (0 : ℝ) T) (t : Icc (0 : ℝ) (T-r)) (w : Ω) :
    restartDisplacement hr hrT (fun t w => W (min t (τ w)) w) t w =
      restartDisplacement hr hrT W (min t (restartStop hrT (τ w))) w := by
  let s : Icc (0 : ℝ) T := ⟨r,hr,hrT⟩
  let z : Icc (0 : ℝ) (T-r) := ⟨0,le_rfl,sub_nonneg.mpr hrT⟩
  have hst : s ≤ restartTime hr t := by change r ≤ r+t.val; linarith [t.2.1]
  by_cases h : s ≤ τ w
  · have hh : restartTime hr (min t (restartStop hrT (τ w))) = min (restartTime hr t) (τ w) := by
      have he : restartTime hr (restartStop hrT (τ w)) = τ w := by
        apply Subtype.ext
        change r + max 0 ((τ w).val-r) = _
        rw [max_eq_right (sub_nonneg.mpr (show r ≤ (τ w).val from h))]
        ring
      rw [Monotone.map_min (restartTime_monotone hr),he]
    change W (min (restartTime hr t) (τ w)) w - W (min s (τ w)) w =
      W (restartTime hr (min t (restartStop hrT (τ w)))) w-W s w
    rw [min_eq_left h,hh]
  · have hs : τ w ≤ s := le_of_not_ge h
    have hh : restartStop hrT (τ w) = z := by
      apply Subtype.ext
      exact max_eq_left (sub_nonpos_of_le hs)
    change W (min (restartTime hr t) (τ w)) w-W (min s (τ w)) w =
      W (restartTime hr (min t (restartStop hrT (τ w)))) w-W s w
    rw [min_eq_right (hs.trans hst),min_eq_right hs,hh,min_eq_right (show z ≤ t from t.2.1),
      show restartTime hr z = s from Subtype.ext (add_zero _),sub_self,sub_self]

theorem restartStop_allows_time {T r : ℝ} (hrT : r ≤ T) (s : Icc (0 : ℝ) T)
    {t : ℝ} (ht : 0 < t) : t ≤ (restartStop hrT s).val ↔ r+t ≤ s.val := by
  change t ≤ max 0 (s.val-r) ↔ _
  rw [le_max_iff,or_iff_right ht.not_ge]
  rw [le_sub_iff_add_le,add_comm t]

/-- Difference of the original bracket primitives is its translated primitive. -/
theorem restart_setIntegral_sub {T r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc 0 (T-r))
    (f : ℝ → ℝ) (hf : IntegrableOn f (Ioc 0 T)) :
    (∫ s in Ioc 0 (r+t), f s) - (∫ s in Ioc 0 r, f s) = ∫ s in Ioc 0 t, f (r+s) := by
  have hrT : r ≤ T := by linarith [ht.1,ht.2]
  have hrt : r+t ≤ T := by linarith [ht.2]
  have hrt₀ : 0 ≤ r+t := add_nonneg hr ht.1
  have hir : IntervalIntegrable f volume 0 r := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).2
    (hf.mono_set (Ioc_subset_Ioc_right hrT))
  have hirt : IntervalIntegrable f volume 0 (r+t) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hrt₀).2
    (hf.mono_set (Ioc_subset_Ioc_right hrt))
  rw [← intervalIntegral.integral_of_le hrt₀,← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_interval_sub_left hirt hir,← intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_comp_add_left,add_zero]

/-- Re-centre a continuous path after restriction to the restarted interval. -/
def restartIntegralPath {T r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
    (J : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) (T-r),ℝ) :=
  ⟨fun t => J (restartTime hr t) - J ⟨r,hr,hrT⟩,
    (J.continuous.comp (continuous_restartTime hr)).sub continuous_const⟩

/-- Progressive measurability survives deterministic restriction of the time index. -/
theorem IsStronglyProgressive.restartTime
    {Ω : Type*} [MeasurableSpace Ω] {T r : ℝ} (hr : 0 ≤ r)
    {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {U : Icc (0 : ℝ) T → Ω → ℝ} (hU : IsStronglyProgressive ℱ U) :
    IsStronglyProgressive (restartFiltration hr ℱ) (U ∘ LSV.restartTime hr) := by
  intro t
  let s := LSV.restartTime hr t
  let I := Iic t
  let J := Iic s
  let map : I → J := fun x => ⟨LSV.restartTime hr x.val, restartTime_monotone hr x.2⟩
  have hm : Measurable map :=
    ((continuous_restartTime hr).measurable.comp measurable_subtype_coe).subtype_mk
  have H := hU s
  change StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ s)]
    (fun z : I × Ω => U (map z.1).val z.2)
  letI : MeasurableSpace Ω := ℱ s
  exact H.comp_measurable (hm.prodMap measurable_id)

theorem restartFiltration_relativeComplete
    {Ω : Type*} [MeasurableSpace Ω] {T r : ℝ} (hr : 0 ≤ r)
    {μ : Measure Ω}
    {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    (hc : relativeCompletedFiltration μ ℱ = ℱ) :
    relativeCompletedFiltration μ (restartFiltration hr ℱ) = restartFiltration hr ℱ := by
  apply Filtration.ext
  funext t
  exact congrArg (fun ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω) =>
    ℱ (restartTime hr t)) hc

/-- The compensator of a re-centred product is the same bracket density,
translated along with the time index. -/
theorem martingale_restart_mixed_density
    {Ω : Type*} [MeasurableSpace Ω] {T r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    {W Y : Icc (0 : ℝ) T → Ω → ℝ} (hW : Martingale W ℱ μ) (hY : Martingale Y ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hY₂ : ∀ t, MemLp (Y t) 2 μ)
    (θ q : ℝ → Ω → ℝ) (hqm : Measurable (fun z : Ω × ℝ => q z.2 z.1))
    (hθi : Integrable (fun z : Ω × ℝ => θ z.2 z.1) (μ.prod (volume.restrict (Ioc 0 T))))
    (he : ∀ᵐ w ∂μ, ∀ᵐ t ∂volume.restrict (Ioc 0 (T-r)), θ (r+t) w = q t w)
    (hC : Martingale (fun t w => W t w * Y t w-∫ s in Ioc 0 t.val, θ s w) ℱ μ) :
    Martingale (fun t w => restartDisplacement hr hrT W t w*restartDisplacement hr hrT Y t w -
      ∫ s in Ioc 0 t.val, q s w) (restartFiltration hr ℱ) μ := by
  let ℱ' := restartFiltration hr ℱ
  let C := fun (t : Icc (0 : ℝ) (T-r)) w =>
    restartDisplacement hr hrT W t w*restartDisplacement hr hrT Y t w -
      ∫ s in Ioc 0 t.val, q s w
  have hC' := martingale_restart_mixed_compensator hr hrT hW hY hW₂ hY₂ hC
  have hEa (t : Icc (0 : ℝ) (T-r)) :
      (fun w => restartDisplacement hr hrT W t w * restartDisplacement hr hrT Y t w -
        restartDisplacement hr hrT (fun (t : Icc (0 : ℝ) T) w => ∫ s in Ioc 0 t.val, θ s w) t w) =ᵐ[μ] C t := by
    filter_upwards [hθi.prod_right_ae,he] with w hθw hew
    change restartDisplacement hr hrT W t w * restartDisplacement hr hrT Y t w -
      ((∫ s in Ioc 0 (r+t.val), θ s w)-(∫ s in Ioc 0 r, θ s w)) = C t w
    rw [restart_setIntegral_sub hr t.2 _ hθw,
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right t.2.2) hew)]
  have hA := stronglyAdapted_relativeCompleted_of_ae μ ℱ' C (fun t => by
    have ht (U : Icc (0 : ℝ) T → Ω → ℝ) (hU : Martingale U ℱ μ) :
        Measurable (restartDisplacement hr hrT U t) :=
      (((martingale_restartDisplacement hr hrT hU).stronglyAdapted t).mono (ℱ'.le t)).measurable
    exact ((ht W hW).mul (ht Y hY)).sub (hqm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc 0 t.val))).measurable)
    (fun t => (hC'.stronglyAdapted t).aestronglyMeasurable.congr (hEa t))
  rw [restartFiltration_relativeComplete hr hc] at hA
  exact hC'.congr hA hEa

end LSV

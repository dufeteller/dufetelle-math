/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.GlobalLampertiFixingsDensity
import DufetelleMath.MathematicalFinance.VarianceClockFirstScoreBudget
import DufetelleMath.MathematicalFinance.VarianceClockHeightVariation
import Foundations.Probability.PositiveOccupationAverage

/-! Calendar and elapsed-time occupation and noise on fixing cells. -/

open Filter LSV MeasureTheory Set DufetelleMath.Probability
open scoped ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MathematicalFinance

/-- A full fixing cell occupation, computed in the original calendar,
equals its integral in elapsed time. -/
theorem varianceClock_cell_occupation_translate
    {T : ℝ} (hT : 0 ≤ T) (a b : Icc (0 : ℝ) T) (hab : a ≤ b)
    (f : Icc (0 : ℝ) T → ℝ) :
    let shift := varianceClockCellShift a b
    let clamp := projIcc 0 (b.val-a.val) (sub_nonneg.mpr hab)
    (∫ s in Ioc a.val b.val,f (scalarTimeClamp T hT s)) =
      ∫ s in (0 : ℝ)..(b.val-a.val),f (shift (clamp s)) := by
  intro shift clamp
  let t : Icc (0 : ℝ) (b.val-a.val) := ⟨b.val-a.val,sub_nonneg.mpr hab,le_rfl⟩
  have h := varianceClock_cell_prefix_translate hT a b hab f t
  have he : (shift t).val = b.val := by
    change a.val+(b.val-a.val) = b.val
    ring
  change (∫ s in Ioc a.val (min (shift t).val b.val),f (scalarTimeClamp T hT s)) = _ at h
  simpa only [he,min_self] using h

/-- Restricting a centered continuous stochastic path to a fixing cell
does not increase its supremum or its Lᵖ norm. -/
theorem lpNorm_varianceClock_restricted_centered_path_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℝ} {p : ℝ≥0∞}
    (a b : Icc (0 : ℝ) T) (P : Ω → C(Icc (0 : ℝ) T,ℝ)) (hP : Measurable P) :
    let centered := fun w => P w-ContinuousMap.const _ (P w a)
    let restricted := fun w => (centered w).comp (varianceClockCellShift a b)
    MemLp (fun w => ‖centered w‖) p μ →
    MemLp (fun w => ‖restricted w‖) p μ ∧
      lpNorm (fun w => ‖restricted w‖) p μ ≤ lpNorm (fun w => ‖centered w‖) p μ := by
  intro centered restricted hLp
  have hm : Measurable restricted := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((ContinuousMap.measurable_eval (varianceClockCellShift a b t)).comp hP).sub
      ((ContinuousMap.measurable_eval a).comp hP)
  have hNorm w : ‖restricted w‖ ≤ ‖centered w‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg (centered w))).mpr
    intro t
    exact (centered w).norm_coe_le_norm (varianceClockCellShift a b t)
  have hDom w : ‖‖restricted w‖‖ ≤ ‖centered w‖ := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hNorm w
  exact ⟨hLp.mono' hm.norm.aestronglyMeasurable (ae_of_all _ hDom),lpNorm_mono_real hLp hDom⟩

/-- Restoring the reserve loading to the residual of a fixing cell gives
the restriction of the actual shock after centering at the cell start. -/
theorem varianceClock_cell_noise_eq_restricted_centered
    {T : ℝ} (hT : 0 ≤ T) (a b : Icc (0 : ℝ) T) (hab : a ≤ b)
    (k q P residual : C(Icc (0 : ℝ) T,ℝ)) (g : ℝ) :
    let I := Icc (0 : ℝ) T
    let elapsed := b.val-a.val
    let ht : 0 ≤ elapsed := sub_nonneg.mpr hab
    let shift := varianceClockCellShift a b
    let cl := scalarTimeClamp T hT
    let clamp := projIcc 0 elapsed ht
    let A := ∫ s in (0 : ℝ)..elapsed,q (shift (clamp s))
    let A₀ := ∫ s in Ioc a.val b.val,q (cl s)
    let impulse := (Real.sqrt A)⁻¹ • timePrimitiveContinuousMap ht ((q.comp shift)*(k.comp shift))
    (∀ t ∈ Icc a b, P t-P a = residual t+
      g*((∫ s in Ioc a.val (min t.val b.val),k (cl s)*q (cl s))/Real.sqrt A₀)) →
    residual.comp shift+g • impulse = (P-ContinuousMap.const I (P a)).comp shift := by
  intro I elapsed ht shift cl clamp A A₀ impulse hRep
  ext t
  have ht' : shift t ∈ Icc a b := by
    constructor
    · change a.val ≤ a.val+t.val
      linarith [t.property.1]
    · change a.val+t.val ≤ b.val
      linarith [t.property.2]
  have hA : A₀ = A := varianceClock_cell_occupation_translate hT a b hab q
  have hLoad := varianceClock_cell_prefix_translate hT a b hab (fun s => k s*q s) t
  have hR := hRep (shift t) ht'
  change P (shift t)-P a = residual (shift t)+g*
    ((∫ s in Ioc a.val (min (shift t).val b.val),k (cl s)*q (cl s))/Real.sqrt A₀) at hR
  rw [hA,hLoad] at hR
  change residual (shift t)+g*impulse t = P (shift t)-P a
  rw [hR]
  congr 2
  change (Real.sqrt A)⁻¹*(∫ s in (0 : ℝ)..t.val,q (shift (clamp s))*k (shift (clamp s))) = _
  rw [div_eq_mul_inv,mul_comm (Real.sqrt A)⁻¹]
  congr 1
  exact intervalIntegral.integral_congr (fun _ _ => mul_comm _ _)

/-- The actual centered shock restricted to a cell, its calendar norm
on the cell, and its weighted occupation share a global L⁴ budget. -/
theorem varianceClock_cell_physical_direction_size_L4
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 ≤ T) (a b : Icc (0 : ℝ) T) (hab : a ≤ b)
    (k : C(Icc (0 : ℝ) T,ℝ)) (V P : Ω → C(Icc (0 : ℝ) T,ℝ))
    (hV : Measurable V) (hP : Measurable P) (hV₀ : ∀ w t, 0 ≤ V w t)
    {v m M : ℝ} (hv : 0 ≤ v)
    (hMean : ∀ t, Integrable (fun w => V w t) μ ∧ (∫ w,V w t ∂μ) ≤ m)
    (hV₂ : ∀ t, Integrable (fun w => (V w t)^2) μ ∧ (∫ w,(V w t)^2 ∂μ) ≤ v^2) :
    let cl := scalarTimeClamp T hT
    let elapsed := b.val-a.val
    let shift := varianceClockCellShift a b
    let clamp := projIcc 0 elapsed (sub_nonneg.mpr hab)
    let κ := Real.sqrt (∫ s in (0 : ℝ)..T,(k (cl s))^2)
    let centered := fun w => P w-ContinuousMap.const _ (P w a)
    let N := fun w => ‖(centered w).comp shift‖
    let κcell := Real.sqrt (∫ s in (0 : ℝ)..elapsed,(k (shift (clamp s)))^2)
    let A := fun w => ∫ s in (0 : ℝ)..elapsed,(k (shift (clamp s)))^2*V w (shift (clamp s))
    let d := fun w => N w+κcell+Real.sqrt (A w)
    MemLp (fun w => ‖centered w‖) 4 μ →
    lpNorm (fun w => ‖centered w‖) 4 μ ≤ M*κ →
    (∀ w, 0 ≤ d w) ∧ MemLp d 4 μ ∧ lpNorm d 4 μ ≤ (M+1+Real.sqrt v)*κ := by
  intro cl elapsed shift clamp κ centered N κcell A d hPL hSize
  have hTime : 0 ≤ elapsed := sub_nonneg.mpr hab
  let s := fun r => shift (clamp r)
  have hs : Continuous s := shift.continuous.comp continuous_projIcc
  let k' := fun r => k (s r)
  let V' := fun r w => V w (s r)
  have hm : Measurable (Function.uncurry V') :=
    continuous_eval.measurable.comp ((hV.comp measurable_snd).prodMk (hs.measurable.comp measurable_fst))
  have hA₀ w : 0 ≤ A w := intervalIntegral.integral_nonneg_of_forall hTime
    (fun r => mul_nonneg (sq_nonneg _) (hV₀ w (s r)))
  have hCalendar : κcell ≤ κ := by
    apply Real.sqrt_le_sqrt
    rw [← varianceClock_cell_occupation_translate hT a b hab (fun t => (k t)^2),
      ← intervalIntegral.integral_of_le (show a.val ≤ b.val from hab)]
    exact intervalIntegral.integral_mono_interval a.2.1 hab b.2.2
      (ae_of_all _ (fun r => sq_nonneg (k (cl r)))) (((k.continuous.comp cl.continuous).pow 2).intervalIntegrable 0 T)
  obtain ⟨hN,hNL⟩ := lpNorm_varianceClock_restricted_centered_path_le a b P hP hPL
  obtain ⟨hA,hAL⟩ := varianceClock_quadratic_occupation_cell_second_moment
    μ hTime k' (k.continuous.comp hs) V' hm (fun r w => hV₀ w (s r))
    (fun r _ => hMean (s r)) (fun r _ => hV₂ (s r))
  have hAL' : (∫ w,(A w)^2 ∂μ) ≤ v^2*κ^4 :=
    hAL.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hCalendar 4) (sq_nonneg v))
  let d' := fun w => N w+κ+Real.sqrt (A w)
  obtain ⟨hD,hDL⟩ := varianceClock_second_height_envelope_memLp hv (Real.sqrt_nonneg _) hN
    (hNL.trans hSize) (ae_of_all _ hA₀) hA hAL'
  have hd₀ w : 0 ≤ d w := add_nonneg (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hLe w : ‖d w‖ ≤ d' w := by
    rw [Real.norm_of_nonneg (hd₀ w)]
    change N w+κcell+Real.sqrt (A w) ≤ N w+κ+Real.sqrt (A w)
    gcongr
  have hmD : AEStronglyMeasurable d μ :=
    (hN.aestronglyMeasurable.add aestronglyMeasurable_const).add
      (Real.continuous_sqrt.comp_aestronglyMeasurable hA.aestronglyMeasurable)
  exact ⟨hd₀,hD.mono' hmD (ae_of_all _ hLe),(lpNorm_mono_real hD hLe).trans hDL⟩

/-- Uniform positive moments of the continuous factor imply every
finite moment of a cell's accumulated factor and its quadratic norm. -/
theorem varianceClock_cell_occupation_moments_of_uniform_slices
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ} (a b : Icc (0 : ℝ) T) (hab : a < b)
    (V : Ω → C(Icc (0 : ℝ) T,ℝ)) (hm : Measurable V) (hV : ∀ w t, 0 ≤ V w t)
    (hSlice : ∀ r : ℝ, 1 ≤ r → ∃ M : ℝ, ∀ t, Integrable (fun w => (V w t)^r) μ ∧
      (∫ w,(V w t)^r ∂μ) ≤ M) :
    let elapsed := b.val-a.val
    let shift := varianceClockCellShift a b
    let cl := projIcc 0 elapsed (sub_nonneg.mpr hab.le)
    let A := fun w => ∫ s in (0 : ℝ)..elapsed,V w (shift (cl s))
    let Q := fun w => Real.sqrt (∫ s in (0 : ℝ)..elapsed,(V w (shift (cl s)))^2)
    HasAllFiniteMoments μ A ∧ HasAllFiniteMoments μ Q := by
  intro elapsed shift cl A Q
  let X := fun s w => V w (shift (cl s))
  let B := fun w => ∫ s in (0 : ℝ)..elapsed,(X s w)^2
  let σ := volume.restrict (Ioc (0 : ℝ) elapsed)
  have hmX : Measurable (Function.uncurry X) := continuous_eval.measurable.comp
    ((hm.comp measurable_snd).prodMk ((shift.continuous.comp continuous_projIcc).measurable.comp measurable_fst))
  have hPos : ∀ s w, 0 ≤ X s w := fun s w => hV w (shift (cl s))
  have hJoint (F : ℝ → Ω → ℝ) (hM : Measurable (Function.uncurry F)) (h₀ : ∀ s w, 0 ≤ F s w)
      (h : ∃ M, ∀ s, Integrable (F s) μ ∧ (∫ w,F s w ∂μ) ≤ M) :
      Integrable (Function.uncurry F) (σ.prod μ) := by
    obtain ⟨M,hMbound⟩ := h
    refine (integrable_prod_iff hM.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun s => (hMbound s).1),?_⟩
    let av := fun s => ∫ w, ‖F s w‖ ∂μ
    have havm : Measurable av := hM.norm.stronglyMeasurable.integral_prod_right'.measurable
    have : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    refine (integrable_const (μ := σ) (max 0 M)).mono' havm.aestronglyMeasurable (ae_of_all _ (fun s => ?_))
    have ha (s : ℝ) : av s = ∫ w,F s w ∂μ :=
      integral_congr_ae (ae_of_all _ (fun w => Real.norm_of_nonneg (h₀ s w)))
    have hn : 0 ≤ av s := integral_nonneg (fun _ => norm_nonneg _)
    change ‖av s‖ ≤ max 0 M
    rw [Real.norm_of_nonneg hn,ha]
    exact (hMbound s).2.trans (le_max_right _ _)
  have hX₁ : ∃ M, ∀ s, Integrable (X s) μ ∧ (∫ w,X s w ∂μ) ≤ M := by
    obtain ⟨M,hM⟩ := hSlice 1 le_rfl
    exact ⟨M,fun s => by simpa only [X,Real.rpow_one] using hM (shift (cl s))⟩
  have hX₂ : ∃ M, ∀ s, Integrable (fun w => (X s w)^2) μ ∧ (∫ w,(X s w)^2 ∂μ) ≤ M := by
    obtain ⟨M,hM⟩ := hSlice 2 (by norm_num)
    exact ⟨M,fun s => by simpa only [X,Real.rpow_two] using hM (shift (cl s))⟩
  have hSlice' (r : ℝ) (hr : 1 ≤ r) : ∃ M, ∀ᵐ s ∂σ,
      Integrable (fun w => (X s w)^r) μ ∧ (∫ w,(X s w)^r ∂μ) ≤ M := by
    obtain ⟨M,hM⟩ := hSlice r hr
    exact ⟨M,ae_of_all _ (fun s => hM (shift (cl s)))⟩
  have hSlice₂ (r : ℝ) (hr : 1 ≤ r) : ∃ M, ∀ᵐ s ∂σ,
      Integrable (fun w => ((X s w)^2)^r) μ ∧ (∫ w,((X s w)^2)^r ∂μ) ≤ M := by
    obtain ⟨M,hM⟩ := hSlice (2*r) (by linarith)
    refine ⟨M,ae_of_all _ (fun s => ?_)⟩
    have he w : ((X s w)^2)^r = (X s w)^(2*r) := by
      rw [Real.rpow_mul (hPos s w),Real.rpow_two]
    simpa only [he] using hM (shift (cl s))
  have hElapsed : 0 < elapsed := sub_pos.mpr hab
  have hm₂ : Measurable (Function.uncurry (fun s w => (X s w)^2)) := hmX.pow_const 2
  have h₂ := occupation_integral_all_finite_moments μ hElapsed (fun s w => (X s w)^2)
    hm₂ (fun s w => sq_nonneg _) (hJoint _ hm₂ (fun s w => sq_nonneg _) hX₂) hSlice₂
  refine ⟨occupation_integral_all_finite_moments μ hElapsed X hmX hPos (hJoint X hmX hPos hX₁) hSlice',?_⟩
  apply h₂.sqrt_of_nonneg
  exact ae_of_all _ (fun w => intervalIntegral.integral_nonneg_of_forall hElapsed.le (fun _ => sq_nonneg _))

/-- Subtracting a fixed Gaussian reserve contribution is linear in the
calendar direction and in the actual centered cell noise. -/
theorem varianceClock_residual_cell_noise_linear_combination
    {T : ℝ} (hT : 0 ≤ T) (q : C(Icc (0 : ℝ) T,ℝ)) (g : ℝ)
    (k k₁ k₂ J J₁ J₂ r r₁ r₂ : C(Icc (0 : ℝ) T,ℝ)) (c₁ c₂ : ℝ) :
    let I := Icc (0 : ℝ) T
    let A := ∫ s in (0 : ℝ)..T,q (projIcc 0 T hT s)
    let impulse := fun (h : C(I,ℝ)) => (Real.sqrt A)⁻¹ • timePrimitiveContinuousMap hT (q*h)
    k = c₁ • k₁+c₂ • k₂ →
    J = c₁ • J₁+c₂ • J₂ →
    r+g • impulse k = J →
    r₁+g • impulse k₁ = J₁ →
    r₂+g • impulse k₂ = J₂ →
    r = c₁ • r₁+c₂ • r₂ := by
  intro I A impulse hk hJ hr hr₁ hr₂
  let Λ : C(I,ℝ) →L[ℝ] C(I,ℝ) := g • ((Real.sqrt A)⁻¹ •
    (timePrimitiveContinuousMap hT ∘L ContinuousLinearMap.mul ℝ C(I,ℝ) q))
  have hΛ (h : C(I,ℝ)) : Λ h = g • impulse h := rfl
  have hr' : r = J-Λ k := by
    rw [hΛ,← hr,add_sub_cancel_right]
  have hr₁' : r₁ = J₁-Λ k₁ := by
    rw [hΛ,← hr₁,add_sub_cancel_right]
  have hr₂' : r₂ = J₂-Λ k₂ := by
    rw [hΛ,← hr₂,add_sub_cancel_right]
  rw [hr',hr₁',hr₂',hk,hJ,map_add,map_smul,map_smul]
  module

/-- Centering a path at a cell's left end and restricting it to elapsed
cell time preserve linear combinations. -/
theorem varianceClock_restricted_centering_linear_combination
    {T : ℝ} (a b : Icc (0 : ℝ) T) (N₁ N₂ : C(Icc (0 : ℝ) T,ℝ)) (c₁ c₂ : ℝ) :
    let I := Icc (0 : ℝ) T
    let restrict := fun (N : C(I,ℝ)) => (N-ContinuousMap.const I (N a)).comp (varianceClockCellShift a b)
    restrict (c₁ • N₁+c₂ • N₂) = c₁ • restrict N₁+c₂ • restrict N₂ := by
  intro I restrict
  ext t
  simp only [restrict,ContinuousMap.comp_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.const_apply,ContinuousMap.smul_apply,smul_eq_mul]
  ring

end DufetelleMath.MathematicalFinance

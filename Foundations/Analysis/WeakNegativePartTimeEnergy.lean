import Foundations.Analysis.NegativePartEnergyDerivative
import Foundations.Analysis.FixedPivotEmbedding
import Foundations.Analysis.TimeEnergyDifferenceQuotients
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Convex energy testing for a negative part along a weak time primitive. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.Analysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

local notation "H" => (Lp ℝ 2 μ : Type _)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "τ" T => volume.restrict (Ioc (0 : ℝ) T)

private theorem negativePartEnergy_sub_le (x y : H) :
    negativePartEnergy x-negativePartEnergy y ≤ -inner ℝ (x-y) (Lp.negPart x) := by
  have h := (negativePartEnergy_remainder x (y-x)).1
  rw [add_sub_cancel,inner_sub_right] at h
  rw [inner_sub_left,real_inner_comm (Lp.negPart x) x,real_inner_comm (Lp.negPart x) y]
  linarith

/-- On an interior time interval the upper increment of the negative-part
energy is bounded by the weak time derivative paired with the negative part. -/
theorem negativePartEnergy_increment_le_of_weakPrimitive_interior
    {T a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T) (S : V →L[ℝ] H) (u₀ : V)
    (u : Lp V 2 (volume : Measure ℝ)) (tr : ℝ → H) (htrC : Continuous tr)
    {w : ℝ → Y} (hw : MemLp w 2 volume) (mw : StronglyMeasurable w)
    {v : ℝ → V} (hv : MemLp v 2 volume)
    (hp : ∀ᵐ t ∂τ T, hilbertPivotMass S (u t-u₀) = ∫ s in 0..t, w s)
    (htr : ∀ᵐ t ∂τ T, tr t = S (u t))
    (hneg : ∀ᵐ t ∂τ T, S (v t) = Lp.negPart (tr t)) :
    negativePartEnergy (tr b)-negativePartEnergy (tr a) ≤ ∫ t in Ioc a b, -(w t (v t)) := by
  let E (t : ℝ) := negativePartEnergy (tr t)
  have cE : Continuous E :=
    ((Lp.continuous_negPart.comp htrC).norm.pow 2).div_const 2
  let B : V →L[ℝ] Y →L[ℝ] ℝ := -(ContinuousLinearMap.apply ℝ ℝ)
  let m := (Ioc a b).indicator v
  have hm : MemLp m 2 volume := hv.indicator measurableSet_Ioc
  let e := hm.toLp m
  have he : e =ᵐ[volume] m := hm.coeFn_toLp
  have iW (x y : ℝ) : IntervalIntegrable w volume x y :=
    ⟨(hw.mono_measure Measure.restrict_le_self).integrable (by norm_num),
      (hw.mono_measure Measure.restrict_le_self).integrable (by norm_num)⟩
  let A (h t : ℝ) := ∫ r in 0..h, w (t-r)
  have eval (F : ℝ → Y) : (∫ t, B (e t) (F t)) = ∫ t in Ioc a b, -(F t (v t)) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [he] with t ht
    change e t = m t at ht
    rw [ht]
    by_cases h : t ∈ Ioc a b
    · rw [show m t = v t from indicator_of_mem h v,indicator_of_mem h]
      rfl
    · simp [m,B,h]
  have lA := tendsto_integral_backward_average_pairing_varying B (fun _ => e)
    continuousAt_const hw mw
  have lA' : Tendsto (fun h => h⁻¹*(∫ t in Ioc a b, -(A h t (v t))))
      (𝓝[>] 0) (𝓝 (∫ t in Ioc a b, -(w t (v t)))) := by
    rw [eval w] at lA
    exact lA.congr fun h => by rw [eval (A h)]
  have lE := tendsto_integral_backward_difference_of_continuous E cE a b
  apply le_of_tendsto_of_tendsto lE lA'
  have sh : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < a :=
    Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioi 0)
      (nhdsWithin_le_nhds (gt_mem_nhds ha))
  filter_upwards [sh] with h hh
  let J := hilbertPivotMass S
  let shift (t : ℝ) := t-h
  let σ := volume.restrict (Ioc a b)
  have mp : MeasurePreserving shift volume volume := measurePreserving_sub_right volume h
  have hsub := timePrimitive_backward_sub_ae J hh.1.le hh.2.le hb.le (fun t => u t-u₀) w iW hp
  have hd : ∀ᵐ t ∂σ, J (u t-u (t-h)) = A h t := hsub.mono fun t ht => by
    simpa only [sub_sub_sub_cancel_right] using ht
  have hR : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc 0 T → tr t = S (u t) :=
    (ae_restrict_iff' measurableSet_Ioc).mp htr
  have hN : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc 0 T → S (v t) = Lp.negPart (tr t) :=
    (ae_restrict_iff' measurableSet_Ioc).mp hneg
  have hx : ∀ᵐ t ∂σ, -(A h t (v t)) =
      -inner ℝ (tr t-tr (t-h)) (Lp.negPart (tr t)) := by
    have hD := (ae_restrict_iff' measurableSet_Ioc).mp hd
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hD,hR,mp.quasiMeasurePreserving.ae hR,hN] with t ht hc hprev hn ht'
    have hcur : t ∈ Ioc 0 T := ⟨hh.1.trans (hh.2.trans ht'.1),ht'.2.trans hb.le⟩
    have hbefore : shift t ∈ Ioc 0 T := ⟨sub_pos.mpr (hh.2.trans ht'.1),
      (sub_le_self t hh.1.le).trans (ht'.2.trans hb.le)⟩
    have hdt : J (u t-u (t-h)) = A h t := ht ht'
    rw [← hdt,hilbertPivotMass_apply,map_sub,← hc hcur,← hprev hbefore,hn hcur]
  have cDiff : Continuous (fun t : ℝ => E t-E (t-h)) :=
    cE.sub (cE.comp' (by fun_prop))
  have cBound : Continuous (fun t : ℝ => -inner ℝ (tr t-tr (t-h)) (Lp.negPart (tr t))) :=
    ((htrC.sub (htrC.comp' (by fun_prop))).inner (Lp.continuous_negPart.comp htrC)).neg
  have iE : Integrable (fun t => E t-E (t-h)) σ := cDiff.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have iA : Integrable (fun t => -(A h t (v t))) σ :=
    (cBound.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr (hx.mono fun _ ht => ht.symm)
  have hcmp : ∀ᵐ t ∂σ, E t-E (t-h) ≤ -(A h t (v t)) :=
    hx.mono fun t ht => ht.symm ▸ negativePartEnergy_sub_le (tr t) (tr (t-h))
  rw [intervalIntegral.integral_of_le hab]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae iE iA hcmp) (inv_nonneg.mpr hh.1.le)

/-- The upper increment bound extends to the closed time interval. -/
theorem negativePartEnergy_increment_le_of_weakPrimitive
    {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H) (u₀ : V)
    (u : Lp V 2 (volume : Measure ℝ)) (tr : ℝ → H) (htrC : Continuous tr)
    {w : ℝ → Y} (hw : MemLp w 2 volume) (mw : StronglyMeasurable w)
    {v : ℝ → V} (hv : MemLp v 2 volume)
    (hp : ∀ᵐ t ∂τ T, hilbertPivotMass S (u t-u₀) = ∫ s in 0..t, w s)
    (htr : ∀ᵐ t ∂τ T, tr t = S (u t))
    (hneg : ∀ᵐ t ∂τ T, S (v t) = Lp.negPart (tr t))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    negativePartEnergy (tr t)-negativePartEnergy (tr 0) ≤ ∫ s in Ioc 0 t, -(w s (v s)) := by
  obtain rfl | hTpos := hT.eq_or_lt
  · have e : t = 0 := le_antisymm ht.2 ht.1
    simp [e]
  let R (t : ℝ) := -(w t (v t))
  have iR : Integrable R volume := by
    let B : V →L[ℝ] Y →L[ℝ] ℝ := -(ContinuousLinearMap.apply ℝ ℝ)
    exact memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 hv hw)
  let Φ (t : ℝ) := negativePartEnergy (tr t)-(∫ s in 0..t, R s)
  have cE : Continuous (fun t => negativePartEnergy (tr t)) :=
    ((Lp.continuous_negPart.comp htrC).norm.pow 2).div_const 2
  have cP : ContinuousOn (fun t => ∫ s in 0..t, R s) (Icc 0 T) := by
    have iRT : IntervalIntegrable R volume 0 T := iR.intervalIntegrable
    simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval' iRT
      (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 T)
  have cΦ : ContinuousOn Φ (Icc 0 T) := cE.continuousOn.sub cP
  have hΦ {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T) : Φ b ≤ Φ a := by
    have d := negativePartEnergy_increment_le_of_weakPrimitive_interior ha hab hb S u₀ u tr htrC hw mw hv hp htr hneg
    have e : (∫ s in 0..b, R s)-(∫ s in 0..a, R s) = ∫ s in Ioc a b, R s := by
      rw [intervalIntegral.integral_interval_sub_left (iR.intervalIntegrable) (iR.intervalIntegrable),
        intervalIntegral.integral_of_le hab]
    change negativePartEnergy (tr b)-negativePartEnergy (tr a) ≤ _ at d
    unfold Φ
    linarith only [e,d]
  have h0 (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) T) : Φ b ≤ Φ 0 := by
    have hmem : (0 : ℝ) ∈ closure (Ioo 0 b) := by
      rw [closure_Ioo hb.1.ne]
      exact left_mem_Icc.mpr hb.1.le
    have c0 : ContinuousWithinAt Φ (Ioo 0 b) 0 :=
      (cΦ 0 (left_mem_Icc.mpr hT)).mono (fun a ha => ⟨ha.1.le,ha.2.le.trans hb.2.le⟩)
    exact ContinuousWithinAt.closure_le hmem continuousWithinAt_const c0
      (fun a ha => hΦ ha.1 ha.2.le hb.2)
  have hmem : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo hTpos.ne]
  have hf := ContinuousWithinAt.closure_le hmem ((cΦ t ht).mono Ioo_subset_Icc_self)
    (continuousWithinAt_const (b := Φ 0)) h0
  unfold Φ at hf
  rw [intervalIntegral.integral_same,sub_zero,intervalIntegral.integral_of_le ht.1] at hf
  change negativePartEnergy (tr t)-negativePartEnergy (tr 0) ≤ ∫ s in Ioc 0 t, R s
  linarith only [hf]

end DufetelleMath.Analysis

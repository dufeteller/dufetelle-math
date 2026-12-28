/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeEnergyAveraging

/-! One-sided difference quotients for integrated time energies and Bochner pairings. -/

open Filter MeasureTheory Set intervalIntegral
open scoped Topology NNReal

namespace DufetelleMath.Analysis

/-- An average over a shrinking right interval converges to the joint
limit, even when the integrand varies with the interval length. -/
theorem tendsto_rightAverage_of_continuousAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (v : ℝ × ℝ → F) (cv : ContinuousAt v (0,0))
    (iv : ∀ h > 0, IntervalIntegrable (fun r => v (h,r)) volume 0 h) :
    Tendsto (fun h : ℝ => h⁻¹ • (∫ r in 0..h, v (h,r))) (𝓝[>] 0) (𝓝 (v (0,0))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp cv (ε / 2) (by linarith)
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < δ := by
    refine Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioi 0) (nhdsWithin_le_nhds ?_)
    exact gt_mem_nhds hδ
  filter_upwards [he] with h hh
  have hh₀ : 0 < h := hh.1
  have hsmall : ∀ r ∈ uIcc 0 h, ‖v (h,r) - v (0,0)‖ ≤ ε / 2 := by
    intro r hr
    rw [uIcc_of_le hh₀.le] at hr
    apply le_of_lt
    rw [← dist_eq_norm]
    apply hc
    rw [Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs, abs_of_nonneg hh₀.le, abs_of_nonneg hr.1]
    exact max_lt hh.2 (hr.2.trans_lt hh.2)
  have hI : ‖∫ r in 0..h, v (h,r) - v (0,0)‖ ≤ ε / 2 * h := by
    have H := norm_integral_le_of_norm_le_const
      (f := fun r => v (h,r) - v (0,0)) (a := 0) (b := h) (C := ε / 2)
    rw [uIoc_of_le hh₀.le] at H
    simpa only [sub_zero, abs_of_pos hh₀] using H (fun r hr => hsmall r (by rw [uIcc_of_le hh₀.le]; exact Ioc_subset_Icc_self hr))
  rw [dist_eq_norm, ← show h⁻¹ • (∫ r in 0..h, v (0,0)) = v (0,0) by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hh₀.ne', one_smul],
    ← smul_sub, ← intervalIntegral.integral_sub (iv h hh₀) (continuous_const.intervalIntegrable _ _),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hh₀.le)]
  calc
    _ ≤ h⁻¹ * (ε / 2 * h) := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hh₀.le)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- The integrated backward difference quotient of a continuous energy
converges to its endpoint increment. No derivative of the energy is
required for this limit. -/
theorem tendsto_integral_backward_difference_of_continuous (E : ℝ → ℝ) (cE : Continuous E)
    (a b : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ t in a..b, E t - E (t-h))
      (𝓝[>] 0) (𝓝 (E b - E a)) := by
  have limit (x : ℝ) :
      Tendsto (fun h : ℝ => h⁻¹ * ∫ r in 0..h, E (x-r)) (𝓝[>] 0) (𝓝 (E x)) := by
    let V (p : ℝ × ℝ) := E (x-p.2)
    have cV : Continuous V := cE.comp (continuous_const.sub continuous_snd)
    have iv (h : ℝ) (_ : 0 < h) : IntervalIntegrable (fun r => V (h,r)) volume 0 h :=
      (cE.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    simpa [V, smul_eq_mul] using tendsto_rightAverage_of_continuousAt V cV.continuousAt iv
  refine ((limit b).sub (limit a)).congr ?_
  intro h
  have e (x y : ℝ) : (∫ t in x..y, E t) = (∫ t in 0..y, E t) - ∫ t in 0..x, E t :=
    (intervalIntegral.integral_interval_sub_left (cE.intervalIntegrable 0 y) (cE.intervalIntegrable 0 x)).symm
  have ci : Continuous (fun t => E (t-h)) := cE.comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_comp_sub_left (f := E) b, intervalIntegral.integral_comp_sub_left (f := E) a,
    sub_zero, sub_zero, intervalIntegral.integral_sub (cE.intervalIntegrable a b) (ci.intervalIntegrable a b),
    intervalIntegral.integral_comp_sub_right (f := E) h]
  rw [e (b-h) b, e (a-h) a, e a b, e (a-h) (b-h)]
  ring

section Pairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def subtractShift (r : ℝ) : C(ℝ, ℝ) := ⟨fun t => t-r, by fun_prop⟩

private theorem continuous_subtractShift : Continuous subtractShift := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × ℝ => p.2-p.1)
  fun_prop

private theorem preserving_subtractShift (r : ℝ) : MeasurePreserving (subtractShift r) volume volume :=
  measurePreserving_sub_right volume r

private noncomputable def shiftLp (u : Lp F 2 (volume : Measure ℝ)) (r : ℝ) :
    Lp F 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreserving (subtractShift r) (preserving_subtractShift r) u

omit [NormedSpace ℝ F] in
private theorem continuous_shiftLp (u : Lp F 2 (volume : Measure ℝ)) : Continuous (shiftLp u) :=
  continuous_const.compMeasurePreservingLp continuous_subtractShift preserving_subtractShift (by norm_num)

private theorem eq_lpPairing_shiftLp (B : E →L[ℝ] F →L[ℝ] ℝ)
    (u : Lp E 2 (volume : Measure ℝ)) {w : ℝ → F} (hw : MemLp w 2 volume) (r : ℝ) :
    B.lpPairing volume 2 2 u (shiftLp (hw.toLp w) r) = ∫ t : ℝ, B (u t) (w (t-r)) := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine MeasureTheory.integral_congr_ae ?_
  have mp := preserving_subtractShift r
  filter_upwards [Lp.coeFn_compMeasurePreserving (hw.toLp w) mp,
    mp.quasiMeasurePreserving.ae_eq_comp hw.coeFn_toLp] with t hs hw
  change shiftLp (‹MemLp w 2 volume›.toLp w) r t = (‹MemLp w 2 volume›.toLp w) (t-r) at hs
  change (‹MemLp w 2 volume›.toLp w) (t-r) = w (t-r) at hw
  rw [hs, hw]

private theorem continuous_corr (B : E →L[ℝ] F →L[ℝ] ℝ)
    {u : ℝ → E} {w : ℝ → F} (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) :
    Continuous (fun r : ℝ => ∫ t : ℝ, B (u t) (w (t-r))) := by
  have eq (r : ℝ) : B.lpPairing volume 2 2 (hu.toLp u) (shiftLp (hw.toLp w) r) =
      ∫ t : ℝ, B (u t) (w (t-r)) := by
    rw [eq_lpPairing_shiftLp B _ hw]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with t ht
    rw [ht]
  simp_rw [← eq]
  exact (B.lpPairing volume 2 2 (hu.toLp u)).continuous.comp (continuous_shiftLp (hw.toLp w))

private theorem integral_backward_pairing_eq [CompleteSpace F] (B : E →L[ℝ] F →L[ℝ] ℝ)
    {u : ℝ → E} {w : ℝ → F} (hu : MemLp u 2 volume) (hw : MemLp w 2 volume)
    (mu : StronglyMeasurable u) (mw : StronglyMeasurable w) {h : ℝ} (hpos : 0 < h) :
    (∫ t : ℝ, B (u t) (∫ r in 0..h, w (t-r))) =
      ∫ r in 0..h, ∫ t : ℝ, B (u t) (w (t-r)) := by
  let V (r : ℝ) := ∫ t : ℝ, B (u t) (w (t-r))
  let μ := volume.restrict (Ioc 0 h)
  let f (z : ℝ × ℝ) := B (u z.2) (w (z.2 - z.1))
  have fmeas : AEStronglyMeasurable f (μ.prod volume) :=
    (B.continuous₂.comp_stronglyMeasurable
      ((mu.comp_measurable measurable_snd).prodMk
        (mw.comp_measurable (measurable_snd.sub measurable_fst)))).aestronglyMeasurable
  have hslice (r : ℝ) : Integrable (fun t => f (r, t)) volume := by
    exact memLp_one_iff_integrable.mp
      (B.memLp_of_bilin 1 hu (hw.comp_measurePreserving (measurePreserving_sub_right volume r)))
  have cNorm : Continuous (fun r : ℝ => ∫ t : ℝ, ‖u t‖ * ‖w (t - r)‖) :=
    continuous_corr (ContinuousLinearMap.mul ℝ ℝ) hu.norm hw.norm
  have intNorm : Integrable (fun r : ℝ => ∫ t : ℝ, ‖B‖ * (‖u t‖ * ‖w (t - r)‖)) μ := by
    simp_rw [MeasureTheory.integral_const_mul]
    exact (continuous_const.mul cNorm).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have intF : Integrable f (μ.prod volume) := by
    refine (integrable_prod_iff fmeas).2 ⟨ae_of_all _ hslice, ?_⟩
    refine intNorm.mono' fmeas.norm.integral_prod_right' ?_
    exact ae_of_all _ fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      apply integral_mono (hslice r).norm
        ((hu.norm.integrable_mul (hw.norm.comp_measurePreserving
          (measurePreserving_sub_right volume r))).const_mul ‖B‖)
      intro t
      exact (B.le_opNorm₂ (u t) (w (t - r))).trans_eq (mul_assoc _ _ _)
  rw [intervalIntegral.integral_of_le hpos.le]
  calc
    _ = ∫ t : ℝ, ∫ r, f (r, t) ∂μ := by
      apply MeasureTheory.integral_congr_ae
      exact ae_of_all _ fun t => by
        change B (u t) (∫ r in 0..h, w (t - r)) = ∫ r, B (u t) (w (t - r)) ∂μ
        rw [← intervalIntegral.integral_of_le hpos.le,
          intervalIntegral.integral_comp_sub_left (f := w) t,
          intervalIntegral.integral_comp_sub_left (f := fun s => B (u t) (w s)) t, sub_zero]
        have wi : IntervalIntegrable w volume (t - h) t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_le_self t hpos.le)).mpr
            ((hw.mono_measure Measure.restrict_le_self).integrable (by norm_num))
        exact ((B (u t)).intervalIntegral_comp_comm wi).symm
    _ = ∫ r, V r ∂μ := by
      change (∫ t : ℝ, ∫ r, f (r, t) ∂μ ∂(volume : Measure ℝ)) = ∫ r, ∫ t : ℝ, f (r, t) ∂(volume : Measure ℝ) ∂μ
      exact (integral_integral_swap (f := fun r t => f (r, t)) intF).symm

set_option maxHeartbeats 850000 in
/-- The averaged time-derivative pairing is stable when the other field
also varies continuously in the Bochner `L²` norm. -/
theorem tendsto_integral_backward_average_pairing_varying [CompleteSpace F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) (u : ℝ → Lp E 2 (volume : Measure ℝ)) (cu : ContinuousAt u 0)
    {w : ℝ → F} (hw : MemLp w 2 volume) (mw : StronglyMeasurable w) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ t : ℝ, B (u h t) (∫ r in 0..h, w (t-r)))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, B (u 0 t) (w t))) := by
  let P := B.lpPairing (volume : Measure ℝ) 2 2
  let W := shiftLp (hw.toLp w)
  let V (p : ℝ × ℝ) := P (u p.1) (W p.2)
  have cW : Continuous W := continuous_shiftLp (hw.toLp w)
  have cFst : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (0,0) := continuous_fst.continuousAt
  have cSnd : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (0,0) := continuous_snd.continuousAt
  have cU₁ : ContinuousAt (fun p : ℝ × ℝ => u p.1) (0,0) := by
    change Tendsto (u ∘ (Prod.fst : ℝ × ℝ → ℝ)) (𝓝 (0,0)) (𝓝 (u 0))
    exact cu.tendsto.comp cFst.tendsto
  have cW₂ : ContinuousAt (fun p : ℝ × ℝ => W p.2) (0,0) := by
    change Tendsto (W ∘ (Prod.snd : ℝ × ℝ → ℝ)) (𝓝 (0,0)) (𝓝 (W 0))
    exact cW.continuousAt.tendsto.comp cSnd.tendsto
  let Q := fun p : Lp E 2 (volume : Measure ℝ) × Lp F 2 (volume : Measure ℝ) => P p.1 p.2
  have cQ : Continuous Q := P.continuous₂
  let Ψ := fun p : ℝ × ℝ => (u p.1, W p.2)
  have cPair : ContinuousAt Ψ (0,0) := cU₁.prodMk cW₂
  have cV : ContinuousAt V (0,0) := by
    change Tendsto (Q ∘ Ψ) (𝓝 (0,0)) (𝓝 (Q (Ψ (0,0))))
    exact cQ.continuousAt.tendsto.comp cPair.tendsto
  have iv (h : ℝ) (_ : 0 < h) : IntervalIntegrable (fun r => V (h,r)) volume 0 h :=
    ((P (u h)).continuous.comp cW).intervalIntegrable _ _
  have hlim := tendsto_rightAverage_of_continuousAt V cV iv
  have atZero : V (0,0) = ∫ t : ℝ, B (u 0 t) (w t) := by
    change P (u 0) (W 0) = _
    simp only [P, W, eq_lpPairing_shiftLp, sub_zero]
  rw [atZero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  let g := (Lp.aestronglyMeasurable (u h)).mk (u h)
  have eg : (u h : ℝ → E) =ᵐ[volume] g := (Lp.aestronglyMeasurable (u h)).ae_eq_mk
  have hg : MemLp g 2 volume := (Lp.memLp (u h)).ae_eq eg
  have mg : StronglyMeasurable g := (Lp.aestronglyMeasurable (u h)).stronglyMeasurable_mk
  simp only [smul_eq_mul]
  congr 1
  calc
    _ = ∫ r in 0..h, ∫ t : ℝ, B (g t) (w (t-r)) := by
      apply intervalIntegral.integral_congr
      intro r _
      change V (h,r) = ∫ t : ℝ, B (g t) (w (t-r))
      rw [show V (h,r) = _ from eq_lpPairing_shiftLp B (u h) hw r]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [eg] with t ht
      rw [ht]
    _ = ∫ t : ℝ, B (g t) (∫ r in 0..h, w (t-r)) :=
      (integral_backward_pairing_eq B hg hw mg mw hp).symm
    _ = ∫ t : ℝ, B (u h t) (∫ r in 0..h, w (t-r)) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [eg] with t ht
      rw [ht]

set_option maxHeartbeats 850000 in
/-- The state increment in a weighted energy identity is paired with
the backward average of the derivative. Its two state terms converge
to twice the instantaneous pairing under an essentially bounded
measurable family of forms. -/
theorem tendsto_integral_backward_average_pairing_polarized [CompleteSpace F]
    (A : ℝ → E →L[ℝ] F →L[ℝ] ℝ) (mA : AEStronglyMeasurable A volume)
    (C : ℝ≥0) (hA : ∀ᵐ t ∂volume, ‖A t‖ ≤ C)
    (u : Lp E 2 (volume : Measure ℝ)) {w : ℝ → F} (hw : MemLp w 2 volume)
    (mw : StronglyMeasurable w) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ t : ℝ, A t (u t + u (t-h)) (∫ r in 0..h, w (t-r)))
      (𝓝[>] 0) (𝓝 (2 * ∫ t : ℝ, A t (u t) (w t))) := by
  let L : Lp E 2 (volume : Measure ℝ) →L[ℝ] Lp (F →L[ℝ] ℝ) 2 (volume : Measure ℝ) :=
    lpOperatorFamily A mA C hA
  let V (h : ℝ) := L (u + shiftLp u h)
  let B : (F →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ).flip
  have cV : Continuous V := L.continuous.comp (continuous_const.add (continuous_shiftLp u))
  have eval (h : ℝ) : V h =ᵐ[volume] fun t => A t (u t + u (t-h)) := by
    have eShift := Lp.coeFn_compMeasurePreserving u (preserving_subtractShift h)
    filter_upwards [lpOperatorFamily_coe A mA C hA (u + shiftLp u h),
      Lp.coeFn_add u (shiftLp u h), eShift] with t h₁ h₂ h₃
    change V h t = A t ((u + shiftLp u h : Lp E 2 volume) t) at h₁
    change (shiftLp u h) t = u (t-h) at h₃
    rw [h₁, h₂, Pi.add_apply, h₃]
  have hlim := tendsto_integral_backward_average_pairing_varying B V cV.continuousAt hw mw
  have ezero : (∫ t : ℝ, B (V 0 t) (w t)) = 2 * ∫ t : ℝ, A t (u t) (w t) := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [eval 0] with t ht
    rw [ht, sub_zero, map_add]
    change (A t (u t) + A t (u t)) (w t) = _
    rw [add_apply, two_mul]
  rw [ezero] at hlim
  refine hlim.congr fun h => ?_
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [eval h] with t ht
  rw [ht]
  rfl

/-- A weak time primitive turns a backward state increment into the
integral of its derivative on that step. The relation is almost
everywhere on any subinterval where both times belong to the graph. -/
theorem timePrimitive_backward_sub_ae [CompleteSpace F] (J : E →L[ℝ] F)
    {T a b h : ℝ} (hh : 0 ≤ h) (ha : h ≤ a) (hb : b ≤ T)
    (u : ℝ → E) (w : ℝ → F)
    (iw : ∀ a b, IntervalIntegrable w volume a b)
    (hp : ∀ᵐ t ∂volume.restrict (Ioc 0 T), J (u t) = ∫ r in 0..t, w r) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      J (u t - u (t-h)) = ∫ r in 0..h, w (t-r) := by
  let shift (t : ℝ) := t-h
  have mp : MeasurePreserving shift volume volume := measurePreserving_sub_right volume h
  have H : ∀ᵐ t ∂volume, t ∈ Ioc 0 T → J (u t) = ∫ r in 0..t, w r :=
    (ae_restrict_iff' measurableSet_Ioc).mp hp
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [H, mp.quasiMeasurePreserving.ae H] with t ht htₕ hab
  have hcur : t ∈ Ioc 0 T := ⟨hh.trans_lt (ha.trans_lt hab.1), hab.2.trans hb⟩
  have hprev : shift t ∈ Ioc 0 T := ⟨sub_pos.mpr (ha.trans_lt hab.1),
    (sub_le_self t hh).trans (hab.2.trans hb)⟩
  change J (u t - u (shift t)) = _
  rw [map_sub, ht hcur, htₕ hprev, intervalIntegral.integral_comp_sub_left (f := w) t, sub_zero]
  dsimp only [shift]
  rw [← intervalIntegral.integral_add_adjacent_intervals (iw 0 (t-h)) (iw (t-h) t)]
  abel

end Pairing

/-- An interior integral identity for a continuous energy extends to the
entire interval when its rate is integrable. -/
theorem eq_integral_of_eq_increment_interior {T : ℝ} (hT : 0 ≤ T)
    (E r : ℝ → ℝ) (cE : ContinuousOn E (Icc 0 T)) (ir : IntervalIntegrable r volume 0 T)
    (he : ∀ a b, 0 < a → a ≤ b → b < T → E b - E a = ∫ t in a..b, r t)
    (t : ℝ) (ht : t ∈ Icc 0 T) : E t - E 0 = ∫ x in 0..t, r x := by
  obtain rfl | hTpos := hT.eq_or_lt
  · have h : t = 0 := le_antisymm ht.2 ht.1
    simp [h]
  let P (x : ℝ) := ∫ t in 0..x, r t
  let G (x : ℝ) := E x - P x
  have cP : ContinuousOn P (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using continuousOn_primitive_interval' ir left_mem_uIcc
  have cG : ContinuousOn G (Icc 0 T) := cE.sub cP
  have iR (x : ℝ) (hx : x ∈ Icc 0 T) : IntervalIntegrable r volume 0 x :=
    ir.mono_set (by simpa only [uIcc_of_le hx.1, uIcc_of_le hT] using Icc_subset_Icc_right hx.2)
  have hc : T / 2 ∈ Ioo (0 : ℝ) T := ⟨by linarith, by linarith⟩
  have eqInt (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
      P b - P a = ∫ x in a..b, r x := integral_interval_sub_left (iR b hb) (iR a ha)
  have hG : EqOn G (fun _ => G (T/2)) (Ioo 0 T) := by
    intro x hx
    by_cases h : x ≤ T/2
    · have h₁ := he x (T/2) hx.1 h hc.2
      have h₂ := eqInt x (T/2) (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hc)
      change E x - P x = E (T/2) - P (T/2)
      linarith only [h₁, h₂]
    · have h₁ := he (T/2) x hc.1 (le_of_not_ge h) hx.2
      have h₂ := eqInt (T/2) x (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hx)
      change E x - P x = E (T/2) - P (T/2)
      linarith only [h₁, h₂]
  have hAll := hG.of_subset_closure cG continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hTpos.ne])
  have eq := (hAll ht).trans (hAll (left_mem_Icc.mpr hT)).symm
  change E t - P t = E 0 - P 0 at eq
  have h0 : P 0 = 0 := intervalIntegral.integral_same
  linarith only [eq,h0]

end DufetelleMath.Analysis

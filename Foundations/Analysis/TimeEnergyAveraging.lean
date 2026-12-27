/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimePrimitiveLp
import Foundations.Analysis.LpOperatorFamily
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Backward time averages in pairings of square-integrable Bochner fields. -/

open Filter MeasureTheory Set
open scoped Topology NNReal InnerProductSpace

namespace DufetelleMath.Analysis

noncomputable section

/-- A pointwise upper bound on the derivative relative to the weight bounds
its growth between any two times in the physical interval. -/
theorem weight_le_exp_mul_of_hasDerivAt_le {a b k : ℝ} {w dw : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt w (dw t) t)
    (hbound : ∀ t ∈ Icc a b, dw t ≤ k * w t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    w t ≤ Real.exp (k * (t - s)) * w s := by
  let W (x : ℝ) := Real.exp (-k * x) * w x
  have der (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt W (Real.exp (-k * x) * (dw x - k * w x)) x := by
    have lin : HasDerivAt (fun y : ℝ => -k * y) (-k) x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (-k)
    have dex : HasDerivAt (fun y : ℝ => Real.exp (-k * y)) (Real.exp (-k * x) * -k) x :=
      (Real.hasDerivAt_exp (-k * x)).comp x lin
    convert dex.mul (hd x hx) using 1
    ring
  have cont : ContinuousOn W (Icc a b) := fun x hx => (der x hx).continuousAt.continuousWithinAt
  have anti : AntitoneOn W (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) cont
      (fun x hx => (der x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        (sub_nonpos.mpr (hbound x (interior_subset hx))))
  have scaled := mul_le_mul_of_nonneg_left (anti hs ht hst) (Real.exp_nonneg (k * t))
  change Real.exp (k * t) * (Real.exp (-k * t) * w t) ≤
    Real.exp (k * t) * (Real.exp (-k * s) * w s) at scaled
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
    show k * t + -k * t = 0 by ring, show k * t + -k * s = k * (t - s) by ring,
    Real.exp_zero, one_mul] at scaled
  exact scaled

/-- Constant extension of the physical weight beyond the two time endpoints
preserves the growth bound. An additional exponential discount therefore
gives the decay required in the zero-trace weighted energy estimate. -/
theorem exp_clamped_weight_le {T k b₀ : ℝ} (hT : 0 ≤ T) (hb₀ : 0 ≤ b₀) {w dw : ℝ → ℝ}
    (hd : ∀ s ∈ Icc 0 T, HasDerivAt w (dw s) s)
    (hbound : ∀ s ∈ Icc 0 T, dw s ≤ b₀ * w s)
    (hpos : ∀ s ∈ Icc 0 T, 0 ≤ w s) (t h : ℝ) (hh : 0 ≤ h) :
    let clip (s : ℝ) := max 0 (min s T)
    Real.exp (-(k + b₀) * t) * w (clip t) ≤
      Real.exp (-k * h) * (Real.exp (-(k + b₀) * (t - h)) * w (clip (t - h))) := by
  intro clip
  have inside (s : ℝ) : clip s ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have mon : clip (t - h) ≤ clip t :=
    max_le_max le_rfl (min_le_min (sub_le_self t hh) le_rfl)
  have lips : LipschitzWith 1 clip := (LipschitzWith.id.min_const T).const_max 0
  have elapsed : clip t - clip (t - h) ≤ h := by
    have d := lips.dist_le_mul t (t - h)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr mon), Real.dist_eq, show t - (t - h) = h by ring,
      abs_of_nonneg hh, NNReal.coe_one, one_mul] at d
    exact d
  have growth := weight_le_exp_mul_of_hasDerivAt_le hd hbound (inside _) (inside _) mon
  have time : w (clip t) ≤ Real.exp (b₀ * h) * w (clip (t - h)) :=
    growth.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left elapsed hb₀))
      (hpos _ (inside _)))
  calc
    _ ≤ Real.exp (-(k + b₀) * t) * (Real.exp (b₀ * h) * w (clip (t - h))) :=
      mul_le_mul_of_nonneg_left time (Real.exp_nonneg _)
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem continuous_integral_sub_time (B : E →L[ℝ] F →L[ℝ] ℝ)
    {u : ℝ → E} {w : ℝ → F} (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) :
    Continuous (fun r : ℝ => ∫ t : ℝ, B (u t) (w (t - r))) := by
  let shift (r : ℝ) : C(ℝ, ℝ) := ⟨fun t => t - r, by fun_prop⟩
  have cShift : Continuous shift := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × ℝ => p.2 - p.1)
    fun_prop
  have mShift (r : ℝ) : MeasurePreserving (shift r) volume volume :=
    measurePreserving_sub_right volume r
  let S (r : ℝ) := Lp.compMeasurePreserving (shift r) (mShift r) (hw.toLp w)
  have cS : Continuous S :=
    continuous_const.compMeasurePreservingLp cShift mShift (by norm_num)
  have he (r : ℝ) :
      B.lpPairing volume 2 2 (hu.toLp u) (S r) = ∫ t : ℝ, B (u t) (w (t - r)) := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, Lp.coeFn_compMeasurePreserving (hw.toLp w) (mShift r),
      (mShift r).quasiMeasurePreserving.ae_eq_comp hw.coeFn_toLp] with t hU hS hW
    change S r t = (hw.toLp w) (t - r) at hS
    change (hw.toLp w) (t - r) = w (t - r) at hW
    rw [hU, hS, hW]
  simp_rw [← he]
  exact (B.lpPairing volume 2 2 (hu.toLp u)).continuous.comp cS

/-- Pairing with a backward time average converges to the instantaneous
pairing in the integrated energy. The argument uses continuity of translations
in L² and applies to zero-extended fields on a finite interval. -/
theorem tendsto_integral_backward_average_pairing [CompleteSpace F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) {u : ℝ → E} {w : ℝ → F}
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume)
    (mu : StronglyMeasurable u) (mw : StronglyMeasurable w) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ t : ℝ, B (u t) (∫ r in 0..h, w (t - r)))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, B (u t) (w t))) := by
  let V (r : ℝ) := ∫ t : ℝ, B (u t) (w (t - r))
  have cV : Continuous V := continuous_integral_sub_time B hu hw
  have base := intervalIntegral.integral_hasDerivAt_right (cV.intervalIntegrable 0 0)
    cV.aestronglyMeasurable.stronglyMeasurableAtFilter cV.continuousAt
  have lim : Tendsto (fun h : ℝ => h⁻¹ * ∫ r in 0..h, V r) (𝓝[>] 0) (𝓝 (V 0)) := by
    simpa only [intervalIntegral.integral_same, sub_zero, zero_add, smul_eq_mul] using base.tendsto_slope_zero_right
  have eq : (fun h : ℝ => h⁻¹ * ∫ t : ℝ, B (u t) (∫ r in 0..h, w (t - r))) =ᶠ[𝓝[>] 0]
      (fun h : ℝ => h⁻¹ * ∫ r in 0..h, V r) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 ≤ h := (show 0 < h from hh).le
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
      continuous_integral_sub_time (ContinuousLinearMap.mul ℝ ℝ) hu.norm hw.norm
    have intNorm : Integrable (fun r : ℝ => ∫ t : ℝ, ‖B‖ * (‖u t‖ * ‖w (t - r)‖)) μ := by
      simp_rw [integral_const_mul]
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
    congr 1
    rw [intervalIntegral.integral_of_le hh']
    calc
      _ = ∫ t : ℝ, ∫ r, f (r, t) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun t => by
          change B (u t) (∫ r in 0..h, w (t - r)) = ∫ r, B (u t) (w (t - r)) ∂μ
          rw [← intervalIntegral.integral_of_le hh',
            intervalIntegral.integral_comp_sub_left (f := w) t,
            intervalIntegral.integral_comp_sub_left (f := fun s => B (u t) (w s)) t, sub_zero]
          have wi : IntervalIntegrable w volume (t - h) t :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_le_self t hh')).mpr
              ((hw.mono_measure Measure.restrict_le_self).integrable (by norm_num))
          exact ((B (u t)).intervalIntegral_comp_comm wi).symm
      _ = ∫ r, V r ∂μ := by
        change (∫ t : ℝ, ∫ r, f (r, t) ∂μ ∂(volume : Measure ℝ)) = ∫ r, ∫ t : ℝ, f (r, t) ∂(volume : Measure ℝ) ∂μ
        exact (integral_integral_swap (f := fun r t => f (r, t)) intF).symm
  simpa only [V, sub_zero] using lim.congr' eq.symm

/-- A zero-trace energy field has a lower bound for its time-derivative
pairing with a positive time-dependent weight. If the quadratic weight
decreases at rate `k`, the pairing integrated in time controls half that
rate times the integrated weighted energy. The backward mean uses only
the derivative on the physical interval and its zero extension. -/
private theorem weighted_timeDerivative_pairing_ge (J : E →L[ℝ] E →L[ℝ] ℝ)
    (S : ℝ → E →L[ℝ] E) {u : ℝ → E} {w : ℝ → E →L[ℝ] ℝ}
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume)
    (mv : StronglyMeasurable (fun t => S t (u t))) (mw : StronglyMeasurable w)
    (hv : MemLp (fun t => S t (u t)) 2 volume) (T k : ℝ)
    (huT : ∀ᵐ t : ℝ, T < t → u t = 0)
    (htrace : ∀ᵐ t : ℝ, t ≤ T → J (u t) = ∫ s in 0..t, w s)
    (hsymm : ∀ t x y, J x (S t y) = J y (S t x))
    (hpos : ∀ t x, 0 ≤ J x (S t x))
    (hdecrease : ∀ t h : ℝ, 0 ≤ h → ∀ x, J x (S t x) ≤ Real.exp (-k * h) * J x (S (t - h) x)) :
    k * (∫ t : ℝ, J (u t) (S t (u t))) ≤ 2 * ∫ t : ℝ, (w t) (S t (u t)) := by
  let v (t : ℝ) := S t (u t)
  let B : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  let En (t : ℝ) := J (u t) (v t)
  have intEn : Integrable En volume := memLp_one_iff_integrable.mp (J.memLp_of_bilin 1 hu hv)
  have wi (a b : ℝ) : IntervalIntegrable w volume a b := by
    have localMem (x y : ℝ) : IntegrableOn w (Ioc x y) :=
      (hw.mono_measure Measure.restrict_le_self).integrable (by norm_num)
    exact ⟨localMem a b, localMem b a⟩
  have hlim := tendsto_integral_backward_average_pairing B hv hw mv mw
  have hexp : HasDerivAt (fun h : ℝ => 1 - Real.exp (-k * h)) k 0 := by
    have d := ((Real.hasDerivAt_exp (-k * 0)).comp 0 ((hasDerivAt_id 0).const_mul (-k))).const_sub 1
    simpa using d
  have expLim : Tendsto (fun h : ℝ => (1 - Real.exp (-k * h)) / h) (𝓝[>] 0) (𝓝 k) := by
    simpa only [mul_zero, Real.exp_zero, sub_self, sub_zero, div_eq_mul_inv, mul_comm, zero_add,
      smul_eq_mul] using hexp.tendsto_slope_zero_right
  refine le_of_tendsto_of_tendsto (expLim.mul tendsto_const_nhds) (tendsto_const_nhds.mul hlim) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  let a (t : ℝ) := B (v t) (∫ r in 0..h, w (t - r))
  let shift (t : ℝ) := t - h
  have mShift : MeasurePreserving shift volume volume := measurePreserving_sub_right volume h
  have iShift : Integrable (En ∘ shift) volume := mShift.integrable_comp_of_integrable intEn
  have hPair : a =ᵐ[volume] fun t => J (u t - u (t - h)) (v t) := by
    filter_upwards [huT, htrace,
      mShift.quasiMeasurePreserving.ae htrace] with t hzero hnow hprev
    by_cases ht : t ≤ T
    · have hJ : J (u t - u (t - h)) = ∫ r in 0..h, w (t - r) := by
        rw [map_sub, hnow ht, hprev (show shift t ≤ T from (sub_le_self t hh'.le).trans ht),
          intervalIntegral.integral_comp_sub_left, sub_zero,
          ← intervalIntegral.integral_add_adjacent_intervals (wi 0 (t - h)) (wi (t - h) t)]
        abel
      change ((∫ r in 0..h, w (t - r)) : E →L[ℝ] ℝ) (v t) = _
      rw [← hJ]
    · have hz : v t = 0 := by simp [v, hzero (lt_of_not_ge ht)]
      simp [a, hz]
  have ia : Integrable a volume :=
    (memLp_one_iff_integrable.mp (J.memLp_of_bilin 1 (hu.sub (hu.comp_measurePreserving mShift)) hv)).congr hPair.symm
  have hpoint : ∀ᵐ t : ℝ, En t - Real.exp (-k * h) * En (t - h) ≤ 2 * a t := by
    filter_upwards [hPair] with t ha
    have hp := hpos t (u t - u (t - h))
    have hd := hdecrease t h hh'.le (u (t - h))
    have hs := hsymm t (u t) (u (t - h))
    dsimp only [v] at ha
    simp only [map_sub, sub_apply] at ha hp
    dsimp only [En, v]
    linarith
  have hi := integral_mono_ae (intEn.sub (iShift.const_mul _)) (ia.const_mul 2) hpoint
  change (∫ t, En t - Real.exp (-k * h) * (En ∘ shift) t) ≤ ∫ t, 2 * a t at hi
  have eShift : (∫ t, (En ∘ shift) t) = ∫ t, En t := by
    change (∫ t : ℝ, En (shift t) ∂(volume : Measure ℝ)) = ∫ t : ℝ, En t ∂(volume : Measure ℝ)
    exact mShift.integral_comp (measurableEmbedding_subRight h) En
  rw [integral_sub intEn (iShift.const_mul _), integral_const_mul, integral_const_mul, eShift] at hi
  change (1 - Real.exp (-k * h)) / h * (∫ t, En t) ≤ 2 * (h⁻¹ * ∫ t, a t)
  calc
    _ = h⁻¹ * ((∫ t, En t) - Real.exp (-k * h) * ∫ t, En t) := by rw [div_eq_mul_inv]; ring
    _ ≤ h⁻¹ * (2 * ∫ t, a t) := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hh'.le)
    _ = _ := by ring

/-- The weighted time-derivative estimate applies to the actual Bochner
zero-trace graph. Both coordinates are extended by zero before taking
backward averages, so the argument includes the initial endpoint. -/
theorem zeroTraceTimeGraph_weighted_pairing_ge
    (J : E →L[ℝ] E →L[ℝ] ℝ) (S : ℝ → E →L[ℝ] E) (hS : Continuous S)
    {T : ℝ} (k M : ℝ)
    (hbound : ∀ t ∈ Icc 0 T, ‖S t‖ ≤ M)
    (hsymm : ∀ t x y, J x (S t y) = J y (S t x))
    (hpos : ∀ t x, 0 ≤ J x (S t x))
    (hdecrease : ∀ t h : ℝ, 0 ≤ h → ∀ x, J x (S t x) ≤ Real.exp (-k * h) * J x (S (t - h) x))
    (U : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0) :
    k * (∫ t in Ioc 0 T, J (U.val.1 t) (S t (U.val.1 t))) ≤
      2 * ∫ t in Ioc 0 T, U.val.2 t (S t (U.val.1 t)) := by
  let I := Ioc (0 : ℝ) T
  let μ := volume.restrict I
  let U₀ := U.val.1
  let W₀ := U.val.2
  let hU₀ := Lp.aestronglyMeasurable U₀
  let hW₀ := Lp.aestronglyMeasurable W₀
  let u := I.indicator (hU₀.mk U₀)
  let w := I.indicator (hW₀.mk W₀)
  have hI : MeasurableSet I := measurableSet_Ioc
  have emem : ∀ᵐ t ∂μ, t ∈ I := ae_restrict_mem hI
  have eu : u =ᵐ[μ] U₀ := by
    filter_upwards [emem, hU₀.ae_eq_mk] with t ht he
    exact (Set.indicator_of_mem ht _).trans he.symm
  have ew : w =ᵐ[μ] W₀ := by
    filter_upwards [emem, hW₀.ae_eq_mk] with t ht he
    exact (Set.indicator_of_mem ht _).trans he.symm
  have hu : MemLp u 2 volume :=
    (memLp_indicator_iff_restrict hI).mpr ((Lp.memLp U₀).ae_eq hU₀.ae_eq_mk)
  have hw : MemLp w 2 volume :=
    (memLp_indicator_iff_restrict hI).mpr ((Lp.memLp W₀).ae_eq hW₀.ae_eq_mk)
  have mw : StronglyMeasurable w := hW₀.stronglyMeasurable_mk.indicator hI
  have evalCont : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have mv : StronglyMeasurable (fun t => S t (u t)) :=
    evalCont.comp_stronglyMeasurable
      (hS.stronglyMeasurable.prodMk (hU₀.stronglyMeasurable_mk.indicator hI))
  have hv : MemLp (fun t => S t (u t)) 2 volume := by
    apply (hu.norm.const_smul M).mono' mv.aestronglyMeasurable
    exact ae_of_all _ fun t => by
      by_cases ht : t ∈ I
      · exact ((S t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (hbound t (Ioc_subset_Icc_self ht)) (norm_nonneg _))
      · simp [u, Set.indicator_of_notMem ht]
  have huT : ∀ᵐ t : ℝ, T < t → u t = 0 := ae_of_all _ fun _ ht =>
    Set.indicator_of_notMem (fun hi : _ ∈ I => (not_le_of_gt ht) hi.2) _
  have g : ∀ᵐ t ∂μ, J (U₀ t) = ∫ s in 0..t, W₀ s ∂μ :=
    (mem_zeroTraceTimeGraph J 0 U₀ W₀).mp U.prop
  have localTrace : ∀ᵐ t ∂μ, J (u t) = ∫ s in 0..t, w s := by
    filter_upwards [g, eu, emem] with t hg he ht
    rw [he, hg, intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right ht.2)]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)) ew.symm)
  have htrace : ∀ᵐ t : ℝ, t ≤ T → J (u t) = ∫ s in 0..t, w s := by
    filter_upwards [(ae_restrict_iff' hI).mp localTrace] with t ht htT
    by_cases h : 0 < t
    · exact ht ⟨h, htT⟩
    · have h' := le_of_not_gt h
      rw [show u t = 0 from Set.indicator_of_notMem (fun ht : t ∈ I => h ht.1) _,
        map_zero, intervalIntegral.integral_of_ge h']
      have hz : (∫ s in Ioc t 0, w s) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro s hs
        exact Set.indicator_of_notMem (fun hI' : s ∈ I => (not_lt_of_ge hs.2) hI'.1) _
      rw [hz, neg_zero]
  have estimate := weighted_timeDerivative_pairing_ge J S hu hw mv mw hv T k huT htrace hsymm hpos hdecrease
  have left : (∫ t : ℝ, J (u t) (S t (u t))) = ∫ t, J (U₀ t) (S t (U₀ t)) ∂μ := by
    rw [← integral_indicator hI]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' hI).mp eu] with t he
    by_cases ht : t ∈ I
    · rw [Set.indicator_of_mem ht, he ht]
    · simp [u, Set.indicator_of_notMem ht]
  have right : (∫ t : ℝ, w t (S t (u t))) = ∫ t, W₀ t (S t (U₀ t)) ∂μ := by
    rw [← integral_indicator hI]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' hI).mp eu, (ae_restrict_iff' hI).mp ew] with t heu hew
    by_cases ht : t ∈ I
    · rw [Set.indicator_of_mem ht, heu ht, hew ht]
    · simp [w, Set.indicator_of_notMem ht]
  simpa only [left, right] using estimate

omit [NormedSpace ℝ E] in
private theorem integral_norm_sq_eq {μ : Measure ℝ} (v : Lp E 2 μ) :
    (∫ t, ‖v t‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
  let l := (Lp.memLp v).norm
  let n := l.toLp (fun t => ‖v t‖)
  have hn : ‖n‖ = ‖v‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable v)]
  rw [← hn, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l.coeFn_toLp] with t ht
  change _ = ⟪n t, n t⟫_ℝ
  rw [Real.inner_apply, ht, pow_two]

set_option maxHeartbeats 600000 in
/-- A positive combined spatial and temporal quadratic estimate yields a
Bochner value bound on the zero-trace graph. The source may already be
projected if the chosen tests evaluate the projected equation. -/
theorem norm_zeroTraceTimeGraph_value_le_of_weighted_pairing
    (J : E →L[ℝ] E →L[ℝ] ℝ) (S : ℝ → E →L[ℝ] E) (hS : Continuous S)
    {T : ℝ} (k : ℝ) (M : ℝ≥0) (hbound : ∀ t ∈ Icc 0 T, ‖S t‖ ≤ M)
    (hsymm : ∀ t x y, J x (S t y) = J y (S t x))
    (hpos : ∀ t x, 0 ≤ J x (S t x))
    (hdecrease : ∀ t h : ℝ, 0 ≤ h → ∀ x, J x (S t x) ≤ Real.exp (-k * h) * J x (S (t - h) x))
    (U : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0)
    (F : Lp (E →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T))) {c : ℝ} (hc : 0 < c)
    (hsource : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      c * ‖U.val.1 t‖ ^ 2 ≤ F t (S t (U.val.1 t)) - U.val.2 t (S t (U.val.1 t)) +
        k / 2 * J (U.val.1 t) (S t (U.val.1 t))) :
    ‖U.val.1‖ ≤ (M : ℝ) / c * ‖F‖ := by
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  let u := U.val.1
  let w := U.val.2
  let _ : NormedAddCommGroup (E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ E ((E →L[ℝ] ℝ) →L[ℝ] ℝ)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance
  let B : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  have bS : ∀ᵐ t ∂μ, ‖S t‖ ≤ M := (ae_restrict_mem measurableSet_Ioc).mono
    fun t ht => hbound t (Ioc_subset_Icc_self ht)
  let L : Lp E 2 μ →L[ℝ] Lp E 2 μ := lpOperatorFamily S hS.aestronglyMeasurable M bS
  have nL : ‖L‖ ≤ M := by
    dsimp only [L, lpOperatorFamily]
    exact LinearMap.mkContinuous_norm_le _ M.coe_nonneg _
  let v (t : ℝ) := S t (u t)
  have eV : L u =ᵐ[μ] v := lpOperatorFamily_coe S hS.aestronglyMeasurable M bS u
  have mlv : MemLp v 2 μ := (Lp.memLp (L u)).ae_eq eV
  let e (t : ℝ) := J (u t) (v t)
  let a (t : ℝ) := w t (v t)
  let f (t : ℝ) := F t (v t)
  have iE : Integrable e μ := memLp_one_iff_integrable.mp (J.memLp_of_bilin 1 (Lp.memLp u) mlv)
  have iA : Integrable a μ := memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 mlv (Lp.memLp w))
  have iF : Integrable f μ := memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 mlv (Lp.memLp F))
  have res := integral_mono_ae (((Lp.memLp u).integrable_norm_pow (by norm_num)).const_mul c)
    ((iF.sub iA).add (iE.const_mul (k / 2))) hsource
  change (∫ t, c * ‖u t‖ ^ 2 ∂μ) ≤ ∫ t, (f - a) t + k / 2 * e t ∂μ at res
  rw [integral_add (iF.sub iA) (iE.const_mul _)] at res
  simp only [Pi.sub_apply] at res
  rw [integral_sub iF iA, integral_const_mul, integral_const_mul, integral_norm_sq_eq] at res
  have temporal := zeroTraceTimeGraph_weighted_pairing_ge J S hS k M hbound hsymm hpos hdecrease U
  change k * (∫ t, e t ∂μ) ≤ 2 * ∫ t, a t ∂μ at temporal
  have eF : (∫ t, f t ∂μ) = L1.integral (B.holder 1 (L u) F) := by
    rw [L1.integral_eq_integral]
    apply integral_congr_ae
    filter_upwards [eV, B.coeFn_holder (r := 1) (L u) F] with t ht hb
    rw [hb, ht]
    rfl
  have nB : ‖B‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
    intro y
    change ‖y x‖ ≤ ‖x‖ * ‖y‖
    simpa only [mul_comm] using y.le_opNorm x
  have bound : (∫ t, f t ∂μ) ≤ (M : ℝ) * ‖F‖ * ‖u‖ := by
    rw [eF]
    calc
      _ ≤ ‖L1.integral (B.holder 1 (L u) F)‖ := le_abs_self _
      _ ≤ ‖B.holder 1 (L u) F‖ := L1.norm_integral_le _
      _ ≤ ‖B‖ * ‖L u‖ * ‖F‖ := B.norm_holder_apply_apply_le (L u) F
      _ ≤ 1 * ((M : ℝ) * ‖u‖) * ‖F‖ := by
        gcongr
        exact (L.le_opNorm u).trans (mul_le_mul_of_nonneg_right nL (norm_nonneg _))
      _ = _ := by ring
  have sq : c * ‖u‖ ^ 2 ≤ (M : ℝ) * ‖F‖ * ‖u‖ :=
    (show c * ‖u‖ ^ 2 ≤ ∫ t, f t ∂μ by linarith).trans bound
  rcases (norm_nonneg u).eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).mpr
    exact le_of_mul_le_mul_right (by nlinarith only [sq]) hp

/-- A lower-order mass term in a weak coercivity inequality can be absorbed
by an exponential time weight. The resulting zero-trace estimate depends
only on the coercivity, the mass-term coefficient and the interval length. -/
theorem norm_zeroTraceTimeGraph_value_le_of_coercive_pairing
    (J : E →L[ℝ] E →L[ℝ] ℝ) {T k c : ℝ} (hk : 0 ≤ k) (hc : 0 < c)
    (hsymm : ∀ x y, J x y = J y x) (hpos : ∀ x, 0 ≤ J x x)
    (U : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0)
    (F : Lp (E →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)))
    (hsource : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      c * ‖U.val.1 t‖ ^ 2 ≤ F t (U.val.1 t) - U.val.2 t (U.val.1 t) +
        k / 2 * J (U.val.1 t) (U.val.1 t)) :
    ‖U.val.1‖ ≤ (Real.exp (k * T) / c) * ‖F‖ := by
  let S (t : ℝ) := Real.exp (-k * t) • ContinuousLinearMap.id ℝ E
  have hS : Continuous S := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
  have bS (t : ℝ) (ht : t ∈ Icc 0 T) : ‖S t‖ ≤ (1 : ℝ≥0) := by
    have hexp : Real.exp (-k * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hk, ht.1])
    rw [NNReal.coe_one, show S t = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
      (Real.exp_nonneg _)).trans (by rwa [mul_one])
  have eS (t : ℝ) (x y : E) : J x (S t y) = Real.exp (-k * t) * J x y := by
    simp [S, smul_eq_mul]
  have drop (t h : ℝ) (_ : 0 ≤ h) (x : E) :
      J x (S t x) ≤ Real.exp (-k * h) * J x (S (t - h) x) := by
    rw [eS, eS, ← mul_assoc, ← Real.exp_add, show -k * h + -k * (t - h) = -k * t by ring]
  have source : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      (Real.exp (-k * T) * c) * ‖U.val.1 t‖ ^ 2 ≤
        F t (S t (U.val.1 t)) - U.val.2 t (S t (U.val.1 t)) +
          k / 2 * J (U.val.1 t) (S t (U.val.1 t)) := by
    filter_upwards [hsource, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hs ht
    let x := U.val.1 t
    have ele : Real.exp (-k * T) ≤ Real.exp (-k * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hk))
    have weighted := mul_le_mul_of_nonneg_left hs (Real.exp_nonneg (-k * t))
    have ef (L : E →L[ℝ] ℝ) : L (S t x) = Real.exp (-k * t) * L x := by simp [S, smul_eq_mul]
    change _ ≤ F t (S t x) - U.val.2 t (S t x) + k / 2 * J x (S t x)
    rw [ef, ef, eS]
    calc
      _ ≤ Real.exp (-k * t) * (c * ‖x‖ ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right ele (mul_nonneg hc.le (sq_nonneg _))
      _ ≤ _ := weighted.trans_eq (by ring)
  have bd := norm_zeroTraceTimeGraph_value_le_of_weighted_pairing J S hS k 1 bS
    (fun t x y => by rw [eS, eS, hsymm x y])
    (fun t x => by rw [eS]; exact mul_nonneg (Real.exp_nonneg _) (hpos x))
    drop U F (mul_pos (Real.exp_pos _) hc) source
  have constant : 1 / (Real.exp (-k * T) * c) = Real.exp (k * T) / c := by
    rw [neg_mul, Real.exp_neg, div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul, div_eq_mul_inv, mul_comm]
  simpa only [NNReal.coe_one, constant] using bd

end
end DufetelleMath.Analysis

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Hypotheses
import LSV.Interval.SectionCalculus

/-!
# Disappearance of boundary terms under (L)

The exhaustion uses only the compact sublevels of U. This is the interval
argument with neither a quadratic minorant nor a restriction on the
decay rate. The chosen endpoints also avoid the exceptional set of the
absolutely continuous representative.
-/

open MeasureTheory Set Real Filter
open scoped Topology
open LSV.Interval (SectionDerivative)
set_option autoImplicit false
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {f g F : ℝ → ℝ}

theorem Data.section_C1 (d : Data) {u v : ℝ → ℝ}
    (hd : ∀ y ∈ d.I, HasDerivAt u (v y) y) (hc : ContinuousOn v d.I) :
    SectionDerivative d.I u v := by
  have hh : ContDiffOn ℝ 1 u d.I := by
    refine (contDiffOn_one_iff_derivWithin (d.isOpen.uniqueDiffOn)).mpr
      ⟨fun y hy => (hd y hy).differentiableAt.differentiableWithinAt,?_⟩
    exact hc.congr fun y hy => (hd y hy).hasDerivWithinAt.derivWithin
      (d.isOpen.uniqueDiffOn y hy)
  exact ⟨u,Filter.EventuallyEq.rfl,fun _ ha _ hb =>
    (hh.mono (d.interval.uIcc_subset ha hb)).absolutelyContinuousOnInterval,
    (ae_restrict_mem d.isOpen.measurableSet).mono hd⟩

theorem Data.good_endpoints (d : Data) {p : ℝ → Prop} (hp : ∀ᵐ y ∂(volume.restrict d.I), p y)
    {K : Set ℝ} (hK : IsCompact K) (hi : K ⊆ d.I) :
    ∃ a ∈ d.I, ∃ b ∈ d.I, a < b ∧ p a ∧ p b ∧ K ⊆ Ioo a b ∧ a ∉ K ∧ b ∉ K := by
  let J := insert d.left K
  have hc : IsCompact J := hK.insert _
  have hn : J.Nonempty := ⟨_,mem_insert _ _⟩
  have hs : J ⊆ d.I := insert_subset (d.segment (left_mem_Icc.mpr d.lt.le)) hi
  obtain ⟨u,hu⟩ := hc.exists_isLeast hn
  obtain ⟨v,hv⟩ := hc.exists_isGreatest hn
  obtain ⟨l,r,hl,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (d.isOpen.mem_nhds (hs hu.1))
  obtain ⟨l',r',hr,hh'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (d.isOpen.mem_nhds (hs hv.1))
  have hl' : Ioo l u ⊆ d.I := (Ioo_subset_Ioo_right hl.2.le).trans hh
  have hr' : Ioo v r' ⊆ d.I := (Ioo_subset_Ioo_left hr.1.le).trans hh'
  obtain ⟨a,ha,ha'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hl.1)).ne'
    (ae_restrict_of_ae_restrict_of_subset hl' hp)
  obtain ⟨b,hb,hb'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hr.2)).ne'
    (ae_restrict_of_ae_restrict_of_subset hr' hp)
  have he : K ⊆ Ioo a b := fun _ h => ⟨ha.2.trans_le (hu.2 (mem_insert_of_mem _ h)),
    lt_of_le_of_lt (hv.2 (mem_insert_of_mem _ h)) hb.1⟩
  exact ⟨a,hl' ha,b,hr' hb,(ha.2.trans_le (hu.2 hv.1)).trans hb.1,ha',hb',he,
    fun h => lt_irrefl _ (he h).1,fun h => lt_irrefl _ (he h).2⟩

theorem Potential.endpoints (P : Potential d) {t : ℝ} (ht : t ∈ Icc 0 d.T)
    {p : ℝ → Prop} (hp : ∀ᵐ y ∂(volume.restrict d.I), p y) :
    ∃ a b : ℕ → ℝ, (∀ n, a n ∈ d.I ∧ b n ∈ d.I ∧ a n < b n ∧ p (a n) ∧ p (b n)) ∧
      (∀ y ∈ d.I, ∀ᶠ n in atTop, y ∈ Ioo (a n) (b n)) ∧
      Tendsto (fun n => P.U (t,a n)) atTop atTop ∧
      Tendsto (fun n => P.U (t,b n)) atTop atTop := by
  choose K hK hs hk using fun n : ℕ => P.proper n
  choose a ha b hb he using fun n => d.good_endpoints hp (hK n) (hs n)
  refine ⟨a,b,fun n => ⟨ha n,hb n,(he n).1,(he n).2.1,(he n).2.2.1⟩,fun y hy => ?_,?_,?_⟩
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (P.U (t,y)))]
      with n hn
    exact (he n).2.2.2.1 (hk n t ht y hy hn)
  · apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    exact fun n => le_of_not_ge fun h => (he n).2.2.2.2.1 (hk n t ht _ (ha n) h)
  · apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    exact fun n => le_of_not_ge fun h => (he n).2.2.2.2.2 (hk n t ht _ (hb n) h)

def Potential.Decays (P : Potential d) (t : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ M : ℝ, ∀ᵐ y ∂(volume.restrict d.I), |f y| ≤ M * exp (-c * P.U (t,y))

private theorem vanishes {c M : ℝ} (hc : 0 < c) {u v : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) (hv : ∀ n, |v n| ≤ M * exp (-c * u n)) :
    Tendsto v atTop (𝓝 0) := by
  have hh := (Real.tendsto_exp_atBot.comp
    (hu.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul M
  rw [mul_zero] at hh
  exact squeeze_zero_norm (fun n => hv n) hh

private theorem factor_increment (hc : ∀ a ∈ d.I, ∀ b ∈ d.I, AbsolutelyContinuousOnInterval F a b)
    (hd : ∀ᵐ y ∂(volume.restrict d.I), HasDerivAt F (g y) y)
    {a b : ℝ} (ha : a ∈ d.I) (hb : b ∈ d.I) (hab : a ≤ b) :
    (∫ y in Ioc a b, g y ∂(volume.restrict d.I)) = F b - F a := by
  have hs : Ioc a b ⊆ d.I := Ioc_subset_Icc_self.trans (d.interval.out ha hb)
  rw [Measure.restrict_restrict_of_subset hs,← (hc a ha b hb).integral_deriv_eq_sub,
    intervalIntegral.integral_of_le hab]
  exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hs hd).mono
    fun _ hy => hy.deriv.symm)

theorem Potential.Decays.integral_derivative {t : ℝ} (ht : t ∈ Icc 0 d.T)
    (h : P.Decays t f) (hd : SectionDerivative d.I f g) (hi : Integrable g (volume.restrict d.I)) :
    (∫ y, g y ∂(volume.restrict d.I)) = 0 ∧ ∀ᵐ y ∂(volume.restrict d.I), |f y| ≤ ∫ z, |g z| ∂(volume.restrict d.I) := by
  obtain ⟨F,he,hc,hg⟩ := hd
  obtain ⟨c,hc',M,hM⟩ := h
  obtain ⟨a,b,ha,hh,hl,hr⟩ := P.endpoints ht (he.and hM)
  have hlo : Tendsto (fun n => F (a n)) atTop (𝓝 0) := by
    refine vanishes (M := M) hc' hl (fun n => ?_)
    exact ((congrArg abs (ha n).2.2.2.1.1).trans_le (ha n).2.2.2.1.2)
  have hhi : Tendsto (fun n => F (b n)) atTop (𝓝 0) := by
    refine vanishes (M := M) hc' hr (fun n => ?_)
    exact ((congrArg abs (ha n).2.2.2.2.1).trans_le (ha n).2.2.2.2.2)
  constructor
  · let G (n : ℕ) := (Ioc (a n) (b n)).indicator g
    have hu : Tendsto (fun n => ∫ y, G n y ∂(volume.restrict d.I)) atTop (𝓝 (∫ y, g y ∂(volume.restrict d.I))) := by
      refine tendsto_integral_of_dominated_convergence (fun y => ‖g y‖)
        (fun n => (hi.indicator measurableSet_Ioc).aestronglyMeasurable) hi.norm
        (fun n => ae_of_all _ fun y => ?_) ?_
      · by_cases hy : y ∈ Ioc (a n) (b n)
        · simp only [G,indicator_of_mem hy,le_refl]
        simp only [G,indicator_of_notMem hy,norm_zero,norm_nonneg]
      · filter_upwards [(ae_restrict_mem d.isOpen.measurableSet)] with y hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hh y hy] with n hn
        exact (indicator_of_mem (Ioo_subset_Ioc_self hn) g).symm
    have hv := hhi.sub hlo
    rw [sub_zero] at hv
    refine tendsto_nhds_unique hu (hv.congr' (Eventually.of_forall fun n => ?_))
    change F (b n) - F (a n) = ∫ y, (Ioc (a n) (b n)).indicator g y ∂(volume.restrict d.I)
    rw [integral_indicator measurableSet_Ioc,
      factor_increment hc hg (ha n).1 (ha n).2.1 (ha n).2.2.1.le]
  · filter_upwards [(ae_restrict_mem d.isOpen.measurableSet),he] with y hy he'
    rw [← he']
    have hv := (hhi.sub_const (F y)).abs
    rw [zero_sub,abs_neg] at hv
    apply le_of_tendsto hv
    filter_upwards [hh y hy] with n hn
    rw [← factor_increment hc hg hy (ha n).2.1 hn.2.le]
    exact abs_integral_le_integral_abs.trans
      (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => abs_nonneg _) hi.abs)

end
end LSV.Calibration.V5

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.Selection
import Foundations.Analysis.MaximalPrimitiveSlope

/-!
# One-sided logarithmic slopes with integrable time-space envelope
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

variable {T δ K : ℝ} {m : ℝ × ℝ → ℝ}

private theorem maximal_finite (ν : Measure ℝ) [IsFiniteMeasure ν]
    (J : Set ℝ) (hJ' : volume J ≠ ⊤)
    (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g)
    (hi : (∫⁻ t, (∫⁻ x, g (t,x)) ∂ν) ≠ ⊤) (hr : 1 < r) (R : ℝ) :
    let M (w : ℝ × ℝ) := localBallMaximal R (fun y => g (w.1,y)) w.2 ^ (1/r)
    (∫⁻ w, M w ∂ν.prod (volume.restrict J)) ≠ ⊤ := by
  intro M
  have hm : Measurable M := (measurable_localBallMaximal R g hg).pow_const _
  let C := volume J + 4 * ENNReal.ofReal (1 / (r - 1))
  have hc : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hJ', ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top⟩
  let G (t : ℝ) := (1 : ℝ≥0∞) + ∫⁻ x, g (t,x)
  have hG : Measurable G := measurable_const.add hg.lintegral_prod_right'
  have hf : (∫⁻ t, G t ∂ν) ≠ ⊤ := by
    unfold G
    rw [lintegral_add_left measurable_const,lintegral_const,one_mul]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,hi⟩
  have hfin := ae_lt_top (hg.lintegral_prod_right' (ν := volume)) hi
  rw [lintegral_prod _ hm.aemeasurable]
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hf hc)
  rw [← lintegral_mul_const _ hG]
  apply lintegral_mono_ae
  filter_upwards [hfin] with t ht
  have h := lintegral_localBallMaximal_root_le R (fun x => g (t,x))
    (hg.comp (measurable_const.prodMk measurable_id)) ht.ne hr J
  refine h.trans (mul_le_mul_left ?_ _)
  have hu := ENNReal.rpow_le_rpow_of_exponent_le (show 1 ≤ G t from le_self_add)
    (show 1 / r ≤ 1 by rw [div_le_iff₀ (zero_lt_one.trans hr)]; linarith)
  rwa [ENNReal.rpow_one] at hu

/-- At each good time the slope can be charged entirely to either endpoint.
The second endpoint can be chosen arbitrarily in the same full set. -/
theorem LogRegular.envelope (hr : 1 < r) (hK : 0 < K) (h : LogRegular T m δ K r) :
    ∃ G : ℝ × ℝ → ℝ, Measurable G ∧ (∀ w, 0 ≤ G w) ∧
      Integrable G ((volume.restrict (Icc δ T)).prod (volume.restrict (Icc (-K) K))) ∧
      ∀ᵐ t ∂volume.restrict (Icc δ T), ∃ E : Set ℝ, (∀ᵐ x ∂volume, x ∈ E) ∧
        ∀ x ∈ E, ∀ y ∈ E, x ∈ Icc (-K) K → y ∈ Icc (-K) K →
          |log (m (t,x)) - log (m (t,y))| ≤ 4 * |x-y| * G (t,x) := by
  obtain ⟨_,u,f,_,hf,hs,hi⟩ := h
  let J := Icc (-K) K
  let ν := (volume : Measure ℝ).restrict (Icc δ T)
  let F (w : ℝ × ℝ) := (Ioc (-K) K).indicator (fun z => f (w.1,z)) w.2
  have hF : Measurable F := hf.indicator (measurable_snd measurableSet_Ioc)
  let g (w : ℝ × ℝ) := ENNReal.ofReal |F w| ^ r
  have hg : Measurable g := hF.norm.ennreal_ofReal.pow_const _
  have hgi : (∫⁻ t, (∫⁻ x, g (t,x)) ∂ν) ≠ ⊤ := by
    have hh (t : ℝ) : (fun x => g (t,x)) =
        (Ioc (-K) K).indicator (fun x => ENNReal.ofReal |f (t,x)| ^ r) := by
      funext x
      by_cases hx : x ∈ Ioc (-K) K
      · simp [g,F,hx]
      simp [g,F,hx,ENNReal.zero_rpow_of_pos (zero_lt_one.trans hr)]
    simp_rw [hh,lintegral_indicator measurableSet_Ioc]
    exact hi
  let M (w : ℝ × ℝ) := localBallMaximal (4*K) (fun y => g (w.1,y)) w.2 ^ (1/r)
  have hm : Measurable M := (measurable_localBallMaximal (4*K) g hg).pow_const _
  have hi' := maximal_finite ν J (measure_Icc_lt_top.ne) g hg hgi hr (4*K)
  refine ⟨fun w => (M w).toReal,hm.ennreal_toReal,fun w => ENNReal.toReal_nonneg,
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hi',?_⟩
  filter_upwards [hs,Measure.ae_ae_of_ae_prod (ae_lt_top hm hi')] with t ht hm'
  have he : ∀ᵐ x ∂volume, x ∈ J → log (m (t,x)) = u (t,x) ∧ M (t,x) ≠ ⊤ :=
    (ae_restrict_iff' measurableSet_Icc).mp
      (ht.2.1.and (hm'.mono fun _ hx => hx.ne))
  refine ⟨_,he,fun x hx y hy hx' hy' => ?_⟩
  have hk : -K ≤ K := by linarith
  have hu : uIoc x y ⊆ Ioc (-K) K := Ioc_subset_Ioc (le_min hx'.1 hy'.1) (max_le hx'.2 hy'.2)
  have hac := ht.1.mono (show uIcc x y ⊆ uIcc (-K) K by
    rw [uIcc_of_le hk]; exact uIcc_subset_Icc hx' hy')
  have hd : deriv (fun z => u (t,z)) =ᵐ[volume.restrict (uIoc x y)] (fun z => F (t,z)) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae_restrict_of_subset hu ht.2.2] with z hz hz'
    exact hz'.symm.trans (indicator_of_mem (hu hz) (fun u => f (t,u))).symm
  have hr' : 2 * |x-y| ≤ 4*K := by
    have ha := (abs_sub x y).trans (add_le_add (abs_le.mpr hx') (abs_le.mpr hy'))
    linarith
  have hi'' := hac.intervalIntegrable_deriv.congr_ae hd
  have hw := primitive_abs_increment_le_maximal_root hr hr' (fun z => F (t,z)) (fun z => u (t,z))
    (hF.comp (measurable_const.prodMk measurable_id)) hi''
    (hac.integral_deriv_eq_sub.symm.trans (intervalIntegral.integral_congr_ae_restrict hd))
  change ENNReal.ofReal |u (t,y)-u (t,x)| ≤ ENNReal.ofReal (4*|x-y|) * M (t,x) at hw
  rw [← ENNReal.ofReal_toReal (hx hx').2,← ENNReal.ofReal_mul (by positivity)] at hw
  rw [(hx hx').1,(hy hy').1,abs_sub_comm (u _)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hw

end
end LSV.Interval

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.FrozenContinuity
import LSV.Calibration.V5.MovingBound
import LSV.Calibration.V5.ScalarKernel

/-!
# Joint continuity of the scalar density on positive time strips

The defect envelope depends on the arrival time. Its integral is a
constant beta integral, which allows the singularity to move.
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

variable {a : ℝ × ℝ → ℝ} {T : ℝ} {X : Type*} [TopologicalSpace X]
  [FirstCountableTopology X] {t y : X → ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

namespace Elliptic

theorem duhamel_continuous (H : Elliptic a T) (hQ : PriceEquation a T Q)
    (ht : Continuous t) (hy : Continuous y) (hi : ∀ z, t z ∈ Ioc 0 T) :
    Continuous (fun z => duhamel a Q (t z,y z)) := by
  let F (z : X) (s : ℝ) := scalarTerminalDefectLaw Q a (t z) (s,y z)
  let G (z : X) (s : ℝ) := H.C₂ * (s^((3:ℝ)/4-1) * (t z-s)^((1:ℝ)/4-1))
  let f (z : X) := (Ioc 0 (t z)).indicator (F z)
  let g (z : X) := (Ioc 0 (t z)).indicator (G z)
  have he (z : X) : duhamel a Q (t z,y z) = leading a Q (t z,y z) + ∫ s, f z s := by
    unfold f
    rw [integral_indicator measurableSet_Ioc]
    rfl
  rw [funext he]
  refine (H.leading_continuous ht hy Q hi).add
    (continuous_integral_of_moving_bound f g ?_ ?_ ?_ ?_ ?_)
  · intro z
    have hm : Measurable (F z) :=
      (scalarTerminalDefectLaw_measurable Q hQ.1 a H.measurable _).comp
        (measurable_id.prodMk measurable_const)
    exact hm.indicator measurableSet_Ioc
  · intro z
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (((gaussianTime_beta_intervalIntegrable (3/4) (1/4) _ (by norm_num)
        (by norm_num) (hi z).1).1).const_mul H.C₂)
  · intro z
    filter_upwards [volume.ae_ne (t z)] with s hne
    by_cases h : s ∈ Ioc 0 (t z)
    · rw [show f z s = F z s from indicator_of_mem h _,show g z s = G z s from indicator_of_mem h _]
      unfold G
      rw [show (3:ℝ)/4-1 = -(1/4:ℝ) by norm_num,show (1:ℝ)/4-1 = -(3/4:ℝ) by norm_num]
      exact H.defect_improved hQ h.1 (lt_of_le_of_ne h.2 hne) (hi z).2 (y z)
    simp [f,g,h]
  · have hc (z : X) : (∫ s, g z s) = H.C₂ * (Gamma (3/4) * Gamma (1/4) / Gamma (3/4+1/4)) := by
      unfold g G
      rw [integral_indicator measurableSet_Ioc,integral_const_mul,
        ← intervalIntegral.integral_of_le (hi z).1.le,
        gaussianTime_beta_integral _ _ _ (by norm_num) (by norm_num) (hi z).1,
        show (3:ℝ)/4+1/4-1 = 0 by norm_num,rpow_zero,one_mul]
    rw [funext hc]
    exact continuous_const
  intro z
  filter_upwards [volume.ae_ne (t z)] with s hne
  by_cases hs : 0 < s
  · rcases lt_or_gt_of_ne hne with h|h
    · let U := {w | s < t w}
      have hu : U ∈ 𝓝 z := ht.continuousAt.eventually (lt_mem_nhds h)
      have hc : ContinuousOn (fun w => F w s) U := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        exact H.defect_law_continuous hs.le (ht.comp continuous_subtype_val)
          (hy.comp continuous_subtype_val) (fun w => ⟨w.property,(hi _).2⟩) Q
      have hf : ContinuousAt (fun w => F w s) z := hc.continuousAt hu
      have hg : ContinuousAt (fun w => G w s) z := by
        refine continuousAt_const.mul (continuousAt_const.mul ?_)
        exact (ht.continuousAt.sub continuousAt_const).rpow_const (Or.inl (sub_pos.mpr h).ne')
      constructor
      · apply hf.congr
        filter_upwards [hu] with w hw
        exact (indicator_of_mem (show s ∈ Ioc 0 (t w) from ⟨hs,le_of_lt hw⟩) _).symm
      apply hg.congr
      filter_upwards [hu] with w hw
      exact (indicator_of_mem (show s ∈ Ioc 0 (t w) from ⟨hs,le_of_lt hw⟩) _).symm
    have hu : ∀ᶠ w in 𝓝 z, t w < s := ht.continuousAt.eventually (gt_mem_nhds h)
    constructor <;> apply (continuousAt_const (y := (0:ℝ))).congr <;>
      filter_upwards [hu] with w hw <;>
      exact (indicator_of_notMem (show s ∉ Ioc 0 (t w) from fun he => hw.not_ge he.2) _).symm
  have hn (w : X) : s ∉ Ioc 0 (t w) := fun h => hs h.1
  simp only [f,g,indicator_of_notMem (hn _)]
  exact ⟨continuousAt_const,continuousAt_const⟩

end Elliptic
variable {d : Data}

/-- Any version continuous in space at every positive date agrees
pointwise there with the jointly continuous Duhamel representative. -/
theorem density_eq_duhamel (H : Elliptic a T) (hQ : PriceEquation a T Q)
    (q : Interval.PriceDensity T Q) {r : ℝ} (hr : r ∈ Ioc 0 T) (x : ℝ) :
    q.q (r,x) = duhamel a Q (r,x) := by
  obtain ⟨_,hp,he⟩ := hQ.density H.measurable H.positive H.bounds H.lip hr
  have hm : Measurable (fun y => duhamel a Q (r,y)) :=
    (measurable_duhamel H.measurable hQ.1).comp (measurable_const.prodMk measurable_id)
  have he' := (withDensity_eq_iff_of_sigmaFinite
    (q.continuous r hr).measurable.ennreal_ofReal.aemeasurable
    hm.ennreal_ofReal.aemeasurable).mp ((q.law r hr).trans he)
  have ha : (fun y => q.q (r,y)) =ᵐ[volume] fun y => duhamel a Q (r,y) := by
    filter_upwards [he',hp] with y hy hy'
    simpa only [ENNReal.toReal_ofReal (q.positive r hr y).le,ENNReal.toReal_ofReal hy'] using
      congrArg ENNReal.toReal hy
  exact congrFun (Measure.eq_of_ae_eq ha (q.continuous _ hr)
    (H.duhamel_continuous hQ continuous_const continuous_id (fun _ => hr))) x

theorem Target.joint (H : Target d) (hQ : PriceEquation d.a d.T Q)
    (q : Interval.PriceDensity d.T Q) : ContinuousOn q.q (Ioc 0 d.T ×ˢ univ) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let S := (Ioc 0 d.T ×ˢ (univ : Set ℝ))
  have ht : Continuous (fun w : S => w.val.1) := continuous_subtype_val.fst
  have hy : Continuous (fun w : S => w.val.2) := continuous_subtype_val.snd
  exact (H.elliptic.duhamel_continuous hQ ht hy (fun w => w.property.1)).congr
    (fun w => (density_eq_duhamel H.elliptic hQ q w.property.1 _).symm)

theorem Target.strip (H : Target d) (hQ : PriceEquation d.a d.T Q)
    (q : Interval.PriceDensity d.T Q) {δ R : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc δ d.T, ∀ x ∈ Icc (-R) R, c ≤ q.q (t,x) := by
  let K := Icc δ d.T ×ˢ Icc (-R) R
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hp (w : ℝ × ℝ) (hw : w ∈ K) : w.1 ∈ Ioc 0 d.T := ⟨hδ.trans_le hw.1.1,hw.1.2⟩
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,zero_lt_one,fun t ht x hx =>
      False.elim (Set.notMem_empty (t,x) (h ▸ (show (t,x) ∈ K from ⟨ht,hx⟩)))⟩
  obtain ⟨w,hw,hm⟩ := hc.exists_isMinOn h ((H.joint hQ q).mono fun u hu => ⟨hp u hu,mem_univ _⟩)
  exact ⟨q.q w,q.positive _ (hp w hw) _,fun t ht x hx => hm (show (t,x) ∈ K from ⟨ht,hx⟩)⟩

/-- Scalar consequences of (H) on the same law at all positive dates. -/
theorem Target.price_density (H : Target d) {P : Potential d}
    {μ : ProbabilityMeasure (ℝ × ℝ)} (hμ : P.Initial μ) :
    ∃ (Z : Coupling d μ (PriceSpace d)) (q : Interval.PriceDensity d.T Z.Q),
      PriceEquation d.a d.T Z.Q ∧ HasPositiveGaussianMixtureCurve Z.Q d.a d.T ∧
      ContinuousOn q.q (Ioc 0 d.T ×ˢ univ) ∧
      (∀ δ > 0, ∀ R : ℝ, ∃ c : ℝ, 0 < c ∧
        ∀ t ∈ Icc δ d.T, ∀ x ∈ Icc (-R) R, c ≤ q.q (t,x)) ∧
      ∀ t ∈ Icc 0 d.T, Integrable Real.exp (Z.Q t : Measure ℝ) ∧
        (∫ x, Real.exp x ∂(Z.Q t : Measure ℝ)) = ∫ x, Real.exp x ∂(Z.Q 0 : Measure ℝ) := by
  obtain ⟨Z,hQ,_,hg,⟨q⟩,hp⟩ := H.scalar_law hμ
  exact ⟨Z,q,hQ,hg,H.joint hQ q,fun _ hδ _ => H.strip hQ q hδ,hp⟩

end
end LSV.Calibration.V5

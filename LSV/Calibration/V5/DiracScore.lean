/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.MovingCover

/-!
# Dyadic score costs before taking limits, uniformly in the departure point
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

open Parabolic

variable {a : Field} {T δ : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}


def kernelGrad (a : Field) (δ x : ℝ) (w : Pt) :=
  ∫ y, start a x (w.1,y) * deriv (scalarScaledBump δ) (w.2-y)

theorem slope_eq (Q : ℝ → ProbabilityMeasure ℝ) {t : ℝ} {q : ℝ → ℝ}
    (hq : SliceLaw (Q t) q) (δ x : ℝ) :
    slope Q δ (t,x) = ∫ y, q y * deriv (scalarScaledBump δ) (x-y) := by
  simp only [slope,averageLaw,scalarMeasureConvolution,mul_one,hq.integral]

theorem start_measurable (ha : Measurable a) : Measurable (fun u : ℝ × Pt => start a u.1 u.2) :=
  (scalarSignedParametrix_measurable a ha).comp
    ((measurable_const.prodMk measurable_snd.fst).prodMk (measurable_fst.prodMk measurable_snd.snd))

theorem grad_measurable (ha : Measurable a) (δ : ℝ) :
    Measurable (fun u : ℝ × Pt => kernelGrad a δ u.1 u.2) := by
  have hd := (contDiff_infty_iff_deriv.mp (scalarScaledBump_smooth δ)).2.continuous.measurable
  have hm : Measurable (fun u : (ℝ × Pt) × ℝ =>
      start a u.1.1 (u.1.2.1,u.2) * deriv (scalarScaledBump δ) (u.1.2.2-u.2)) :=
    ((start_measurable ha).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))).mul
      (hd.comp (measurable_fst.snd.snd.sub measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem Elliptic.uniform_dirac_score (A : Elliptic a T) (hT : 0 < T) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a : Field} (H : Elliptic a T), A.SameBounds H →
      ∀ R : ℝ, 0 < R → 2*R^2 ≤ T → ∃ e : ℝ, 0 < e ∧
      ∀ δ ∈ Ioc (0:ℝ) e, ∀ x : ℝ,
      (∫⁻ w in band R ×ˢ univ, scoreCost p (start a x) (kernelGrad a δ x) w) ≤
        ENNReal.ofReal (K*(R^2/R^p)) := by
  obtain ⟨c,C,hc,hC,hG⟩ := A.uniform_transitions hT
  have hp' := zero_lt_one.trans hp
  have hu : 0 < 1/p := by positivity
  obtain ⟨θ,hθ',hθ₁⟩ := exists_between (by linarith : 1-1/p < 1)
  have hθ : 0 < θ := lt_trans (sub_pos.mpr ((div_lt_iff₀ hp').mpr (by linarith))) hθ'
  let γ := p-(p-1)/θ
  have hγ : 0 < γ := tail_exponent hp hθ'
  obtain ⟨d,L,hd,hd',hL,h⟩ := comparison_window hc hC hθ hθ₁
  obtain ⟨D,hD,hI⟩ := A.uniform_interior hT hp.le
  let J := rate D d p L θ
  have hJ : 0 < J := by unfold J rate; positivity
  refine ⟨J*bellMass c C γ*(1+(d/4)^2)/(2*(d/4)^3),by unfold bellMass; positivity,?_⟩
  intro a H heq R hR hT'
  have G := hG H heq
  have hr := mul_pos hd hR
  refine ⟨d*R,hr,?_⟩
  intro δ hδ x
  obtain ⟨Q,hQ,hq⟩ := G.laws x
  have hg : Continuous (slope Q δ) :=
    plain_continuous hQ.1 (contDiff_infty_iff_deriv.mp (scalarScaledBump_smooth δ)).2
      (bump_compact hδ.1).deriv
  have hm : Measurable (start a x) :=
    (start_measurable H.measurable).comp (measurable_const.prodMk measurable_id)
  have he : (∫⁻ w in band R ×ˢ univ, scoreCost p (start a x) (kernelGrad a δ x) w) =
      ∫⁻ w in band R ×ˢ univ, scoreCost p (start a x) (slope Q δ) w := by
    refine lintegral_congr_ae ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono ?_)
    rintro ⟨t,y⟩ hw
    have ht : t ∈ Ioc 0 T := ⟨(sq_pos_of_pos hR).trans_le hw.1.1,hw.1.2.trans hT'⟩
    simp only [scoreCost,kernelGrad,V5.slope_eq Q (hq t ht)]
  rw [he]
  refine cover_bound hc hC hγ hd hR hJ x (measurable_scoreCost hm hg.measurable) ?_
  intro z hz
  refine local_score G hR hT' x hz hd hd' (h G R hR hT') hL hp hθ hθ' hg hD ?_
  intro B hB hb
  have ht : 0 < z.1-(d*R)^2 := by
    have hh := mul_le_mul_of_nonneg_right hd' hR.le
    nlinarith [hz.1]
  refine hI H heq hQ hq hδ.1 hδ.2 hr ht (hz.2.trans hT') (div_pos hB hR) ?_
  intro t ht' y hy
  exact hb (t,y) ⟨ht',by linarith [(abs_le.mp hy).1],by linarith [(abs_le.mp hy).2]⟩

theorem Elliptic.dirac_score (H : Elliptic a T) (hT : 0 < T) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → 2*R^2 ≤ T → ∃ e : ℝ, 0 < e ∧
      ∀ δ ∈ Ioc (0:ℝ) e, ∀ x : ℝ,
      (∫⁻ w in band R ×ˢ univ, scoreCost p (start a x) (kernelGrad a δ x) w) ≤
        ENNReal.ofReal (K*(R^2/R^p)) := by
  obtain ⟨K,hK,h⟩ := H.uniform_dirac_score hT hp
  exact ⟨K,hK,h H H.same⟩

end
end LSV.Calibration.V5

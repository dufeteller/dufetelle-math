/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TaylorProbe
import LSV.Calibration.CIR.TaylorWindow

/-!
# Fractional flux bounds uniform in the starting point
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}

variable (H : Elliptic f T) {e : ℝ}

open V5 (start Transitions band slab slab_inner slab_time rate scoreCost measurable_scoreCost bell tail_exponent start_measurable)


open V5 (bellMass comparison_window cover_bound)
include H in
theorem uniform_dirac (hT : 0 < T) (hL₀ : 0 ≤ L)
    (hs : s ∈ Ioo (0:ℝ) 1) (hp : 1 < p) (hK : 0 < K) :
    ∃ d J : ℝ, 0 < d ∧ 0 < J ∧ ∀ {g : Field} (G₀ : Elliptic g T), H.SameBounds G₀ → (∀ t, SmoothDate g s L t) →
      ∀ R : ℝ, 0 < R → 2*R^2 ≤ T →
      ∀ e ∈ Ioc (0:ℝ) (1/8), ∀ k, ZeroTest k (d*R*e) K → ∀ x : ℝ,
      (∫⁻ w in band R ×ˢ univ, scoreCost p (start g x) (sample G₀ k (e^s) x) w) ≤
        ENNReal.ofReal (J*(R^2/R^p)) := by
  obtain ⟨c,C,hc,hC,hG⟩ := H.uniform_transitions hT
  have hp' := zero_lt_one.trans hp
  have hu : 0 < 1/p := by positivity
  obtain ⟨θ,hθ',hθ₁⟩ := exists_between (by linarith : 1-1/p < 1)
  have hθ : 0 < θ := lt_trans (sub_pos.mpr ((div_lt_iff₀ hp').mpr (by linarith))) hθ'
  let γ := p-(p-1)/θ
  have hγ : 0 < γ := tail_exponent hp hθ'
  obtain ⟨d,L,hd,hd',hL,h⟩ := comparison_window hc hC hθ hθ₁
  obtain ⟨D,hD,hi⟩ := uniform_estimate H hT hL₀ hs hp.le hK
  let J := rate D (d/2) p L θ
  have hd₂ := half_pos hd
  have hJ : 0 < J := by unfold J rate; positivity
  refine ⟨d/2,J*bellMass c C γ*(1+(d/2/4)^2)/(2*(d/2/4)^3),hd₂,
    by unfold bellMass; positivity,?_⟩
  intro g G₀ heq₀ hh R hR hT' e he k hk x
  have G := hG G₀ heq₀
  obtain ⟨Q,hQ,hq⟩ := G.laws x
  have hg := flux_bdd G₀ hQ.1 hk.smooth hk.compact (e^s)
  have hm : Measurable (start g x) :=
    (start_measurable G₀.measurable).comp (measurable_const.prodMk measurable_id)
  have heq : (∫⁻ w in band R ×ˢ univ, scoreCost p (start g x) (sample G₀ k (e^s) x) w) =
      ∫⁻ w in band R ×ˢ univ, scoreCost p (start g x) (flux Q G₀.coeff k (e^s)) w := by
    refine lintegral_congr_ae ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono ?_)
    rintro ⟨t,y⟩ hw
    have ht : t ∈ Ioc 0 T := ⟨(sq_pos_of_pos hR).trans_le hw.1.1,hw.1.2.trans hT'⟩
    simp only [scoreCost,sample,flux_eq G₀ Q hk.smooth hk.compact,(hq t ht).integral]
  rw [heq]
  refine cover_bound hc hC hγ hd₂ hR hJ x (measurable_scoreCost hm hg.meas) ?_
  intro z hz
  refine window G hR hT' x hz hd hd' (h G R hR hT') hL hp hθ hθ' hg hD ?_
  intro B hB hb
  have ht : 0 < z.1-(2*(d/2*R))^2 := by
    have hv := mul_le_mul_of_nonneg_right hd' hR.le
    have hu : 2*(d/2*R) < R := by linarith
    have hl := pow_lt_pow_left₀ hu (by positivity) (by decide : (2:ℕ) ≠ 0)
    exact sub_pos.mpr (hl.trans_le hz.1)
  refine hi G₀ heq₀ hh hQ hq ?_ hk he (mul_pos hd₂ hR) ht (hz.2.trans hT') (div_pos hB hR) hb
  intro t ht
  exact (scalarSignedParametrix_continuous_spatial g G₀.measurable G₀.lo G₀.hi T G₀.positive
    G₀.bounds G₀.K G₀.lip 0 t le_rfl ht.1 ht.2).comp (continuous_const.prodMk continuous_id)

include H in
theorem dirac (hT : 0 < T) (hh : ∀ t, SmoothDate f s L t) (hL₀ : 0 ≤ L)
    (hs : s ∈ Ioo (1/2:ℝ) 1) (hp : 1 < p) (hK : 0 < K) :
    ∃ d J : ℝ, 0 < d ∧ 0 < J ∧ ∀ R : ℝ, 0 < R → 2*R^2 ≤ T →
      ∀ e ∈ Ioc (0:ℝ) (1/8), ∀ k, ZeroTest k (d*R*e) K → ∀ x : ℝ,
      (∫⁻ w in band R ×ˢ univ, scoreCost p (start f x) (sample H k (e^s) x) w) ≤
        ENNReal.ofReal (J*(R^2/R^p)) := by
  obtain ⟨d,J,hd,hJ,h⟩ := uniform_dirac H hT hL₀ (s := s) ⟨by linarith [hs.1],hs.2⟩ hp hK
  exact ⟨d,J,hd,hJ,h H ⟨rfl,rfl,rfl⟩ hh⟩

end Morrey

end
end LSV.Calibration.CIR

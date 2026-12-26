import LSV.Calibration.CIR.TaylorFlow
import LSV.Calibration.CIR.InteriorFlux

/-!
# Scale-invariant bounds for convolutions of the price flux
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


def flux (Q : ℝ → ProbabilityMeasure ℝ) (a : Field) (k : ℝ → ℝ) (c : ℝ) : Field :=
  fun w => weighted Q a k w / c

theorem flux_bdd (hQ : Continuous Q) (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k)
    (c : ℝ) : Bdd (flux Q H.coeff k c) := by
  unfold flux
  simpa only [div_eq_mul_inv] using (weighted_bdd hQ hc hk H.coeff_bdd).mul (Bdd.const c⁻¹)

include H in
theorem estimate (hT : 0 < T) (h : ∀ t, SmoothDate f s L t) (hL : 0 ≤ L)
    (hs : s ∈ Ioo (1/2:ℝ) 1) (hp : 1 ≤ p) (hK : 0 < K) :
    ∃ D > 0, ∀ {Q : ℝ → ProbabilityMeasure ℝ} {q : Field} {z : Pt} {r B e : ℝ} {k : ℝ → ℝ},
      PriceEquation f T Q → (∀ t ∈ Ioc 0 T, SliceLaw (Q t) (fun y => q (t,y))) →
      (∀ t ∈ Ioc 0 T, Continuous (fun y => q (t,y))) →
      ZeroTest k (r*e) K → e ∈ Ioc (0:ℝ) (1/8) →
      0 < r → z.1-(2*r)^2 > 0 → z.1 ≤ T → 0 < B →
      (∀ w ∈ V5.slab z (2*r), q w ≤ B) →
      (∫ w in rect z (r/4), |flux Q H.coeff k (e^s) w|^p) ≤ D*r^3*(B/r)^p := by
  obtain ⟨C,hC,hh⟩ := local_modulus H hT ⟨hs.1.le,hs.2⟩
  obtain ⟨D,hD,hi⟩ := interior_flux (half_pos H.positive) (H.hi/2) ((H.K:ℝ)*√T) hp
  have ha := H.bounds 0 ⟨le_rfl,hT.le⟩ 0
  have hp' := H.positive.trans_le (ha.1.trans ha.2)
  have hf : 0 < fee H s C L K := by unfold fee charge; positivity
  refine ⟨D*(fee H s C L K)^p,by positivity,?_⟩
  intro Q q z r B e k hQ hl hc hk he hr hz hu hb hm
  obtain ⟨U,A,hv,hU⟩ := control H hQ hk hl hc h hL ⟨by linarith [hs.1],hs.2⟩ hC hK
    hr (by nlinarith) hu he hb (hh hQ hl hc hr hz hu hb hm)
  have he' := rpow_pos_of_pos he.1 s
  have heq := hi hU (by positivity)
  rw [hv] at heq
  exact scaled (weighted_bdd hQ.1 hk.smooth hk.compact H.coeff_bdd) hp hr he' hb hf heq

end Morrey

end
end LSV.Calibration.CIR

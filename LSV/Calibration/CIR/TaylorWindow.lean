/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MeasurableZoom
import LSV.Calibration.V5.DiracScore

/-!
# Local Gaussian compensation on nested price windows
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


variable {R θ D : ℝ}

theorem window {c C : ℝ} (G : Transitions f T c C) (hR : 0 < R)
    (hT : 2*R^2 ≤ T) (x : ℝ) (hz : z.1 ∈ band R) (hd : 0 < d) (hd' : d ≤ 1/4)
    (h : V5.Comparable f R d L θ) (hL : 0 < L) (hp : 1 < p) (hθ : 0 < θ)
    (hθ' : 1-1/p < θ)
    {g : Field} (hg : Bdd g) (hD : 0 < D)
    (hi : ∀ B > 0, (∀ w ∈ slab z (2*(d/2*R)), start f x w ≤ B/R) →
      (∫ w in rect z (d/2*R/4), |g w|^p) ≤ D*(d/2*R)^3*(B/R/(d/2*R))^p) :
    (∫⁻ w in rect z (d/2*R/4), scoreCost p (start f x) g w) ≤
      ENNReal.ofReal (rate D (d/2) p L θ * (R^2/R^p) * (bell c C R x z.2)^(p-(p-1)/θ)) := by
  obtain ⟨B,hb,hu,hh,he⟩ := G.local_height hR hT x hz hd hd' h
  have h₀ : 0 ≤ V5.charge p R B L θ := by unfold V5.charge; positivity
  obtain ⟨Q,_,hl⟩ := G.laws x
  have hj := on_compact (power_bdd hg (zero_lt_one.trans hp).le) (rect_compact z (d/2*R/4))
  have hv : (∫⁻ w in rect z (d/2*R/4), scoreCost p (start f x) g w) ≤
      ∫⁻ w in rect z (d/2*R/4), ENNReal.ofReal (V5.charge p R B L θ * |g w|^p) := by
    refine lintegral_mono_ae (((ae_restrict_mem (rect_compact z (d/2*R/4)).measurableSet).mono
      fun w hw => ?_))
    have hw' : w ∈ slab z (d*R) := by
      have hh' := slab_inner (mul_pos (half_pos hd) hR) z hw
      exact ⟨⟨by nlinarith [hh'.1.1,sq_nonneg (d*R)],hh'.1.2⟩,
        by linarith [hh'.2.1,mul_pos hd hR],by linarith [hh'.2.2,mul_pos hd hR]⟩
    have ht := slab_time hd' hd hz hw'
    have hw₀ : w.1 ∈ Ioc 0 T := ⟨(show 0 < 3/4*R^2 by positivity).trans_le ht.1,ht.2.trans hT⟩
    exact ENNReal.ofReal_le_ofReal (V5.charged hp hR hb hL hθ ((hl _ hw₀).pos w.2) (he w hw') _)
  rw [← ofReal_integral_eq_lintegral_ofReal (hj.const_mul _)
    (ae_of_all _ fun w => mul_nonneg h₀ (rpow_nonneg (abs_nonneg _) _)), integral_const_mul] at hv
  refine hv.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hi B hb (by rw [show 2*(d/2*R)=d*R by ring]; exact hh)) h₀).trans ?_))
  rw [V5.charge_eq hR (half_pos hd) hb hL]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hb.le hu (tail_exponent hp hθ').le)
    (by unfold rate; positivity)

end Morrey

end
end LSV.Calibration.CIR

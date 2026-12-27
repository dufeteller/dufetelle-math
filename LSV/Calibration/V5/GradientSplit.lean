/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.MeanDifferences

/-!
# A local oscillation estimate at a prescribed small scale
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


variable {m M d B : ℝ} {a : ℝ → ℝ} {f : Field}

def mass (r : ℝ) (f : Field) := ∫ z in cylinder r, f z^2

theorem cylinder_compact (r : ℝ) : IsCompact (cylinder r) :=
  isCompact_Icc.prod isCompact_Icc

theorem cylinder_box {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) : cylinder r ⊆ box (1/2) :=
  prod_mono (Icc_subset_Icc_left (neg_le_neg (by nlinarith : r^2 ≤ 1/2)))
    (Icc_subset_Icc (neg_le_neg hr') hr')

theorem split_mass {r D : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) (hf : Continuous f)
    {g : Field} (hg : Continuous g) {x : ℝ}
    (h : ∀ z ∈ cylinder r, (f z - g z - x)^2 ≤ D) :
    mass r (centered x f) ≤ 2*(energy (1/2) g + 2*r^3*D) := by
  have hc : Continuous (centered x f) := hf.sub continuous_const
  have hi := (hg.pow 2).continuousOn.integrableOn_compact (μ := volume) (box_compact (1/2))
  have hs := cylinder_box hr hr'
  have hj := hi.mono_set hs
  have : IsFiniteMeasure (volume.restrict (cylinder r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (cylinder_compact r).measure_lt_top⟩
  have he := integral_mono_ae ((hc.pow 2).continuousOn.integrableOn_compact (cylinder_compact r))
    ((hj.fun_add (integrable_const D)).const_mul 2)
    ((ae_restrict_mem (cylinder_compact r).measurableSet).mono fun z hz =>
      show (f z-x)^2 ≤ 2*(g z^2 + D) by nlinarith only [h z hz,sq_nonneg (f z-x-2*g z)])
  rw [integral_const_mul,integral_add hj (integrable_const _),setIntegral_const,
    cylinder_mass hr,smul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add_left (setIntegral_mono_set hi
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => @hs _)) _) (by norm_num))

theorem Flow.work_le (U : Flow) (hm : 0 < m) (ha : Bdd (frozen a))
    (hb : ∀ s ∈ time 1, a s ∈ Icc m M) (b : ℝ) :
    U.work a b ≤ (1+2*M^2)*energy 1 (centered b U.g) + 2*energy 1 (U.error (frozen a)) := by
  let G := centered b U.g
  let F := U.error (frozen a)
  have hi := (U.bg.center b).sq.on_box 1
  have hj := (U.error_bdd ha).sq.on_box 1
  have h (z : ℝ × ℝ) (hz : z ∈ box 1) : drift U a b z ^ 2 ≤ 2*(M^2*G z^2+F z^2) := by
    have hu := hb z.1 hz.1
    have hx : a z.1 ^ 2 ≤ M^2 := by gcongr; exact hm.le.trans hu.1; exact hu.2
    have he : drift U a b z = a z.1*G z + F z := by unfold drift G F centered error frozen; ring
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg (G z)),sq_nonneg (a z.1*G z - F z)]
  have he := integral_mono_ae ((drift_bdd U ha b).sq.on_box 1)
    (((hi.const_mul (M^2)).fun_add hj).const_mul 2)
    ((ae_restrict_mem (box_compact 1).measurableSet).mono h)
  rw [integral_const_mul,integral_add (hi.const_mul _) hj,integral_const_mul] at he
  unfold work energy
  linarith

theorem Flow.split (U : Flow) (ha : Bdd (frozen a)) (b : ℝ)
    (hB : 0 < B) (hψ : ∀ x, |ψ x| ≤ B ∧ |ψ₁ x| ≤ B ∧ |ψ₂ x| ≤ B ∧ |ψ₃ x| ≤ B)
    (hd : 0 < d) (hd' : d ≤ 1/16) :
    ∃ b' : ℝ, mass (d^5) (centered b' U.g) ≤
      2*(energy (1/2) (mean d 8 0 (centered b U.g)) +
        2*(d^5)^3 * (4^8 * (12*B^2*d^2*U.work a b))) := by
  let G := centered b U.g
  let A := mean d 8 0 G
  let c := G (0,0) - A (0,0)
  have hg : Continuous G := U.cg.sub continuous_const
  have hp := U.work_nonneg a b
  have he : centered (b+c) U.g = centered c G := by funext z; unfold G centered; ring
  refine ⟨b+c,?_⟩
  rw [he]
  refine split_mass (by positivity) ((pow_le_of_le_one hd.le (by linarith)
    (by decide : 5 ≠ 0)).trans (by linarith)) hg (mean_cont hg d 8 0) ?_
  intro z hz
  refine mean_low (w := (0,0)) hg (by positivity) 8 ?_
  intro j hj hj'
  have hs : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hs' : (j:ℝ) ≤ 8 := by exact_mod_cast hj'
  exact U.low ha b hB hψ hd (by linarith) (by nlinarith : d ≤ j*d) (by nlinarith) hz

end
end LSV.Calibration.V5.Parabolic

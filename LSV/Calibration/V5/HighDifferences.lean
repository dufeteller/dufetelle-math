/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Caccioppoli
import LSV.Calibration.V5.BoxTranslation

/-!
# Repeated spatial differences in the equation with frozen principal part
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


variable {m M h r R : ℝ} {a : ℝ → ℝ}

def frozen (a : ℝ → ℝ) : Field := fun z => a z.1

def high (h : ℝ) (n : ℕ) (f : Field) := (cut h)^[n] f

theorem frozen_error (U : Flow) (b h : ℝ) (a : ℝ → ℝ) :
    (U.increment b h).error (frozen a) = cut h (U.error (frozen a)) := by
  funext z
  simp only [Flow.error,Flow.increment,cut,shift,frozen]
  ring

theorem high_error {m : ℝ} (hm : 0 < m) (M : ℝ) (n : ℕ)
    (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ h ∈ Icc 0 d, ∀ U : Flow, ∀ b : ℝ,
      ∀ a : ℝ → ℝ, Bdd (frozen a) → (∀ t ∈ time R, a t ∈ Icc m M) →
      energy r (high h n (centered b U.g)) ≤
        C * (h^(2*n) * energy R (centered b U.g) + energy R (U.error (frozen a))) := by
  induction n generalizing R with
  | zero =>
    refine ⟨1,1,one_pos,one_pos,fun h _ U b a _ _ => ?_⟩
    simp only [high,Function.iterate_zero_apply,mul_zero,pow_zero,one_mul]
    exact ((U.bg.center b).energy_mono hrR.le).trans (le_add_of_nonneg_right (energy_nonneg _ _))
  | succ n ih =>
    obtain ⟨u,hru,huR⟩ := exists_between hrR
    obtain ⟨v,huv,hvR⟩ := exists_between huR
    obtain ⟨d,C,hd,hC,H⟩ := ih hru (huR.le.trans hR)
    let L := interior m M u v
    have hL : 0 < L := interior_pos hm M (hr.trans hru) huv
    refine ⟨min 1 (min d (R-v)), C*(4*L+4),by positivity,by positivity,?_⟩
    intro h hh U b a ha hb
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hh.2
    obtain ⟨hd',hr'⟩ := le_min_iff.mp h₂
    have hvh : v+h ≤ R := by linarith
    have hv := hr.trans (hru.trans huv)
    let W := U.increment b h
    have hi := H h ⟨hh.1,hd'⟩ W 0 a ha (fun t ht =>
      hb t ⟨(neg_le_neg huR.le).trans ht.1,ht.2⟩)
    have he : centered 0 W.g = cut h (centered b U.g) := by
      funext z
      simp only [centered,W,Flow.increment,cut,shift]
      ring
    rw [he,show cut h (centered b U.g) = W.g from
      he.symm.trans (by funext z; simp [centered])] at hi
    have hw : cut h (centered b U.g) = W.g := he.symm.trans (by funext z; simp [centered])
    rw [show high h (n+1) (centered b U.g) = high h n W.g by
      unfold high; rw [Function.iterate_succ_apply,hw]]
    have hc : energy u W.g ≤ L * (energy v W.u + energy v (W.error (frozen a))) :=
      W.caccioppoli hm (hr.trans hru) huv (hvR.le.trans hR) ha
        (fun z hz => hb _ ⟨(neg_le_neg hvR.le).trans hz.1.1,hz.1.2⟩)
    have hf : energy v (W.error (frozen a)) ≤ 4 * energy R (U.error (frozen a)) := by
      unfold W
      rw [frozen_error]
      exact cut_energy (U.error_bdd ha) hv hh.1 hvh
    have hg := ((W.error_bdd ha).energy_mono huv.le).trans hf
    have hu := U.increment_energy b hv hh.1 hvh
    have hl := hc.trans (mul_le_mul_of_nonneg_left (add_le_add hu hf) hL.le)
    have hp := pow_nonneg hh.1 (2*n)
    have hq := pow_le_one₀ hh.1 h₁ (n := 2*n)
    have hx := energy_nonneg R (centered b U.g)
    have hy := energy_nonneg R (U.error (frozen a))
    refine hi.trans ?_
    rw [mul_assoc C, Nat.mul_succ, pow_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    refine (add_le_add (mul_le_mul_of_nonneg_left hl hp) hg).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hq (mul_nonneg hL.le hy),
      mul_nonneg (mul_nonneg hp (sq_nonneg h)) hx,
      mul_nonneg hL.le (mul_nonneg (mul_nonneg hp (sq_nonneg h)) hx)]

end
end LSV.Calibration.V5.Parabolic

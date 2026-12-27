/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ProbeBudget
import LSV.Calibration.V5.UnitKernel

/-!
# Parabolic modulus of the smoothed gradient
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


def cylinder (r : ℝ) := time (r^2) ×ˢ space r

variable {B d h : ℝ} {a : ℝ → ℝ} {z : ℝ × ℝ}

theorem cylinder_mass {r : ℝ} (hr : 0 < r) : volume.real (cylinder r) = 2*r^3 := by
  change (volume.prod volume).real (Icc (-(r^2)) 0 ×ˢ Icc (-r) r) = _
  rw [measureReal_prod_prod,Real.volume_real_Icc,Real.volume_real_Icc,
    max_eq_left (by nlinarith : 0 ≤ 0- -(r^2)),max_eq_left (by linarith : 0 ≤ r- -r)]
  ring

theorem pair_sub (P Q : Probe) (U : Flow) (b t : ℝ) :
    pair (P.sub Q).k (centered b U.g) t =
    pair P.k (centered b U.g) t - pair Q.k (centered b U.g) t := by
  unfold pair
  erw [← integral_sub ((P.ck.mul (U.cx b t)).integrableOn_Icc (a := -1) (b := 1) (μ := volume))
    ((Q.ck.mul (U.cx b t)).integrableOn_Icc (a := -1) (b := 1) (μ := volume))]
  simp only [Probe.sub,Pi.mul_apply,sub_mul,space]

def Flow.work (U : Flow) (a : ℝ → ℝ) (b : ℝ) :=
  energy 1 (centered b U.g) + energy 1 (drift U a b)

theorem Flow.work_nonneg (U : Flow) (a : ℝ → ℝ) (b : ℝ) : 0 ≤ U.work a b :=
  add_nonneg (energy_nonneg _ _) (energy_nonneg _ _)

theorem Flow.low (U : Flow) (ha : Bdd (frozen a)) (b : ℝ)
    (hB : 0 < B) (hψ : ∀ x, |ψ x| ≤ B ∧ |ψ₁ x| ≤ B ∧ |ψ₂ x| ≤ B ∧ |ψ₃ x| ≤ B)
    (hd : 0 < d) (hd' : d ≤ 1/2) (hdh : d ≤ h) (hh : h ≤ 1/2)
    (hz : z ∈ cylinder (d^5)) :
    let F := smooth h (centered b U.g)
    (F z - F (0,0))^2 ≤ 12*B^2*d^2*U.work a b := by
  intro F
  have hp := hd.trans_le hdh
  have h₀ : d^5 ≤ 1/2 := (pow_le_of_le_one hd.le (by linarith) (by decide : 5 ≠ 0)).trans hd'
  have ht : z.1 ∈ time 1 := ⟨by nlinarith [hz.1.1,show 0 ≤ d^5 by positivity],hz.1.2⟩
  have hx : z.2 ∈ Icc (-1:ℝ) (1-h) :=
    ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hy : (0:ℝ) ∈ Icc (-1:ℝ) (1-h) := ⟨by norm_num,by linarith⟩
  let P := kernel h z.2 hp hx
  let Q := kernel h 0 hp hy
  have h₁ (x : ℝ) : |P.p x| ≤ B/d^3 := by
    change |ψ₂ ((x-z.2)/h)/h^3| ≤ _
    rw [abs_div,abs_of_pos (by positivity : 0 < h^3)]
    exact div_le_div₀ hB.le (hψ _).2.2.1 (by positivity) (by gcongr)
  have he : |z.2| ≤ d^5 := abs_le.mpr hz.2
  have h₂ (x : ℝ) : |(P.sub Q).k x| ≤ B*d^5/d^4 := by
    simpa only [P,Q,kernel,Probe.sub,pow_one] using
      kernel_difference (smooth_ψ.differentiable (by simp)) hB (fun y => (hψ y).2.1) he hd
        hdh (by linarith) x (by decide : 1 ≤ 3)
  have h₃ (x : ℝ) : |(P.sub Q).p x| ≤ B*d^5/d^4 :=
    kernel_difference (smooth_ψ₂.differentiable (by simp)) hB (fun y => (hψ y).2.2.2) he hd
      hdh (by linarith) x le_rfl
  have hs := U.average_change ha b (P.sub Q) h₂ h₃
  rw [pair_sub,show B*d^5/d^4 = B*d by field_simp] at hs
  have hm := U.time_change ha b P h₁ ht
  have ht' : -z.1 ≤ (d^5)^2 := by linarith [hz.1.1]
  have hw := energy_nonneg 1 (drift U a b)
  have hv := energy_nonneg 1 (centered b U.g)
  have hu := hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht' (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg (sq_nonneg _) hw))
  rw [show (d^5)^2 * 2 * ((B/d^3)^2 * energy 1 (drift U a b)) =
    2*B^2*d^4 * energy 1 (drift U a b) by field_simp] at hu
  have hl : d^4 ≤ d^2 := pow_le_pow_of_le_one hd.le (by linarith) (by decide)
  have hu' := hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*B^2)) hw)
  unfold F work
  rw [← Prod.mk.eta (p := z),smooth_eq _ _ _ _ hp hx,smooth_eq _ _ _ _ hp hy]
  change (pair P.k _ z.1 - pair Q.k _ 0)^2 ≤ _
  nlinarith only [hu',hs,mul_nonneg (by positivity : 0 ≤ B^2*d^2) hv,
    sq_nonneg (2*pair P.k (centered b U.g) 0 - pair P.k (centered b U.g) z.1 -
      pair Q.k (centered b U.g) 0)]

end
end LSV.Calibration.V5.Parabolic

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.LowOscillation

/-!
# Splitting a field into averaged high differences and smoothed translates
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


variable {f : Field} {d : ℝ}

def diffAt (d : ℝ) (n j : ℕ) (f : Field) (z : ℝ × ℝ) (s : ℝ) :=
  high (d*s) n f (z.1,z.2+(j:ℝ)*(d*s))

def mean (d : ℝ) (n j : ℕ) (f : Field) : Field := fun z =>
  ∫ s in Icc (0:ℝ) 1, ψ s * diffAt d n j f z s

theorem diffAt_succ (n j : ℕ) (z : ℝ × ℝ) (s : ℝ) :
    diffAt d (n+1) j f z s = diffAt d n j f z s - diffAt d n (j+1) f z s := by
  simp only [diffAt,high,Function.iterate_succ_apply',cut,shift,Nat.cast_add,Nat.cast_one]
  rw [add_mul,one_mul,add_assoc]

theorem diffAt_cont (hf : Continuous f) (d : ℝ) (n j : ℕ) :
    Continuous (Function.uncurry (diffAt d n j f)) := by
  induction n generalizing j with
  | zero =>
    exact hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.add
      (continuous_const.mul (continuous_const.mul continuous_snd))))
  | succ n ih =>
    change Continuous (fun z : (ℝ × ℝ) × ℝ => diffAt d (n+1) j f z.1 z.2)
    simp only [diffAt_succ]
    exact (ih j).sub (ih (j+1))

theorem diffAt_cont_s (hf : Continuous f) (d : ℝ) (n j : ℕ) (z : ℝ × ℝ) :
    Continuous (fun s => ψ s * diffAt d n j f z s) :=
  smooth_ψ.continuous.mul ((diffAt_cont hf d n j).comp (continuous_const.prodMk continuous_id))

theorem mean_cont (hf : Continuous f) (d : ℝ) (n j : ℕ) : Continuous (mean d n j f) := by
  change Continuous (fun z => mean d n j f z)
  simp only [mean,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z s => ψ s * diffAt d n j f z s)
    ((smooth_ψ.continuous.comp continuous_snd).mul (diffAt_cont hf d n j)) 0 1

theorem mean_succ (hf : Continuous f) (d : ℝ) (n j : ℕ) (z : ℝ × ℝ) :
    mean d (n+1) j f z = mean d n j f z - mean d n (j+1) f z := by
  simp only [mean,diffAt_succ,mul_sub]
  exact integral_sub (diffAt_cont_s hf d n j z).integrableOn_Icc
    (diffAt_cont_s hf d n (j+1) z).integrableOn_Icc

theorem mean_zero (d : ℝ) (j : ℕ) (f : Field) : mean d 0 j f = smooth (j*d) f := by
  funext z
  simp only [mean,diffAt,high,Function.iterate_zero_apply,smooth,mul_assoc]

theorem mean_start (d : ℝ) (f : Field) (z : ℝ × ℝ) : mean d 0 0 f z = f z := by
  rw [mean_zero]
  simp only [smooth,Nat.cast_zero,zero_mul,add_zero,Prod.mk.eta,integral_mul_const,kernel_unit,one_mul]

/-- Every translate except the initial one is a smoothed value with a positive scale. -/
theorem mean_low {z w : ℝ × ℝ} {D : ℝ} (hf : Continuous f) (hD : 0 ≤ D) (n : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      (smooth (j*d) f z - smooth (j*d) f w)^2 ≤ D) :
    ((f z - mean d n 0 f z) - (f w - mean d n 0 f w))^2 ≤ 4^n * D := by
  have he (m : ℕ) (j : ℕ) (hj : 1 ≤ j) (hn : j+m ≤ n) :
      (mean d m j f z - mean d m j f w)^2 ≤ 4^m * D := by
    induction m generalizing j with
    | zero => simpa only [mean_zero,pow_zero,one_mul] using h j hj (by omega)
    | succ m ih =>
      rw [mean_succ hf,mean_succ hf _ _ _ w,pow_succ (4:ℝ) m]
      nlinarith only [ih j hj (by omega),ih (j+1) (by omega) (by omega),
        sq_nonneg ((mean d m j f z - mean d m j f w) +
          (mean d m (j+1) f z - mean d m (j+1) f w))]
  suffices ∀ m ≤ n, ((f z - mean d m 0 f z) - (f w - mean d m 0 f w))^2 ≤ 4^m * D from
    this n le_rfl
  intro m
  induction m with
  | zero => intro; simpa [mean_start] using hD
  | succ m ih =>
    intro hm
    rw [mean_succ hf,mean_succ hf _ _ _ w,pow_succ (4:ℝ) m,zero_add]
    nlinarith only [ih (by omega),he m 1 le_rfl (by omega),
      sq_nonneg (((f z - mean d m 0 f z) - (f w - mean d m 0 f w)) -
        (mean d m 1 f z - mean d m 1 f w))]

theorem mean_energy {r B C : ℝ} (hf : Continuous f) (n : ℕ)
    (hB : ∀ s, |ψ s| ≤ B)
    (hh : ∀ s ∈ Icc (0:ℝ) 1, energy r (high (d*s) n f) ≤ C) :
    energy r (mean d n 0 f) ≤ B^2 * C := by
  let G (z : (ℝ × ℝ) × ℝ) := diffAt d n 0 f z.1 z.2
  have hc : Continuous G := diffAt_cont hf d n 0
  have hi : Integrable (fun z => G z^2) ((volume.restrict (box r)).prod
      (volume.restrict (Icc 0 1))) := by
    rw [Measure.prod_restrict]
    exact (hc.pow 2).continuousOn.integrableOn_compact ((box_compact r).prod isCompact_Icc)
  have he (z : ℝ × ℝ) : (mean d n 0 f z)^2 ≤ B^2 * ∫ s in Icc (0:ℝ) 1, G (z,s)^2 := by
    let P (s : ℝ) := ψ s * G (z,s)
    have hp : Continuous P := diffAt_cont_s hf d n 0 z
    have hg : Continuous (fun s => G (z,s)) := hc.comp (continuous_const.prodMk continuous_id)
    have hs := square_integral_le_mass_mul_square (volume.restrict (Icc 0 1)) P
      ((memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mpr (hp.pow 2).integrableOn_Icc)
    rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
      ENNReal.toReal_ofReal zero_le_one,one_mul] at hs
    refine hs.trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae (hp.pow 2).integrableOn_Icc
      ((hg.pow 2).integrableOn_Icc.const_mul _) (ae_of_all _ fun s => ?_)
    change (ψ s * G (z,s))^2 ≤ B^2 * G (z,s)^2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hB s).trans (le_abs_self B))) (sq_nonneg _)
  have h := integral_mono_ae ((mean_cont hf d n 0).pow 2 |>.continuousOn.integrableOn_compact
    (box_compact r)) (hi.integral_prod_left.const_mul (B^2)) (ae_of_all _ he)
  rw [integral_const_mul,← integral_prod _ hi,integral_prod_symm _ hi] at h
  have hh' := integral_mono_ae hi.integral_prod_right (integrable_const C)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => by
      simpa only [G,diffAt,Nat.cast_zero,zero_mul,add_zero,Prod.mk.eta,energy] using hh s hs)
  rw [integral_const, Measure.real, Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal zero_le_one,one_smul] at hh'
  exact h.trans (mul_le_mul_of_nonneg_left hh' (sq_nonneg _))

end
end LSV.Calibration.V5.Parabolic

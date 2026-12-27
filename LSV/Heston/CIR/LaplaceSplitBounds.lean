/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Pointwise comparisons, integrability and a uniform bound for the CIR Laplace integral. -/
open MeasureTheory Set
set_option autoImplicit false
namespace LSV.HestonPreparation
noncomputable section

def laplaceKernel (c d ν s : ℝ) : ℝ :=
  (1+c*s)^(-ν)*Real.exp (-(d*s/(1+c*s)))

theorem laplace_kernel_nonnegative (c d ν s : ℝ) (hc : 0<c) (hs : 0<s) :
    0≤laplaceKernel c d ν s := by
  unfold laplaceKernel
  positivity

theorem laplace_argument_small (c d s : ℝ) (hc : 0<c) (hd : 0<d)
    (hs : 0<s) (hsmall : s≤1/c) : d*s/2≤d*s/(1+c*s) := by
  have hcl : c*s≤1 := by
    have hh := (le_div_iff₀ hc).mp hsmall
    nlinarith only [hh]
  exact div_le_div_of_nonneg_left (mul_nonneg hd.le hs.le) (by positivity) (by linarith)

theorem laplace_argument_large (c d s : ℝ) (hc : 0<c) (hd : 0<d)
    (hs : 0<s) (hlarge : 1/c≤s) : d/(2*c)≤d*s/(1+c*s) := by
  have hcl : 1≤c*s := by
    have hh := (div_le_iff₀ hc).mp hlarge
    nlinarith only [hh]
  apply (div_le_div_iff₀ (show 0<2*c by positivity) (show 0<1+c*s by positivity)).2
  nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hcl)]

theorem laplace_kernel_small_bound (c d ν s : ℝ) (hc : 0<c) (hd : 0<d)
    (hν : 0≤ν) (hs : 0<s) (hsmall : s≤1/c) :
    laplaceKernel c d ν s≤Real.exp (-(d*s/2)) := by
  unfold laplaceKernel
  have hbase : 1≤1+c*s := by linarith [mul_nonneg hc.le hs.le]
  have hp : (1+c*s)^(-ν)≤1 := by
    simpa using Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<1 by norm_num) hbase (by linarith : -ν≤0)
  have ha := laplace_argument_small c d s hc hd hs hsmall
  have he := Real.exp_le_exp.mpr (neg_le_neg ha)
  calc
    _ ≤ 1*Real.exp (-(d*s/(1+c*s))) := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ ≤ _ := by simpa using he

theorem laplace_kernel_large_bound (c d ν s : ℝ) (hc : 0<c) (hd : 0<d)
    (hν : 0≤ν) (hs : 0<s) (hlarge : 1/c≤s) :
    laplaceKernel c d ν s ≤ (c*s)^(-ν)*Real.exp (-(d/(2*c))) := by
  unfold laplaceKernel
  have hp := Real.rpow_le_rpow_of_nonpos (mul_pos hc hs)
    (show c*s≤1+c*s by linarith) (show -ν≤0 by linarith)
  have he := Real.exp_le_exp.mpr (neg_le_neg (laplace_argument_large c d s hc hd hs hlarge))
  exact mul_le_mul hp he (Real.exp_pos _).le (Real.rpow_nonneg (mul_nonneg hc.le hs.le) _)

theorem laplace_tail_power_factorization (c ν p s : ℝ) (hc : 0<c) (hs : 0<s) :
    s^(p-1)*(c*s)^(-ν) = c^(-ν)*s^(p-ν-1) := by
  rw [Real.mul_rpow hc.le hs.le]
  calc
    _ = c^(-ν)*(s^(p-1)*s^(-ν)) := by ring
    _ = _ := by rw [← Real.rpow_add hs, show p - 1 + -ν = p - ν - 1 by ring]

-- Upper envelope used after evaluating the tail integral.
theorem power_exponential_maximum (p u : ℝ) (hp : 0<p) (hu : 0<u) :
    u^p*Real.exp (-u) ≤ p^p*Real.exp (-p) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hp)
  rw [Real.log_div hu.ne' hp.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hp.le
  have heq : p*(u/p-1)=u-p := by field_simp [hp.ne']
  rw [heq] at hm
  have hlog : Real.log u*p-u≤Real.log p*p-p := by nlinarith only [hm]
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.rpow_def_of_pos hu,Real.rpow_def_of_pos hp,←Real.exp_add,←Real.exp_add]
  simpa only [sub_eq_add_neg] using he

-- Scale the integrable Euler kernel before evaluating its integral.
theorem gamma_scaled_integrable (p d : ℝ) (hp : 0<p) (hd : 0<d) :
    IntegrableOn (fun s : ℝ => s^(p-1)*Real.exp (-(d*s))) (Ioi 0) := by
  let kernel := fun x : ℝ => Real.exp (-x) * x ^ (p - 1)
  have hc : IntegrableOn (fun s : ℝ => kernel (d * s)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff kernel 0 hd).2 (by
      simpa only [mul_zero, kernel] using Real.GammaIntegral_convergent hp)
  refine IntegrableOn.congr_fun (hc.const_mul (d ^ (p - 1))⁻¹) ?_ measurableSet_Ioi
  intro s hs
  change 0 < s at hs
  dsimp [kernel]
  rw [Real.mul_rpow hd.le hs.le]
  have hpow := (Real.rpow_pos_of_pos hd (p - 1)).ne'
  calc
    (d ^ (p - 1))⁻¹ * (Real.exp (-(d * s)) * (d ^ (p - 1) * s ^ (p - 1))) =
        ((d ^ (p - 1))⁻¹ * d ^ (p - 1)) * (s ^ (p - 1) * Real.exp (-(d * s))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hpow, one_mul]

-- All premises of the two comparison integrals are discharged. The final
-- uniform-in-c simplification is a separate scalar calculation below.
theorem laplace_integral_split_bound (c d ν p : ℝ) (hc : 0<c) (hd : 0<d)
    (hp : 0<p) (hpν : p<ν) :
    let f := fun s : ℝ => s^(p-1)*laplaceKernel c d ν s
    IntegrableOn f (Ioi 0) ∧
      (∫ s in Ioi 0,f s) ≤ (1/(d/2))^p*Real.Gamma p +
        c^(-ν)*Real.exp (-(d/(2*c)))*(-(1/c)^(p-ν)/(p-ν)) := by
  intro f
  let r : ℝ := 1/c
  let g := fun s : ℝ => s^(p-1)*Real.exp (-(d/2*s))
  let C := c^(-ν)*Real.exp (-(d/(2*c)))
  let h := fun s : ℝ => C*s^(p-ν-1)
  have hr : 0<r := by dsimp [r]; positivity
  have hν : 0≤ν := by linarith
  have hC : 0≤C := by dsimp [C]; positivity
  have hfm : Measurable f := by dsimp [f,laplaceKernel]; fun_prop
  have hgi : IntegrableOn g (Ioi 0) := gamma_scaled_integrable p (d/2) hp (by linarith)
  have hhi : IntegrableOn h (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (show p-ν-1 < -1 by linarith) hr).const_mul C
  have hs : Ioc 0 r ⊆ Ioi (0:ℝ) := fun _ hz => hz.1
  have hgs := hgi.mono_set hs
  have hf0 : ∀ s : ℝ, 0<s → 0≤f s := by
    intro s hs
    exact mul_nonneg (Real.rpow_nonneg hs.le _) (laplace_kernel_nonnegative c d ν s hc hs)
  have hfs_bound : ∀ s ∈ Ioc 0 r, f s ≤ g s := by
    intro s hs
    dsimp [f,g]
    have hb := laplace_kernel_small_bound c d ν s hc hd hν hs.1 hs.2
    rw [show d/2*s=d*s/2 by ring]
    exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hs.1.le (p-1))
  have hfl_bound : ∀ s ∈ Ioi r, f s ≤ h s := by
    intro s hs
    have hs0 : 0<s := hr.trans hs
    have hb := laplace_kernel_large_bound c d ν s hc hd hν hs0 hs.le
    calc
      f s ≤ s^(p-1)*((c*s)^(-ν)*Real.exp (-(d/(2*c)))) :=
        mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hs0.le _)
      _ = h s := by
        dsimp [h,C]
        rw [←mul_assoc,laplace_tail_power_factorization c ν p s hc hs0]
        ring
  have hfs : IntegrableOn f (Ioc 0 r) := by
    apply hgs.mono' hfm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hf0 s hs.1)] using hfs_bound s hs
  have hfl : IntegrableOn f (Ioi r) := by
    apply hhi.mono' hfm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hf0 s (hr.trans hs))] using hfl_bound s hs
  have hu : Ioc 0 r ∪ Ioi r = Ioi (0:ℝ) := Ioc_union_Ioi_eq_Ioi hr.le
  have hdis : Disjoint (Ioc 0 r) (Ioi r) := by
    refine Set.disjoint_left.mpr ?_
    intro s hs hl
    exact (not_lt_of_ge hs.2) hl
  refine ⟨?_,?_⟩
  · rw [←hu,integrableOn_union]
    exact ⟨hfs,hfl⟩
  have hs' := setIntegral_mono_on hfs hgs measurableSet_Ioc hfs_bound
  have hl' := setIntegral_mono_on hfl hhi measurableSet_Ioi hfl_bound
  have hg' : (∫ s in Ioc 0 r,g s)≤∫ s in Ioi 0,g s := by
    apply setIntegral_mono_set hgi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt (mem_Ioi.mp hs)) _) (Real.exp_pos _).le
    · exact ae_of_all _ (fun _ hx => hs hx)
  have hgamma : (∫ s in Ioi 0,g s)=(1/(d/2))^p*Real.Gamma p :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi hp (by linarith)
  have htail : (∫ s in Ioi r,h s)=C*(-r^(p-ν)/(p-ν)) := by
    dsimp [h]
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (show p-ν-1 < -1 by linarith) hr]
    rw [show p-ν-1+1=p-ν by ring]
  rw [←hu,setIntegral_union hdis measurableSet_Ioi hfs hfl]
  have H := add_le_add (hs'.trans hg') hl'
  rw [hgamma,htail] at H
  simpa only [r,C] using H

-- Complete the algebra of the tail without another improper-integral proof.
theorem laplace_tail_normalization (c d ν p : ℝ) (hc : 0<c) (hd : 0<d)
    (hpν : p<ν) :
    c^(-ν)*Real.exp (-(d/(2*c)))*(-(1/c)^(p-ν)/(p-ν)) =
      (2/d)^p*((d/(2*c))^p*Real.exp (-(d/(2*c))))/(ν-p) := by
  have hpow : c^(-ν)*(1/c)^(p-ν)=c^(-p) := by
    rw [one_div,←Real.rpow_neg_eq_inv_rpow c (p-ν),←Real.rpow_add hc]
    congr 1 <;> ring
  have hscale : (2/d)^p*(d/(2*c))^p=c^(-p) := by
    rw [←Real.mul_rpow (show 0≤2/d by positivity) (show 0≤d/(2*c) by positivity)]
    rw [show (2/d)*(d/(2*c))=1/c by field_simp [hd.ne',hc.ne']]
    rw [one_div,Real.rpow_neg_eq_inv_rpow]
  calc
    _ = (c^(-ν)*(1/c)^(p-ν))*Real.exp (-(d/(2*c)))/(ν-p) := by
      field_simp [show p-ν≠0 by linarith,show ν-p≠0 by linarith] <;> ring
    _ = _ := by rw [hpow,←hscale]; ring

theorem laplace_integral_uniform_bound (c d ν p : ℝ) (hc : 0<c) (hd : 0<d)
    (hp : 0<p) (hpν : p<ν) :
    IntegrableOn (fun s : ℝ=>s^(p-1)*laplaceKernel c d ν s) (Ioi 0) ∧
      (∫ s in Ioi 0, s^(p-1)*laplaceKernel c d ν s) ≤
        (2/d)^p*(Real.Gamma p+p^p*Real.exp (-p)/(ν-p)) := by
  obtain ⟨hi,hb⟩:=laplace_integral_split_bound c d ν p hc hd hp hpν
  refine ⟨hi,?_⟩
  have he := power_exponential_maximum p (d/(2*c)) hp (by positivity)
  have hscale := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (show 0≤2/d by positivity) p)
  have ht := div_le_div_of_nonneg_right hscale (show 0≤ν-p by linarith)
  rw [laplace_tail_normalization c d ν p hc hd hpν,
    show 1/(d/2)=2/d by ring] at hb
  calc
    _ ≤ _ := hb
    _ ≤ (2/d)^p*Real.Gamma p+(2/d)^p*(p^p*Real.exp (-p))/(ν-p) := add_le_add_right ht _
    _ = _ := by ring

end
end LSV.HestonPreparation

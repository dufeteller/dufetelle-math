import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! v1.0 B3: pointwise estimates in the two parts of the Laplace integral.
No claim that integrability/Tonelli has already been formalized. -/
open MeasureTheory Set
set_option autoImplicit false
namespace LSV.HestonPreparation
noncomputable section

def laplaceKernel (c d ν λ : ℝ) : ℝ :=
  (1+c*λ)^(-ν)*Real.exp (-(d*λ/(1+c*λ)))

theorem laplace_kernel_nonnegative (c d ν λ : ℝ) (hc : 0<c) (hλ : 0<λ) :
    0≤laplaceKernel c d ν λ := by
  unfold laplaceKernel
  positivity

theorem laplace_argument_small (c d λ : ℝ) (hc : 0<c) (hd : 0<d)
    (hλ : 0<λ) (hsmall : λ≤1/c) : d*λ/2≤d*λ/(1+c*λ) := by
  have hcl : c*λ≤1 := by
    have hh := (le_div_iff₀ hc).mp hsmall
    nlinarith only [hh]
  exact div_le_div_of_nonneg_left (mul_nonneg hd.le hλ.le) (by positivity) (by linarith)

theorem laplace_argument_large (c d λ : ℝ) (hc : 0<c) (hd : 0<d)
    (hλ : 0<λ) (hlarge : 1/c≤λ) : d/(2*c)≤d*λ/(1+c*λ) := by
  have hcl : 1≤c*λ := by
    have hh := (div_le_iff₀ hc).mp hlarge
    nlinarith only [hh]
  apply (div_le_div_iff₀ (show 0<2*c by positivity) (show 0<1+c*λ by positivity)).2
  nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hcl)]

theorem laplace_kernel_small_bound (c d ν λ : ℝ) (hc : 0<c) (hd : 0<d)
    (hν : 0≤ν) (hλ : 0<λ) (hsmall : λ≤1/c) :
    laplaceKernel c d ν λ≤Real.exp (-(d*λ/2)) := by
  unfold laplaceKernel
  have hbase : 1≤1+c*λ := by linarith [mul_nonneg hc.le hλ.le]
  have hp : (1+c*λ)^(-ν)≤1 := by
    simpa using Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<1 by norm_num) hbase (by linarith : -ν≤0)
  have ha := laplace_argument_small c d λ hc hd hλ hsmall
  have he := Real.exp_le_exp.mpr (neg_le_neg ha)
  calc
    _ ≤ 1*Real.exp (-(d*λ/(1+c*λ))) := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ ≤ _ := by simpa using he

theorem laplace_kernel_large_bound (c d ν λ : ℝ) (hc : 0<c) (hd : 0<d)
    (hν : 0≤ν) (hλ : 0<λ) (hlarge : 1/c≤λ) :
    laplaceKernel c d ν λ ≤ (c*λ)^(-ν)*Real.exp (-(d/(2*c))) := by
  unfold laplaceKernel
  have hp := Real.rpow_le_rpow_of_nonpos (mul_pos hc hλ)
    (show c*λ≤1+c*λ by linarith) (show -ν≤0 by linarith)
  have he := Real.exp_le_exp.mpr (neg_le_neg (laplace_argument_large c d λ hc hd hλ hlarge))
  exact mul_le_mul hp he (Real.exp_pos _).le (Real.rpow_nonneg (mul_nonneg hc.le hλ.le) _)

theorem laplace_tail_power_factorization (c ν p λ : ℝ) (hc : 0<c) (hλ : 0<λ) :
    λ^(p-1)*(c*λ)^(-ν) = c^(-ν)*λ^(p-ν-1) := by
  rw [Real.mul_rpow hc.le hλ.le]
  calc
    _ = c^(-ν)*(λ^(p-1)*λ^(-ν)) := by ring
    _ = _ := by rw [← Real.rpow_add hλ]; congr 2; ring

-- Upper envelope used after evaluating the tail integral.
theorem power_exponential_maximum (p u : ℝ) (hp : 0<p) (hu : 0<u) :
    u^p*Real.exp (-u) ≤ p^p*Real.exp (-p) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hp)
  rw [Real.log_div hu.ne' hp.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hp.le
  have heq : p*(u/p-1)=u-p := by field_simp [hp.ne'] <;> ring
  rw [heq] at hm
  have hlog : Real.log u*p-u≤Real.log p*p-p := by nlinarith only [hm]
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.rpow_def_of_pos hu,Real.rpow_def_of_pos hp,←Real.exp_add,←Real.exp_add]
  simpa only [sub_eq_add_neg] using he

-- B3: the scaled Gamma integral is nonzero, so it cannot be the
-- conventionally zero integral of a nonintegrable function.
theorem gamma_scaled_integrable (p d : ℝ) (hp : 0<p) (hd : 0<d) :
    IntegrableOn (fun λ : ℝ => λ^(p-1)*Real.exp (-(d*λ))) (Ioi 0) := by
  by_contra hn
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi hp hd
  rw [integral_undef hn] at he
  have hpos : 0<(1/d)^p*Real.Gamma p :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos hp)
  linarith

-- All premises of the two comparison integrals are discharged. The final
-- uniform-in-c simplification is a separate scalar calculation below.
theorem laplace_integral_split_bound (c d ν p : ℝ) (hc : 0<c) (hd : 0<d)
    (hp : 0<p) (hpν : p<ν) :
    let f := fun λ : ℝ => λ^(p-1)*laplaceKernel c d ν λ
    IntegrableOn f (Ioi 0) ∧
      (∫ λ in Ioi 0,f λ) ≤ (1/(d/2))^p*Real.Gamma p +
        c^(-ν)*Real.exp (-(d/(2*c)))*(-(1/c)^(p-ν)/(p-ν)) := by
  intro f
  let r : ℝ := 1/c
  let g := fun λ : ℝ => λ^(p-1)*Real.exp (-(d/2*λ))
  let C := c^(-ν)*Real.exp (-(d/(2*c)))
  let h := fun λ : ℝ => C*λ^(p-ν-1)
  have hr : 0<r := by dsimp [r]; positivity
  have hν : 0≤ν := by linarith
  have hC : 0≤C := by dsimp [C]; positivity
  have hfm : Measurable f := by dsimp [f,laplaceKernel]; fun_prop
  have hgi : IntegrableOn g (Ioi 0) := gamma_scaled_integrable p (d/2) hp (by linarith)
  have hhi : IntegrableOn h (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (show p-ν-1 < -1 by linarith) hr).const_mul C
  have hs : Ioc 0 r ⊆ Ioi (0:ℝ) := fun _ hz => hz.1
  have hgs := hgi.mono_set hs
  have hf0 : ∀ λ : ℝ, 0<λ → 0≤f λ := by
    intro λ hλ
    exact mul_nonneg (Real.rpow_nonneg hλ.le _) (laplace_kernel_nonnegative c d ν λ hc hλ)
  have hfs_bound : ∀ λ ∈ Ioc 0 r, f λ ≤ g λ := by
    intro λ hλ
    dsimp [f,g]
    have hb := laplace_kernel_small_bound c d ν λ hc hd hν hλ.1 hλ.2
    rw [show d/2*λ=d*λ/2 by ring]
    exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hλ.1.le (p-1))
  have hfl_bound : ∀ λ ∈ Ioi r, f λ ≤ h λ := by
    intro λ hλ
    have hλ0 : 0<λ := hr.trans hλ
    have hb := laplace_kernel_large_bound c d ν λ hc hd hν hλ0 hλ.le
    calc
      f λ ≤ λ^(p-1)*((c*λ)^(-ν)*Real.exp (-(d/(2*c)))) :=
        mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hλ0.le _)
      _ = h λ := by
        dsimp [h,C]
        rw [←mul_assoc,laplace_tail_power_factorization c ν p λ hc hλ0]
        ring
  have hfs : IntegrableOn f (Ioc 0 r) := by
    apply hgs.mono' hfm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with λ hλ
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hf0 λ hλ.1)] using hfs_bound λ hλ
  have hfl : IntegrableOn f (Ioi r) := by
    apply hhi.mono' hfm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with λ hλ
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hf0 λ (hr.trans hλ))] using hfl_bound λ hλ
  have hu : Ioc 0 r ∪ Ioi r = Ioi (0:ℝ) := Ioc_union_Ioi_eq_Ioi hr.le
  have hdis : Disjoint (Ioc 0 r) (Ioi r) := by
    refine Set.disjoint_left.mpr ?_
    intro λ hs hl
    exact (not_lt_of_ge hs.2) hl
  refine ⟨?_,?_⟩
  · rw [←hu,integrableOn_union]
    exact ⟨hfs,hfl⟩
  have hs' := setIntegral_mono_on hfs hgs measurableSet_Ioc hfs_bound
  have hl' := setIntegral_mono_on hfl hhi measurableSet_Ioi hfl_bound
  have hg' : (∫ λ in Ioc 0 r,g λ)≤∫ λ in Ioi 0,g λ := by
    apply setIntegral_mono_set hgi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with λ hλ
      dsimp [g]; positivity
    · exact ae_of_all _ (fun λ hλ=>hs hλ)
  have hgamma : (∫ λ in Ioi 0,g λ)=(1/(d/2))^p*Real.Gamma p :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi hp (by linarith)
  have htail : (∫ λ in Ioi r,h λ)=C*(-r^(p-ν)/(p-ν)) := by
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
    rw [show (2/d)*(d/(2*c))=1/c by field_simp [hd.ne',hc.ne'] <;> ring]
    rw [one_div,Real.rpow_neg_eq_inv_rpow]
  calc
    _ = (c^(-ν)*(1/c)^(p-ν))*Real.exp (-(d/(2*c)))/(ν-p) := by
      field_simp [show p-ν≠0 by linarith,show ν-p≠0 by linarith] <;> ring
    _ = _ := by rw [hpow,←hscale]; ring

theorem laplace_integral_uniform_bound (c d ν p : ℝ) (hc : 0<c) (hd : 0<d)
    (hp : 0<p) (hpν : p<ν) :
    IntegrableOn (fun λ : ℝ=>λ^(p-1)*laplaceKernel c d ν λ) (Ioi 0) ∧
      (∫ λ in Ioi 0, λ^(p-1)*laplaceKernel c d ν λ) ≤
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
    _ ≤ (2/d)^p*Real.Gamma p+(2/d)^p*(p^p*Real.exp (-p))/(ν-p) := add_le_add_left ht _
    _ = _ := by ring

end
end LSV.HestonPreparation

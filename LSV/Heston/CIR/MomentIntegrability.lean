/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.BoundedQuantitativeGronwall
import LSV.Heston.CIR.LaplaceSplitBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Fubini and integrability of CIR moments at a fixed regularization index. -/
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.HestonPreparation
noncomputable section

private theorem real_rpow_measurable (p : ℝ) : Measurable (fun x : ℝ => x ^ p) := by
  let f := fun x : ℝ => Real.exp (Real.log x * p)
  have hf : Measurable f := (Real.measurable_log.mul_const p).exp
  have hm : Measurable (fun x : ℝ => if x < 0 then f x * Real.cos (p * Real.pi)
      else if x = 0 then (if p = 0 then 1 else 0) else f x) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) (hf.mul_const _)
      (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const hf)
  convert hm using 1
  funext x
  by_cases hx : x < 0
  · exact (Real.rpow_def_of_neg hx p).trans (ite_eq_left hx).symm
  · rw [ite_eq_right hx, Real.rpow_def_of_nonneg (le_of_not_gt hx)]

-- Fubini bridge for a nonnegative measurable kernel on the positive half-line.
theorem positive_kernel_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ → ℝ) (G : Ω → ℝ)
    (hm : Measurable (Function.uncurry f))
    (hf : ∀ x freq, 0<freq → 0≤f x freq)
    (hi : ∀ x, IntegrableOn (f x) (Ioi 0))
    (hG : Integrable G μ) (hb : ∀ x, (∫ freq in Ioi 0,f x freq)≤G x) :
    Integrable (Function.uncurry f) (μ.prod (volume.restrict (Ioi 0))) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have he (x : Ω) : (∫ freq, ‖f x freq‖ ∂ν) = ∫ freq,f x freq ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with freq hfreq
    exact Real.norm_of_nonneg (hf x freq hfreq)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ hi,?_⟩
  apply hG.mono' (hm.norm.stronglyMeasurable.integral_prod_right' (ν:=ν)).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖∫ freq, ‖f x freq‖ ∂ν‖ ≤ G x
  rw [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _)),he x]
  exact hb x

theorem gamma_kernel_product {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Ω→ℝ) (p : ℝ)
    (hp : 0<p) (hY : ∀ x,0<Y x) (hm : Measurable Y)
    (hi : Integrable (fun x=>(1/Y x)^p) μ) :
    Integrable (fun w : Ω×ℝ=>w.2^(p-1)*Real.exp (-(Y w.1*w.2)))
      (μ.prod (volume.restrict (Ioi 0))) := by
  apply positive_kernel_integrable μ (fun x freq=>freq^(p-1)*Real.exp (-(Y x*freq)))
    (fun x=>Real.Gamma p*(1/Y x)^p)
  · exact ((real_rpow_measurable (p - 1)).comp measurable_snd).mul (((hm.comp measurable_fst).mul measurable_snd).neg.exp)
  · intro x freq hfreq; positivity
  · intro x; exact gamma_scaled_integrable p (Y x) hp (hY x)
  · exact hi.const_mul _
  · intro x; rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp (hY x),mul_comm]

theorem laplace_kernel_product {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (D : Ω→ℝ) (c ν p : ℝ)
    (hc : 0<c) (hp : 0<p) (hpν : p<ν) (hD : ∀ x,0<D x)
    (hm : Measurable D) (hi : Integrable (fun x=>(2/D x)^p) μ) :
    Integrable (fun w : Ω×ℝ=>w.2^(p-1)*laplaceKernel c (D w.1) ν w.2)
      (μ.prod (volume.restrict (Ioi 0))) := by
  apply positive_kernel_integrable μ (fun x freq=>freq^(p-1)*laplaceKernel c (D x) ν freq)
    (fun x=>(2/D x)^p*(Real.Gamma p+p^p*Real.exp (-p)/(ν-p)))
  · unfold laplaceKernel Function.uncurry
    exact ((real_rpow_measurable (p - 1)).comp measurable_snd).mul
      (((real_rpow_measurable (-ν)).comp (measurable_const.add (measurable_snd.const_mul c))).mul
        ((((hm.comp measurable_fst).mul measurable_snd).div
          (measurable_const.add (measurable_snd.const_mul c))).neg.exp))
  · intro x freq hfreq
    exact mul_nonneg (Real.rpow_nonneg hfreq.le _) (laplace_kernel_nonnegative c (D x) ν freq hc hfreq)
  · intro x; exact (laplace_integral_uniform_bound c (D x) ν p hc (hD x) hp hpν).1
  · exact hi.mul_const _
  · intro x; exact (laplace_integral_uniform_bound c (D x) ν p hc (hD x) hp hpν).2

-- The Laplace comparison implies the inverse-moment bound with the exact
-- exponent p<ν. Inputs hiY/hiD are NOT assumed uniformly bounded in n.
theorem inverse_moment_from_laplace {Ω : Type*} [MeasurableSpace Ω]
    (μ₀ μt : Measure Ω) [IsFiniteMeasure μ₀] [IsFiniteMeasure μt]
    (Y D : Ω→ℝ) (c ν p : ℝ) (hc : 0<c) (hp : 0<p) (hpν : p<ν)
    (hY : ∀ x,0<Y x) (hD : ∀ x,0<D x) (hmY : Measurable Y) (hmD : Measurable D)
    (hiY : Integrable (fun x=>(1/Y x)^p) μt)
    (hiD : Integrable (fun x=>(2/D x)^p) μ₀)
    (hcomp : ∀ freq>0, (∫ x,Real.exp (-(Y x*freq)) ∂μt) ≤
      ∫ x,laplaceKernel c (D x) ν freq ∂μ₀) :
    Real.Gamma p*(∫ x,(1/Y x)^p ∂μt) ≤
      (Real.Gamma p+p^p*Real.exp (-p)/(ν-p))*(∫ x,(2/D x)^p ∂μ₀) := by
  let σ : Measure ℝ := volume.restrict (Ioi 0)
  let F : Ω→ℝ→ℝ := fun x freq=>freq^(p-1)*Real.exp (-(Y x*freq))
  let G : Ω→ℝ→ℝ := fun x freq=>freq^(p-1)*laplaceKernel c (D x) ν freq
  let K := Real.Gamma p+p^p*Real.exp (-p)/(ν-p)
  have hF : Integrable (Function.uncurry F) (μt.prod σ) := gamma_kernel_product μt Y p hp hY hmY hiY
  have hG : Integrable (Function.uncurry G) (μ₀.prod σ) := laplace_kernel_product μ₀ D c ν p hc hp hpν hD hmD hiD
  have hmid : (∫ freq,∫ x,F x freq ∂μt ∂σ)≤∫ freq,∫ x,G x freq ∂μ₀ ∂σ := by
    apply integral_mono_ae hF.integral_prod_right hG.integral_prod_right
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with freq hfreq
    dsimp [F,G]
    rw [integral_const_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hcomp freq hfreq) (Real.rpow_nonneg hfreq.le _)
  rw [←integral_integral_swap hF,←integral_integral_swap hG] at hmid
  have hleft : (∫ x,∫ freq,F x freq ∂σ ∂μt)=Real.Gamma p*(∫ x,(1/Y x)^p ∂μt) := by
    calc
      _ = ∫ x,Real.Gamma p*(1/Y x)^p ∂μt := by
        apply integral_congr_ae; apply ae_of_all; intro x
        exact (Real.integral_rpow_mul_exp_neg_mul_Ioi hp (hY x)).trans (mul_comm _ _)
      _ = _ := integral_const_mul _ _
  have hright : (∫ x,∫ freq,G x freq ∂σ ∂μ₀)≤K*(∫ x,(2/D x)^p ∂μ₀) := by
    rw [←integral_const_mul]
    apply integral_mono_ae hG.integral_prod_left (hiD.const_mul K)
    exact ae_of_all _ (fun x=>by
      change (∫ freq, G x freq ∂σ) ≤ K * (2 / D x) ^ p
      rw [mul_comm K]; exact (laplace_integral_uniform_bound c (D x) ν p hc (hD x) hp hpν).2)
  rw [hleft] at hmid
  exact hmid.trans hright


-- Uniform in the outer index: B is merely a fixed-index boundedness witness.
theorem positive_moment_gronwall (M : ℝ→ℝ) (T C B m0 : ℝ)
    (hT : 0<T) (hC : 0≤C) (hB : 0≤B) (hm0 : 0≤m0)
    (hm : Measurable M) (hbd : ∀ t∈Icc 0 T,0≤M t ∧ M t≤B)
    (he : ∀ t∈Icc 0 T,M t≤m0+C*(∫ s in Ioc 0 t,1+M s)) :
    ∀ t∈Icc 0 T,M t≤(1+m0)*Real.exp (C*T) := by
  have h := bounded_le_of_integral_gronwall (fun t=>1+M t) T C (1+B) (1+m0)
    hC (by linarith) (by linarith) (measurable_const.add hm)
    (fun t ht=>⟨by linarith [(hbd t ht).1],by linarith [(hbd t ht).2]⟩)
    (fun t ht=>by linarith [he t ht])
  intro t ht
  have ht' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC)
  exact (show M t≤1+M t by linarith).trans ((h t ht).trans (mul_le_mul_of_nonneg_left ht' (by linarith)))

-- B5: isolate ε times the time-integrated inverse-square moment.
theorem integrated_inverse_defect_bound (κ θ ξ ε α T N1 Nα m0 mT J : ℝ)
    (hκ : 0<κ) (hθ : 0<θ) (hε : 0≤ε) (hT : 0≤T)
    (hmT : 0≤mT) (hJ : 0≤J)
    (he : ε*mT-ε*m0≤ -κ*θ*J+κ*ε*T*N1+ξ^2*ε^α*T*Nα) :
    J≤(ε*m0+κ*ε*T*N1+ξ^2*ε^α*T*Nα)/(κ*θ) := by
  apply (le_div_iff₀ (mul_pos hκ hθ)).mpr
  nlinarith only [he,mul_nonneg hε hmT]

end
end LSV.HestonPreparation

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Estimates.EntropySourceAlgebra
import LSV.Heston.Estimates.EntropyTransfer
import Foundations.MeasureTheory.StrongWeightedProducts
import Mathlib.Tactic

/-! Fixed-regulation transfer of the actual source fields. Do not apply
this lemma to the outer Heston sequence with a second inverse moment. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV.HestonPreparation
noncomputable section

theorem source_K_identity (ξ ρ y ε q : ℝ) (hq : 0<q) (hq2 : q^2=y+ε) :
    ρ*(-ξ*y/(2*q^3))+ρ*(ξ/q)/2=ρ*(ξ*ε/(2*q^3)) := by
  have he : q^2-y=ε := by linarith
  field_simp [hq.ne']
  nlinarith only [congrArg (fun x : ℝ=>ρ*ξ*x) he]

theorem source_driftRem_identity (κ θ ξ y ε q : ℝ)
    (hξ : 0<ξ) (hy : 0<y) (hq : 0<q) (hq2 : q^2=y+ε) :
    (κ*θ/y-κ-ξ^2/(2*q^2))/(ξ/q)-(-ξ*y/(2*q^3))=
      κ*(θ-y)*q/(ξ*y)-ξ*ε/(2*q^3) := by
  have he : q^2-y=ε := by linarith
  field_simp [hξ.ne',hy.ne',hq.ne']
  nlinarith only [congrArg (fun x : ℝ=>ξ^2*y*x) he]

-- Fixed n: the common Gaussian envelope supplies an L² multiplier budget
-- on the periodic j-family. Every h_j is the centered ACTUAL coefficient.
theorem fixed_reg_weighted_transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (pn hn : ℕ→Ω→ℝ) (p h G : Ω→ℝ) (C B : ℝ)
    (hC : 0≤C) (hG : ∀ᵐx∂μ,0≤G x)
    (hpn : ∀n,Integrable (pn n) μ) (hp : Integrable p μ)
    (hhn : ∀n,AEStronglyMeasurable (hn n) μ) (hh : AEStronglyMeasurable h μ)
    (hpp : ∀n,∀ᵐx∂μ,0≤pn n x)
    (hhae : ∀ᵐx∂μ,Tendsto (fun n=>hn n x) atTop (𝓝 (h x)))
    (hGi : ∀n,Integrable (fun x=>G x*pn n x) μ)
    (hGb : ∀n,(∫x,G x*pn n x ∂μ)≤B)
    (hdom : ∀n,∀ᵐx∂μ,(hn n x)^2≤C*G x)
    (hpt : Tendsto (fun n=>∫x,|pn n x-p x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x=>h x*p x) μ ∧
      (∀n,Integrable (fun x=>hn n x*pn n x) μ) ∧
      Tendsto (fun n=>∫x,|hn n x*pn n x-h x*p x| ∂μ) atTop (𝓝 0) := by
  have hd (n : ℕ) : ∀ᵐx∂μ,‖(hn n x)^2*pn n x‖≤C*(G x*pn n x) := by
    filter_upwards [hpp n,hdom n] with x hx hb
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) hx)]
    nlinarith only [mul_le_mul_of_nonneg_right hb hx]
  have hi (n : ℕ) : Integrable (fun x=>(hn n x)^2*pn n x) μ :=
    ((hGi n).const_mul C).mono' (((hhn n).pow 2).mul (hpn n).aestronglyMeasurable) (hd n)
  have hb (n : ℕ) : (∫x,(hn n x)^2*pn n x ∂μ)≤C*B := by
    have hb' := integral_mono_ae (hi n) ((hGi n).const_mul C)
      ((hd n).mono (fun x hx=>(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hx)))
    rw [integral_const_mul] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_left (hGb n) hC)
  apply weighted_products_from_strong_L1 pn hn p h 2 (C*B) (by norm_num)
    hpn hp hhn hh hpp hhae _ _ hpt
  · intro n
    simpa only [Real.rpow_two,sq_abs] using hi n
  · intro n
    simpa only [Real.rpow_two,sq_abs] using hb n

-- A tail estimate with limit 0 gives the required eventual bound without
-- choosing a new density or subsequence.
theorem eventual_integral_upper (a : ℕ→ℝ) (b B : ℝ) (hb : b≤B)
    (h : Tendsto a atTop (𝓝 b)) : ∀ᶠ n in atTop,a n≤B+1 := by
  have hlt : b<B+1 := by linarith
  exact (h.eventually (gt_mem_nhds hlt)).mono (fun _ hx=>hx.le)

-- The endpoint r=1 only requires the first conditional inverse moment.
-- This is the numerical margin needed for all 1<ν, including ν=1.01.
theorem core_inverse_exponent_margin (ν : ℝ) (hν : 1<ν) :
    let h := (1+ν)/2
    let B := (1+ν/h)/2
    1<h ∧ h<ν ∧ 1<B ∧ h*B<ν := by
  dsimp only
  have hh : 1<(1+ν)/2 := by linarith
  have hlt : (1+ν)/2<ν := by linarith
  have hb := admissible_inverse_holder ν ((1+ν)/2) hh.le hlt
  exact ⟨hh,hlt,hb.1,hb.2.1⟩

-- Hölder in the tilted fibre can be bounded by a global fixed-n
-- second ratio moment and a fourth log-X derivative moment.
theorem Hx_weighted_square_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P w L : Ω→ℝ) (hP : Measurable P) (hw : Measurable w) (hL : Measurable L)
    (hP0 : ∀ᵐx∂μ,0≤P x) (hw0 : ∀ᵐx∂μ,0≤w x)
    (hw2 : Integrable (fun x=>P x*(w x)^2) μ)
    (hL4 : Integrable (fun x=>P x*(L x)^4) μ) :
    Integrable (fun x=>P x*(w x*(L x)^2)) μ ∧
    (∫x,P x*(w x*(L x)^2) ∂μ)≤
      (∫x,P x*(w x)^2 ∂μ)^((1:ℝ)/2)*
      (∫x,P x*(L x)^4 ∂μ)^((1:ℝ)/2) := by
  have hc : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hi : Integrable (fun x=>P x*((L x)^2)^(2:ℝ)) μ := by
    simpa only [Real.rpow_two, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using hL4
  have h := weighted_holder_integral_bound P w (fun x=>(L x)^2) 2 2 hc hP hw
    (hL.pow_const 2) hP0 hw0 (ae_of_all _ (fun _=>sq_nonneg _))
    (by simpa only [Real.rpow_two] using hw2) hi
  simpa only [Real.rpow_two,show (2:ℕ)*2=4 by decide,←pow_mul] using h

end
end LSV.HestonPreparation

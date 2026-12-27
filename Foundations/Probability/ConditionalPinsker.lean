/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Conditional Pinsker for the density fibres in Chapter 15. -/

open MeasureTheory Set Filter Real InformationTheory
noncomputable section
namespace LSV.CommonMarginal

/-- Bernoulli relative entropy bounds twice the squared mass discrepancy.
The masses being compared may vanish even when the reference is positive. -/
theorem binary_pinsker {u w : ℝ} (hu : u ∈ Icc 0 1) (hw : w ∈ Ioo 0 1) :
    2*(u-w)^2 ≤ w*klFun (u/w)+(1-w)*klFun ((1-u)/(1-w)) := by
  have hw₀ : 0 < w := hw.1
  have hw₁ : 0 < 1-w := sub_pos.mpr hw.2
  let f := fun x : ℝ => w*klFun (x/w)+(1-w)*klFun ((1-x)/(1-w))-2*(x-w)^2
  let g := fun x : ℝ => log (x/w)-log ((1-x)/(1-w))-4*(x-w)
  have hc : Continuous f := by unfold f; fun_prop
  have hf (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g x) x := by
    have d₁ := ((hasDerivAt_klFun (div_pos hx.1 hw₀).ne').comp x ((hasDerivAt_id x).div_const w)).const_mul w
    have d₂ := ((hasDerivAt_klFun (div_pos (sub_pos.mpr hx.2) hw₁).ne').comp x
      (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).div_const (1-w))).const_mul (1-w)
    have d₃ := (((hasDerivAt_id x).sub_const w).pow 2).const_mul 2
    have e := (d₁.add d₂).sub d₃
    convert e using 1 <;> try rfl
    dsimp [g]
    field_simp [hw₀.ne',hw₁.ne']
    ring
  have hg (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g (1/x+1/(1-x)-4) x := by
    have d₁ := ((hasDerivAt_id x).div_const w).log (div_pos hx.1 hw₀).ne'
    have d₂ := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).div_const (1-w)).log
      (div_pos (sub_pos.mpr hx.2) hw₁).ne'
    have d₃ := ((hasDerivAt_id x).sub_const w).const_mul 4
    have e := (d₁.sub d₂).sub d₃
    convert e using 1 <;> try rfl
    simp only [id_eq, Pi.sub_apply]
    field_simp [hw₀.ne',hw₁.ne',hx.1.ne',(sub_pos.mpr hx.2).ne']
    ring
  have hv : ConvexOn ℝ (Icc 0 1) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := g) (f'' := fun x => 1/x+1/(1-x)-4)
      (convex_Icc 0 1) hc.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hf x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hg x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hden : 0 < x*(1-x) := mul_pos hx.1 (sub_pos.mpr hx.2)
      apply (mul_nonneg_iff_of_pos_right hden).mp
      field_simp [hx.1.ne',(sub_pos.mpr hx.2).ne']
      nlinarith only [sq_nonneg (2*x-1)]
  have gzero : g w = 0 := by simp [g, hw₀.ne',hw₁.ne']
  have dz : HasDerivAt f 0 w := gzero ▸ hf w hw
  have hoff : derivWithin f (Ioi w) w = 0 :=
    dz.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi w)
  have hm := hv.isMinOn_of_rightDeriv_eq_zero (by rwa [interior_Icc]) hoff hu
  have fzero : f w = 0 := by simp [f,hw₀.ne',hw₁.ne',klFun_one]
  rw [fzero] at hm
  exact sub_nonneg.mp hm

/-- Log-sum on any reference measure for a positive reference density.
Only integrability of the two masses and the KL integrand is needed. -/
theorem log_sum_density {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (p q : Y → ℝ) (ip : Integrable p μ) (iq : Integrable q μ)
    (hp : ∀ᵐ y ∂μ, 0 ≤ p y) (hq : ∀ᵐ y ∂μ, 0 < q y)
    (ik : Integrable (fun y => q y*klFun (p y/q y)) μ) :
    (∫ y, q y ∂μ)*klFun ((∫ y, p y ∂μ)/(∫ y, q y ∂μ)) ≤
      ∫ y, q y*klFun (p y/q y) ∂μ := by
  let u := ∫ y, p y ∂μ
  let w := ∫ y, q y ∂μ
  have hu : 0 ≤ u := integral_nonneg_of_ae hp
  have hw : 0 ≤ w := integral_nonneg_of_ae (hq.mono (fun _ h => h.le))
  change w*klFun (u/w) ≤ _
  rcases hw.eq_or_lt with he | hw
  · rw [← he,zero_mul]
    exact integral_nonneg_of_ae ((hp.and hq).mono (fun y h =>
      mul_nonneg h.2.le (klFun_nonneg (div_nonneg h.1 h.2.le))))
  rcases hu.eq_or_lt with he | hu
  · have hh := (integral_eq_zero_iff_of_nonneg_ae hp ip).1 he.symm
    rw [← he,zero_div,klFun_zero,mul_one]
    exact le_of_eq (integral_congr_ae (hh.mono (fun y h => by
      change p y = 0 at h
      rw [h,zero_div,klFun_zero,mul_one]))).symm
  let c := u/w
  have hc : 0 < c := div_pos hu hw
  have hpt (y : Y) (hp : 0 ≤ p y) (hq : 0 < q y) :
      q y*klFun c + log c*(p y-c*q y) ≤ q y*klFun (p y/q y) := by
    have hde : q y*klFun (p y/q y) - (q y*klFun c + log c*(p y-c*q y)) =
        (c*q y)*klFun ((p y/q y)/c) := by
      rcases hp.eq_or_lt with h | hp
      · rw [← h,zero_div,zero_div,klFun_zero,klFun_apply]
        ring
      rw [klFun_apply,klFun_apply,klFun_apply,log_div (div_pos hp hq).ne' hc.ne']
      field_simp [hq.ne',hc.ne']
      ring
    apply sub_nonneg.mp
    rw [hde]
    exact mul_nonneg (mul_nonneg hc.le hq.le) (klFun_nonneg (div_nonneg (div_nonneg hp hq.le) hc.le))
  have il := (iq.mul_const (klFun c)).add ((ip.sub (iq.const_mul c)).const_mul (log c))
  have hh := integral_mono_ae il ik ((hp.and hq).mono (fun y h => hpt y h.1 h.2))
  have ja : Integrable (fun y => q y*klFun c) μ := iq.mul_const _
  have jb : Integrable (fun y => log c*(p y-c*q y)) μ := (ip.sub (iq.const_mul c)).const_mul _
  change (∫ y, q y*klFun c + log c*(p y-c*q y) ∂μ) ≤ _ at hh
  rw [integral_add ja jb,integral_mul_const,integral_const_mul] at hh
  have js : Integrable (fun y => c*q y) μ := iq.const_mul c
  rw [integral_sub ip js,integral_const_mul] at hh
  change w*klFun c + log c*(u-c*w) ≤ _ at hh
  rwa [show c*w = u from div_mul_cancel₀ _ hw.ne',sub_self,mul_zero,add_zero] at hh

/-- Conditional Pinsker with the book's constant. The reference density is
positive almost everywhere and the compared density may have zeros. -/
theorem conditional_pinsker {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (p q : Y → ℝ) (hm : Measurable p) (hm' : Measurable q)
    (ip : Integrable p μ) (iq : Integrable q μ)
    (hp : ∀ᵐ y ∂μ, 0 ≤ p y) (hq : ∀ᵐ y ∂μ, 0 < q y)
    (mp : ∫ y, p y ∂μ = 1) (mq : ∫ y, q y ∂μ = 1)
    (ir : Integrable (fun y => p y*log (p y/q y)) μ) :
    (∫ y, |p y-q y| ∂μ)^2 ≤ 2*(∫ y, p y*log (p y/q y) ∂μ) := by
  let A := {y | q y ≤ p y}
  let u := ∫ y in A, p y ∂μ
  let w := ∫ y in A, q y ∂μ
  have hA : MeasurableSet A := measurableSet_le hm' hm
  have ep : (∫ y in Aᶜ, p y ∂μ) = 1-u := by
    have h := integral_add_compl hA ip
    rw [mp] at h
    linarith
  have eq : (∫ y in Aᶜ, q y ∂μ) = 1-w := by
    have h := integral_add_compl hA iq
    rw [mq] at h
    linarith
  have hpA := ae_restrict_of_ae hp (s := A)
  have hqA := ae_restrict_of_ae hq (s := A)
  have hpB := ae_restrict_of_ae hp (s := Aᶜ)
  have hqB := ae_restrict_of_ae hq (s := Aᶜ)
  have hu : u ∈ Icc 0 1 := ⟨integral_nonneg_of_ae hpA,by linarith [integral_nonneg_of_ae hpB]⟩
  have hw : w ∈ Icc 0 1 :=
    ⟨integral_nonneg_of_ae (hqA.mono fun _ h => h.le),by linarith [integral_nonneg_of_ae (hqB.mono fun _ h => h.le)]⟩
  let K := fun y => q y*klFun (p y/q y)
  have ee : K =ᵐ[μ] fun y => p y*log (p y/q y)+q y-p y := by
    filter_upwards [hq] with y hy
    dsimp [K]
    rw [klFun_apply]
    have h : q y*(p y/q y) = p y := mul_div_cancel₀ _ hy.ne'
    calc
      _ = (q y*(p y/q y))*log (p y/q y)+q y-q y*(p y/q y) := by ring
      _ = _ := by rw [h]
  have iK : Integrable K μ := ((ir.add iq).sub ip).congr ee.symm
  have eK : (∫ y, K y ∂μ) = ∫ y, p y*log (p y/q y) ∂μ := by
    have ja : Integrable (fun y => p y*log (p y/q y)+q y) μ := ir.add iq
    rw [integral_congr_ae ee,integral_sub ja ip,integral_add ir iq,mp,mq,add_sub_cancel_right]
  have hnon : 0 ≤ ∫ y, p y*log (p y/q y) ∂μ := by
    rw [← eK]
    exact integral_nonneg_of_ae ((hp.and hq).mono (fun y h =>
      mul_nonneg h.2.le (klFun_nonneg (div_nonneg h.1 h.2.le))))
  have eL : (∫ y, |p y-q y| ∂μ) = 2*(u-w) := by
    have ia : Integrable (fun y => |p y-q y|) μ := (ip.sub iq).abs
    rw [← integral_add_compl hA ia]
    have h₁ : (∫ y in A, |p y-q y| ∂μ) = u-w := by
      rw [← integral_sub ip.integrableOn iq.integrableOn]
      exact integral_congr_ae ((ae_restrict_mem hA).mono (fun y h => abs_of_nonneg (sub_nonneg.mpr h)))
    have h₂ : (∫ y in Aᶜ, |p y-q y| ∂μ) = (1-w)-(1-u) := by
      rw [← eq,← ep,← integral_sub iq.integrableOn ip.integrableOn]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hA.compl] with y hy
      exact abs_sub_comm (p y) (q y) ▸ abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hy))
    rw [h₁,h₂]
    ring
  rw [eL]
  have mass_zero (s : Set Y) (hs : (∫ y in s, q y ∂μ)=0) : (∫ y in s, p y ∂μ)=0 := by
    have hn := (ae_restrict_of_ae hq (s := s))
    have hz := (integral_eq_zero_iff_of_nonneg_ae (hn.mono (fun _ h => h.le)) iq.integrableOn).mp hs
    have he : (fun y => p y) =ᵐ[μ.restrict s] (fun _ => 0) := by
      filter_upwards [hz,hn] with y hz hn
      change q y = 0 at hz
      exact False.elim (hn.ne' hz)
    rw [integral_congr_ae he,integral_zero]
  rcases hw.1.eq_or_lt with hw₀ | hw₀
  · have hu₀ := mass_zero A hw₀.symm
    change u = 0 at hu₀
    rw [hu₀,← hw₀,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rcases hw.2.eq_or_lt with hw₁ | hw₁
  · have hu₁ := mass_zero Aᶜ (by rw [eq,hw₁,sub_self])
    rw [ep,sub_eq_zero] at hu₁
    rw [← hu₁,hw₁,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have h₁ := log_sum_density p q ip.integrableOn iq.integrableOn hpA hqA iK.integrableOn
  have h₂ := log_sum_density p q ip.integrableOn iq.integrableOn hpB hqB iK.integrableOn
  rw [ep,eq] at h₂
  have hz := binary_pinsker hu ⟨hw₀,hw₁⟩
  have hh := integral_add_compl hA iK
  rw [eK] at hh
  change w*klFun (u/w) ≤ (∫ y in A, K y ∂μ) at h₁
  change (1-w)*klFun ((1-u)/(1-w)) ≤ (∫ y in Aᶜ, K y ∂μ) at h₂
  nlinarith only [h₁,h₂,hz,hh]

end LSV.CommonMarginal

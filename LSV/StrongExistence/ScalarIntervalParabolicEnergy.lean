/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarIntervalDivergencePairing
import LSV.StrongExistence.ScalarTwoPairEnergy
import LSV.ScalarEnergyBoundaryTrace

/-! Energy identity for cumulative laws with a spatial divergence
flux on a finite interval. -/

open MeasureTheory Set Filter
open scoped ENNReal Interval ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 6500000

namespace LSV

/-- An energy identity from the spatial weak equation and the
almost-everywhere absolutely continuous sections. All test extensions
are justified by the spatial primitive formula. -/
theorem scalar_interval_parabolic_energy
    (T l r : ℝ) (hT : 0 < T) (hlr : l ≤ r)
    (F D A B : ℝ × ℝ → ℝ)
    (hF : Measurable F) (hD : Measurable D) (hA : Measurable A) (hB : Measurable B)
    (hFb : ∀ z, |F z| ≤ 1) :
    let κ := volume.restrict (Ioc 0 T)
    let ξ := volume.restrict (Ioc l r)
    let E := fun t => ∫ x, (F (t,x))^2 ∂ξ
    Continuous E →
    MemLp D 2 (κ.prod ξ) → MemLp A 2 (κ.prod ξ) → MemLp B 2 (κ.prod ξ) →
    (∀ᵐ t ∂κ, ∃ c : ℝ, (fun x => F (t,x)) =ᵐ[ξ] fun x => c+∫ y in x..r, -D (t,y)) →
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, (F (t,x)-F (s,x))*φ x ∂ξ) =
          -(∫ z : ℝ × ℝ, B z*φ z.2 + A z*deriv φ z.2 ∂(volume.restrict (Ioc s t)).prod ξ)) →
    ∀ t ∈ Icc 0 T, E t-E 0 =
      2*∫ s in 0..t, -(∫ x, B (s,x)*F (s,x) ∂ξ) - ∫ x, A (s,x)*D (s,x) ∂ξ := by
  intro κ ξ E hE hD₂ hA₂ hB₂ hRep hEq
  let J := Ioc l r
  let S := (Ioc (0 : ℝ) T) ×ˢ J
  have hSm : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hm : κ.prod ξ = ((volume : Measure ℝ).prod volume).restrict S :=
    Measure.prod_restrict _ _
  have hF₂ : MemLp F 2 (κ.prod ξ) :=
    MemLp.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using hFb z))
  let V := S.indicator (fun z => -B z)
  let W := S.indicator F
  let V' := S.indicator (fun z => -A z)
  let W' := S.indicator D
  have hV : MemLp V 2 (volume.prod volume) := (memLp_indicator_iff_restrict hSm).mpr (hm ▸ hB₂.neg)
  have hW : MemLp W 2 (volume.prod volume) := (memLp_indicator_iff_restrict hSm).mpr (hm ▸ hF₂)
  have hV' : MemLp V' 2 (volume.prod volume) := (memLp_indicator_iff_restrict hSm).mpr (hm ▸ hA₂.neg)
  have hW' : MemLp W' 2 (volume.prod volume) := (memLp_indicator_iff_restrict hSm).mpr (hm ▸ hD₂)
  have hGood : ∀ᵐ u ∂κ, MemLp (fun x => D (u,x)) 2 ξ ∧
      ∃ c : ℝ, (fun x => F (u,x)) =ᵐ[ξ] fun x => c+∫ y in x..r, -D (u,y) := by
    filter_upwards [hD₂.integrable_sq.prod_right_ae,hRep] with u hu hrep
    exact ⟨(memLp_two_iff_integrable_sq
      (hD.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hu,hrep⟩
  have hGood' := (ae_restrict_iff' measurableSet_Ioc).mp hGood
  have hFs (u : ℝ) : MemLp (fun x => F (u,x)) 2 ξ :=
    MemLp.of_bound (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hFb (u,x)))
  let P := fun s u => (∫ x,V (s,x)*W (u,x)) + ∫ x,V' (s,x)*W' (u,x)
  have hP (s u : ℝ) (hs : s ∈ Ioc 0 T) (hu : u ∈ Ioc 0 T) :
      P s u = -(∫ x, B (s,x)*F (u,x) ∂ξ) - ∫ x,A (s,x)*D (u,x) ∂ξ := by
    dsimp only [P]
    have hId (v w : ℝ × ℝ → ℝ) :
        (∫ x,S.indicator (fun z => -v z) (s,x)*S.indicator w (u,x)) =
          -(∫ x,v (s,x)*w (u,x) ∂ξ) := by
      rw [← integral_neg,← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      by_cases hx : x ∈ J
      · change S.indicator (fun z => -v z) (s,x)*S.indicator w (u,x) =
          J.indicator (fun x => -(v (s,x)*w (u,x))) x
        simp only [indicator_of_mem (show (s,x) ∈ S from ⟨hs,hx⟩),
          indicator_of_mem (show (u,x) ∈ S from ⟨hu,hx⟩),indicator_of_mem hx,neg_mul]
      · change S.indicator (fun z => -v z) (s,x)*S.indicator w (u,x) =
          J.indicator (fun x => -(v (s,x)*w (u,x))) x
        simp only [indicator_of_notMem (show (s,x) ∉ S from fun h => hx h.2),
          indicator_of_notMem (show (u,x) ∉ S from fun h => hx h.2),indicator_of_notMem hx,mul_zero]
    rw [hId B F,hId A D,sub_eq_add_neg]
  have hPair (s t u : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t)
      (hu : u ∈ Ioc 0 T) (hDu : MemLp (fun x => D (u,x)) 2 ξ)
      (hFu : ∃ c : ℝ, (fun x => F (u,x)) =ᵐ[ξ] fun x => c+∫ y in x..r,-D (u,y)) :
      (∫ x,(F (t,x)-F (s,x))*F (u,x) ∂ξ) = ∫ z in s..t,P z u := by
    let m := (volume.restrict (Ioc s t)).prod ξ
    have hm' : m ≤ κ.prod ξ :=
      Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc hs.1 ht.2) le_rfl) le_rfl
    have hA' := hA₂.mono_measure hm'
    have hB' := hB₂.mono_measure hm'
    let α := fun x => ∫ z in s..t,A (z,x)
    let β := fun x => ∫ z in s..t,B (z,x)
    have hα : Integrable α ξ := by
      simpa only [α,intervalIntegral.integral_of_le hst] using (hA'.integrable (by norm_num)).integral_prod_right
    have hβ : Integrable β ξ := by
      simpa only [β,intervalIntegral.integral_of_le hst] using (hB'.integrable (by norm_num)).integral_prod_right
    have hPairing (f : ℝ × ℝ → ℝ) (hf : MemLp f 2 m) (g : ℝ → ℝ) (hg : MemLp g 2 ξ) :
        Integrable (fun x => (∫ z in s..t,f (z,x))*g x) ξ ∧
        (∫ x,(∫ z in s..t,f (z,x))*g x ∂ξ) =
          ∫ z in s..t,∫ x,f (z,x)*g x ∂ξ := by
      have hI : Integrable (fun z => f z*g z.2) m :=
        hf.integrable_mul (hg.comp_snd (volume.restrict (Ioc s t)))
      refine ⟨?_,?_⟩
      · simpa only [intervalIntegral.integral_of_le hst,integral_mul_const] using hI.integral_prod_right
      · simp only [intervalIntegral.integral_of_le hst,← integral_mul_const]
        exact (integral_integral_swap hI).symm
    let U := fun x => F (t,x)-F (s,x)+β x
    have hU : Integrable U ξ := (((hFs t).sub (hFs s)).integrable (by norm_num)).add hβ
    have hWeak (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
        (∫ x,U x*φ x ∂ξ)+(∫ x,α x*deriv φ x ∂ξ)=0 := by
      have hdφ : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
      have hφ₂ : MemLp φ 2 ξ := hφ.continuous.memLp_of_hasCompactSupport hφc
      have hdφ₂ : MemLp (deriv φ) 2 ξ := hdφ.memLp_of_hasCompactSupport hφc.deriv
      obtain ⟨hiB,hIB⟩ := hPairing B hB' φ hφ₂
      obtain ⟨hiA,hIA⟩ := hPairing A hA' (deriv φ) hdφ₂
      have hiBF : Integrable (fun z => B z*φ z.2) m :=
        hB'.integrable_mul (hφ₂.comp_snd (volume.restrict (Ioc s t)))
      have hiAF : Integrable (fun z => A z*deriv φ z.2) m :=
        hA'.integrable_mul (hdφ₂.comp_snd (volume.restrict (Ioc s t)))
      have hQ := hEq s hs t ht hst φ hφ hφc
      rw [integral_add hiBF hiAF,integral_prod _ hiBF,integral_prod _ hiAF,
        ← intervalIntegral.integral_of_le hst,← intervalIntegral.integral_of_le hst,← hIB,← hIA] at hQ
      dsimp only [U]
      simp_rw [add_mul]
      have hiF : Integrable (fun x => (F (t,x)-F (s,x))*φ x) ξ :=
        ((hFs t).sub (hFs s)).integrable_mul hφ₂
      rw [integral_add hiF hiB]
      linarith only [hQ]
    obtain ⟨c,hc⟩ := hFu
    have hR := scalar_interval_divergence_pair_rightPrimitive hlr U α (fun x => -D (u,x)) c
      hU hα (hDu.neg.integrable (by norm_num)) hWeak
    rw [← integral_congr_ae (hc.mono (fun x hx => congrArg (fun y => U x*y) hx))] at hR
    have hBF := hPairing B hB' (fun x => F (u,x)) (hFs u)
    have hAD := hPairing A hA' (fun x => D (u,x)) hDu
    dsimp only [U] at hR
    simp_rw [add_mul,mul_neg] at hR
    have hiF : Integrable (fun x => (F (t,x)-F (s,x))*F (u,x)) ξ :=
      ((hFs t).sub (hFs s)).integrable_mul (hFs u)
    rw [integral_add hiF hBF.1,
      integral_neg,hBF.2,hAD.2] at hR
    have hPA : (∫ z in s..t,P z u) =
        -(∫ z in s..t,∫ x,B (z,x)*F (u,x) ∂ξ) -
          (∫ z in s..t,∫ x,A (z,x)*D (u,x) ∂ξ) := by
      have hEq' : (fun z => P z u) =ᵐ[volume.restrict (Ioc s t)]
          fun z => -(∫ x,B (z,x)*F (u,x) ∂ξ) - ∫ x,A (z,x)*D (u,x) ∂ξ :=
        (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono (fun z hz =>
          hP z u ⟨hs.1.trans_lt hz.1,hz.2.trans ht.2⟩ hu)
      have hiB : Integrable (fun z => ∫ x,B (z,x)*F (u,x) ∂ξ) (volume.restrict (Ioc s t)) :=
        (hB'.integrable_mul ((hFs u).comp_snd (volume.restrict (Ioc s t)))).integral_prod_left
      have hiA : Integrable (fun z => ∫ x,A (z,x)*D (u,x) ∂ξ) (volume.restrict (Ioc s t)) :=
        (hA'.integrable_mul (hDu.comp_snd (volume.restrict (Ioc s t)))).integral_prod_left
      simp only [intervalIntegral.integral_of_le hst]
      rw [integral_congr_ae hEq']
      have hiBn : Integrable (fun z => -(∫ x,B (z,x)*F (u,x) ∂ξ)) (volume.restrict (Ioc s t)) :=
        hiB.neg
      rw [integral_sub hiBn hiA,integral_neg]
    rw [hPA]
    linarith only [hR]
  have hEI (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < T) :
      E b-E a = 2*∫ t in a..b,P t t := by
    have h := continuous_energy_chain_of_two_L2_pairs E hE V W V' W'
      (hB.neg.indicator hSm) (hF.indicator hSm) (hA.neg.indicator hSm) (hD.indicator hSm)
      hV hW hV' hW' a b (T-b) hab.le (sub_pos.mpr hb)
    apply h
    intro k hk hk'
    have hshift := (measurePreserving_add_right volume k).quasiMeasurePreserving.ae hGood'
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
      ae_restrict_of_ae hGood',ae_restrict_of_ae hshift] with t ht htgood htg'
    have htT : t ∈ Ioc 0 T := ⟨ha.trans ht.1,ht.2.trans hb.le⟩
    have htkT : t+k ∈ Ioc 0 T := ⟨by linarith [htT.1],by linarith [ht.2]⟩
    have hst : t ≤ t+k := by linarith
    have hu := hPair t (t+k) t (Ioc_subset_Icc_self htT) (Ioc_subset_Icc_self htkT)
      hst htT (htgood htT).1 (htgood htT).2
    have hv := hPair t (t+k) (t+k) (Ioc_subset_Icc_self htT) (Ioc_subset_Icc_self htkT)
      hst htkT (htg' htkT).1 (htg' htkT).2
    rw [← hu,← hv]
    have h₁ : Integrable (fun x => (F (t+k,x)-F (t,x))*F (t+k,x)) ξ :=
      ((hFs (t+k)).sub (hFs t)).integrable_mul (hFs (t+k))
    have h₂ : Integrable (fun x => (F (t+k,x)-F (t,x))*F (t,x)) ξ :=
      ((hFs (t+k)).sub (hFs t)).integrable_mul (hFs t)
    dsimp only [E]
    rw [← integral_add h₁ h₂,← integral_sub (hFs (t+k)).integrable_sq (hFs t).integrable_sq]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by dsimp [E]; ring)
  have hI : IntegrableOn (fun s => P s s) (Icc 0 T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact ((hV.integrable_mul hW).integral_prod_left.add
      (hV'.integrable_mul hW').integral_prod_left).integrableOn
  have hEnd := scalar_energy_identity_to_both_endpoints E (fun s => 2*P s s) T hE (hI.const_mul 2)
    (fun a b ha hab hb => by rw [intervalIntegral.integral_const_mul]; exact hEI a b ha hab hb)
  intro t ht
  rw [hEnd t ht,intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
  exact hP s s ⟨hs.1,hs.2.trans ht.2⟩ ⟨hs.1,hs.2.trans ht.2⟩

end LSV

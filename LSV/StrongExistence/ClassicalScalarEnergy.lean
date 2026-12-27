/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalRelativeEntropyTime
import LSV.PeriodicMarginalClosure
import LSV.ScalarPeriodicJetExtension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The spatial energy estimate for the difference of two classical
periodic scalar marginal equations. -/

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace LSV

/-- On one time slice of the difference equation, the scalar elliptic
current controls the derivative of the squared (L²) distance. -/
theorem classical_scalar_divergence_energy (L a₀ B : ℝ) (hL : 0 ≤ L)
    (ha₀ : 0 < a₀) (hB : 0 ≤ B)
    (u ux J Jx a w : ℝ → ℝ)
    (hu : Function.Periodic u L) (hJ : Function.Periodic J L)
    (du : ∀ x, HasDerivAt u (ux x) x) (dJ : ∀ x, HasDerivAt J (Jx x) x)
    (cux : Continuous ux) (cJx : Continuous Jx)
    (ha : ∀ x ∈ Icc 0 L, a₀ ≤ a x)
    (hw : ∀ x ∈ Icc 0 L, |w x| ≤ B)
    (hEq : ∀ x ∈ Icc 0 L, J x=a x*ux x+w x*u x) :
    (∫ x in Icc 0 L, u x*Jx x) ≤ (B^2/(4*a₀))*(∫ x in Icc 0 L, (u x)^2) := by
  have cu : Continuous u := (show Differentiable ℝ u from fun x => (du x).differentiableAt).continuous
  have cJ : Continuous J := (show Differentiable ℝ J from fun x => (dJ x).differentiableAt).continuous
  have h := periodic_ibp_Icc u ux J Jx L hL hu hJ du dJ cux cJx
  rw [h,← integral_neg,← integral_const_mul]
  have hi : IntegrableOn (fun x => -(ux x*J x)) (Icc 0 L) :=
    (cux.mul cJ).neg.integrableOn_Icc
  have hk : IntegrableOn (fun x => (B^2/(4*a₀))*(u x)^2) (Icc 0 L) :=
    (continuous_const.mul (cu.pow 2)).integrableOn_Icc
  refine integral_mono_ae hi hk ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have ha' := mul_le_mul_of_nonneg_right (ha x hx) (sq_nonneg (ux x))
  have hw' : (w x)^2 ≤ B^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hw x hx)
  have hc : 0 < 4*a₀ := by positivity
  have hY : -(a₀*(ux x)^2+w x*u x*ux x) ≤ (w x)^2*(u x)^2/(4*a₀) := by
    apply (le_div_iff₀ hc).mpr
    nlinarith only [sq_nonneg (2*a₀*ux x+w x*u x)]
  change -(ux x*J x) ≤ (B^2/(4*a₀))*(u x)^2
  rw [hEq x hx]
  calc
    _ ≤ -(a₀*(ux x)^2+w x*u x*ux x) := by linarith only [ha']
    _ ≤ _ := hY.trans (by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw' hc.le) (sq_nonneg _))

/-- Integration over a fixed closed fibre preserves continuity on the
closed time interval. -/
theorem continuousOn_integral_price_interval (T L : ℝ) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (F : ℝ × ℝ → ℝ) (hF : ContinuousOn F (Icc 0 T ×ˢ Icc 0 L)) :
    ContinuousOn (fun t => ∫ x in Icc 0 L, F (t,x)) (Icc 0 T) := by
  let c (U v : ℝ) := max 0 (min v U)
  have hc (U : ℝ) : Continuous (c U) := continuous_const.max (continuous_id.min continuous_const)
  have hmem {U : ℝ} (hU : 0 ≤ U) (v : ℝ) : c U v ∈ Icc 0 U :=
    ⟨le_max_left _ _,max_le hU (min_le_right _ _)⟩
  have he {U v : ℝ} (hv : v ∈ Icc 0 U) : c U v = v := by
    simp [c, min_eq_left hv.2, max_eq_right hv.1]
  have hG : Continuous (fun z : ℝ × ℝ => F (c T z.1,c L z.2)) :=
    hF.comp_continuous (((hc T).comp continuous_fst).prodMk ((hc L).comp continuous_snd))
      (fun z => ⟨hmem hT z.1,hmem hL z.2⟩)
  have hI := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun t x => F (c T t,c L x)) hG (isCompact_Icc (a := (0:ℝ)) (b := L))
  apply hI.continuousOn.congr
  intro t ht
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simp only [he ht,he hx]

/-- A nonnegative classical energy with zero initial trace vanishes
if its interior derivative is bounded above by a fixed multiple of the
energy. -/
theorem classical_energy_zero_of_deriv_le {T K : ℝ} (hT : 0 ≤ T) (E : ℝ → ℝ)
    (cE : ContinuousOn E (Icc 0 T)) (h₀ : E 0=0) (hn : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hd : ∀ t ∈ Ioo 0 T, ∃ D : ℝ, HasDerivAt E D t ∧ D ≤ K*E t) :
    ∀ t ∈ Icc 0 T, E t=0 := by
  let G := fun t => E t * Real.exp (-K*t)
  have cG : ContinuousOn G (Icc 0 T) :=
    cE.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have htG (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∃ D : ℝ, HasDerivAt G D t ∧ D ≤ 0 := by
    obtain ⟨D,hD,hbound⟩ := hd t ht
    have he : HasDerivAt (fun s : ℝ => Real.exp (-K*s)) (Real.exp (-K*t)*(-K)) t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul (-K)).exp
    refine ⟨Real.exp (-K*t)*(D-K*E t),?_,?_⟩
    · change HasDerivAt (E * fun s : ℝ => Real.exp (-K*s)) _ t
      apply (hD.mul he).congr_deriv
      ring
    · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hbound)
  have hanti : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) cG
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_,h,_⟩ := htG t ht
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_,h,hn⟩ := htG t ht
      rw [h.deriv]
      exact hn
  intro t ht
  have hG₀ : G 0=0 := by simp [G,h₀]
  have h := hanti ⟨le_rfl,hT⟩ ht ht.1
  rw [hG₀] at h
  exact le_antisymm (nonpos_of_mul_nonpos_left h (Real.exp_pos _)) (hn t ht)

/-- A classical solution of the scalar periodic divergence equation
with zero initial data vanishes on the closed cylinder. The energy
argument uses only interior time derivatives. -/
theorem classical_scalar_divergence_uniqueness (T L a₀ B : ℝ)
    (hT : 0 < T) (hL : 0 < L) (ha₀ : 0 < a₀) (hB : 0 ≤ B)
    (u ut ux J Jx a w : ℝ × ℝ → ℝ)
    (cu : ContinuousOn u (Icc 0 T ×ˢ Icc 0 L))
    (cd : ContinuousOn ut (Icc 0 T ×ˢ Icc 0 L))
    (dt : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 L, HasDerivAt (fun s => u (s,x)) (ut (t,x)) t)
    (hs : ∀ t ∈ Ioo 0 T,
      Function.Periodic (fun x => u (t,x)) L ∧ Function.Periodic (fun x => J (t,x)) L ∧
        (∀ x, HasDerivAt (fun y => u (t,y)) (ux (t,x)) x) ∧
        (∀ x, HasDerivAt (fun y => J (t,y)) (Jx (t,x)) x) ∧
        Continuous (fun x => ux (t,x)) ∧ Continuous (fun x => Jx (t,x)))
    (ha : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 L, a₀ ≤ a (t,x))
    (hw : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 L, |w (t,x)| ≤ B)
    (hJ : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 L, J (t,x)=a (t,x)*ux (t,x)+w (t,x)*u (t,x))
    (hPDE : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 L, ut (t,x)=Jx (t,x)/2)
    (h₀ : ∀ x ∈ Icc 0 L, u (0,x)=0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, u (t,x)=0 := by
  let K := B^2/(4*a₀)
  let E := fun t => ∫ x in Icc 0 L, (u (t,x))^2
  have cE : ContinuousOn E (Icc 0 T) :=
    continuousOn_integral_price_interval T L hT.le hL.le _ (cu.pow 2)
  have htE (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt E (∫ x in Icc 0 L, u (t,x)*Jx (t,x)) t := by
    obtain ⟨l,hl₀,hlt⟩ := exists_between ht.1
    obtain ⟨r,htr,hrT⟩ := exists_between ht.2
    have sub : Icc l r ×ˢ Icc 0 L ⊆ Icc 0 T ×ˢ Icc 0 L := fun _ hz =>
      ⟨⟨hl₀.le.trans hz.1.1,hz.1.2.trans hrT.le⟩,hz.2⟩
    have htI : ∀ s ∈ Icc l r, s ∈ Ioo 0 T := fun s hs =>
      ⟨hl₀.trans_le hs.1,hs.2.trans_lt hrT⟩
    have h := hasDerivAt_integral_compact_local (volume : Measure ℝ) isCompact_Icc measurableSet_Icc
      (fun z => (u z)^2) (fun z => 2*u z*ut z) hlt htr
      ((cu.pow 2).mono sub) (((continuousOn_const.mul cu).mul cd).mono sub)
      (fun s hs x hx => by
        have h := dt s (htI s hs) x hx
        simp only [pow_two]
        change HasDerivAt ((fun t => u (t,x)) * (fun t => u (t,x))) _ s
        apply (h.mul h).congr_deriv
        ring)
    apply h.congr_deriv
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [hPDE t ht x hx]
    ring
  have hbound (t : ℝ) (ht : t ∈ Ioo 0 T) :
      (∫ x in Icc 0 L, u (t,x)*Jx (t,x)) ≤ K*E t := by
    obtain ⟨hpu,hpJ,hdu,hdJ,hcux,hcJx⟩ := hs t ht
    exact classical_scalar_divergence_energy L a₀ B hL.le ha₀ hB _ _ _ _ _ _
      hpu hpJ hdu hdJ hcux hcJx (ha t ht) (hw t ht) (hJ t ht)
  have hE₀ : E 0 = 0 := by
    have he : (∫ x in Icc 0 L, (u (0,x))^2) = ∫ x in Icc 0 L, (0:ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      simp [h₀ x hx]
    simpa only [E, integral_zero] using he
  intro t ht
  have he : E t = 0 := classical_energy_zero_of_deriv_le hT.le E cE hE₀
    (fun s _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun s hs => ⟨_,htE s hs,hbound s hs⟩) t ht
  have hct : ContinuousOn (fun x => u (t,x)) (Icc 0 L) :=
    cu.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht,hx⟩)
  have hi : IntegrableOn (fun x => (u (t,x))^2) (Icc 0 L) :=
    (hct.pow 2).integrableOn_compact isCompact_Icc
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).1 he
  have heq : (fun x => u (t,x)) =ᵐ[volume.restrict (Icc 0 L)] fun _ => 0 :=
    hz.mono (fun x hx => by
      change (u (t,x))^2 = (0:ℝ) at hx
      exact sq_eq_zero_iff.mp hx)
  exact Measure.eqOn_Icc_of_ae_eq volume hL.ne heq hct continuousOn_const

/-- Two classical periodic marginals with the same initial value and
the same scalar price coefficient agree at every time. -/
theorem classical_scalar_forward_unique (T L a₀ B : ℝ)
    (hT : 0 < T) (hL : 0 < L) (ha₀ : 0 < a₀) (hB : 0 ≤ B)
    (a q₁ q₂ d₁ d₂ : ℝ × ℝ → ℝ)
    (cq₁ : ContinuousOn q₁ (Icc 0 T ×ˢ Icc 0 L))
    (cq₂ : ContinuousOn q₂ (Icc 0 T ×ˢ Icc 0 L))
    (cd₁ : ContinuousOn d₁ (Icc 0 T ×ˢ Icc 0 L))
    (cd₂ : ContinuousOn d₂ (Icc 0 T ×ˢ Icc 0 L))
    (dt₁ : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 L, HasDerivAt (fun s => q₁ (s,x)) (d₁ (t,x)) t)
    (dt₂ : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 L, HasDerivAt (fun s => q₂ (s,x)) (d₂ (t,x)) t)
    (hpa : ∀ t ∈ Ioo 0 T, Function.Periodic (fun x => a (t,x)) L)
    (hp₁ : ∀ t ∈ Icc 0 T, Function.Periodic (fun x => q₁ (t,x)) L)
    (hp₂ : ∀ t ∈ Icc 0 T, Function.Periodic (fun x => q₂ (t,x)) L)
    (sa : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x => a (t,x)))
    (s₁ : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x => q₁ (t,x)))
    (s₂ : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x => q₂ (t,x)))
    (ha : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 L, a₀ ≤ a (t,x))
    (hw : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 L, |deriv (fun y => a (t,y)) x+a (t,x)| ≤ B)
    (hP₁ : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 L,
      d₁ (t,x)=scalarForward (fun y => a (t,y)) (fun y => q₁ (t,y)) x)
    (hP₂ : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 L,
      d₂ (t,x)=scalarForward (fun y => a (t,y)) (fun y => q₂ (t,y)) x)
    (h₀ : ∀ x ∈ Icc 0 L, q₁ (0,x)=q₂ (0,x)) :
    ∀ t ∈ Icc 0 T, ∀ x, q₁ (t,x)=q₂ (t,x) := by
  let u : ℝ × ℝ → ℝ := q₁-q₂
  let ut : ℝ × ℝ → ℝ := d₁-d₂
  let ux := fun z : ℝ × ℝ => deriv (fun x => u (z.1,x)) z.2
  let w := fun z : ℝ × ℝ => deriv (fun x => a (z.1,x)) z.2+a z
  let F (q : ℝ × ℝ → ℝ) (t x : ℝ) := a (t,x)*q (t,x)
  let C (q : ℝ × ℝ → ℝ) (t x : ℝ) := deriv (F q t) x+F q t x
  let J := fun z : ℝ × ℝ => C q₁ z.1 z.2-C q₂ z.1 z.2
  let Jx := fun z : ℝ × ℝ => deriv (fun x => J (z.1,x)) z.2
  have hbase (q : ℝ × ℝ → ℝ) (t : ℝ) (ht : t ∈ Ioo 0 T)
      (sq : ContDiff ℝ 2 (fun x => q (t,x))) :
      ContDiff ℝ 2 (F q t) ∧ ContDiff ℝ 1 (C q t) := by
    have hc : ContDiff ℝ 2 (F q t) := (sa t ht).mul sq
    exact ⟨hc, (hc.deriv' (n := 1)).add (hc.of_le (by norm_num))⟩
  have hperiod (q : ℝ × ℝ → ℝ) (t : ℝ) (ht : t ∈ Ioo 0 T)
      (sq : ContDiff ℝ 2 (fun x => q (t,x))) (hp : Function.Periodic (fun x => q (t,x)) L) :
      Function.Periodic (C q t) L := by
    have hF : Function.Periodic (F q t) L := (hpa t ht).mul hp
    have hD := ((hbase q t ht sq).1.differentiable (by norm_num))
    exact (derivative_periodic _ _ L hF (fun x => (hD x).hasDerivAt)).add hF
  have hsu (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ 2 (fun x => u (t,x)) :=
    (s₁ t ht).sub (s₂ t ht)
  have hcJ (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ 1 (fun x => J (t,x)) :=
    (hbase q₁ t ht (s₁ t ht)).2.sub (hbase q₂ t ht (s₂ t ht)).2
  have hperu (t : ℝ) (ht : t ∈ Icc 0 T) : Function.Periodic (fun x => u (t,x)) L :=
    (hp₁ t ht).sub (hp₂ t ht)
  have hcurrent (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ) :
      J (t,x)=a (t,x)*ux (t,x)+w (t,x)*u (t,x) := by
    have da := (sa t ht).differentiable (by norm_num) x
    have dq₁ := (s₁ t ht).differentiable (by norm_num) x
    have dq₂ := (s₂ t ht).differentiable (by norm_num) x
    dsimp [J,C,F,ux,w,u]
    rw [deriv_fun_mul da dq₁,deriv_fun_mul da dq₂,deriv_fun_sub dq₁ dq₂]
    ring
  have hderiv (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ) (hx : x ∈ Icc 0 L) :
      ut (t,x)=Jx (t,x)/2 := by
    have dC₁ := (hbase q₁ t ht (s₁ t ht)).2.differentiable one_ne_zero x
    have dC₂ := (hbase q₂ t ht (s₂ t ht)).2.differentiable one_ne_zero x
    change d₁ (t,x)-d₂ (t,x)=deriv (fun y => C q₁ t y-C q₂ t y) x/2
    rw [hP₁ t ht x hx,hP₂ t ht x hx,deriv_fun_sub dC₁ dC₂]
    change deriv (fun y => C q₁ t y/2) x-deriv (fun y => C q₂ t y/2) x=_
    rw [(dC₁.hasDerivAt.div_const 2).deriv,(dC₂.hasDerivAt.div_const 2).deriv]
    ring
  have hcell := classical_scalar_divergence_uniqueness T L a₀ B hT hL ha₀ hB u ut ux J Jx a w
    (cq₁.sub cq₂) (cd₁.sub cd₂) (fun t ht x hx => (dt₁ t ht x hx).sub (dt₂ t ht x hx)) (by
      intro t ht
      refine ⟨hperu t (Ioo_subset_Icc_self ht), ?_, ?_, ?_, ?_, ?_⟩
      · exact (hperiod q₁ t ht (s₁ t ht) (hp₁ t (Ioo_subset_Icc_self ht))).sub
          (hperiod q₂ t ht (s₂ t ht) (hp₂ t (Ioo_subset_Icc_self ht)))
      · exact fun x => ((hsu t ht).differentiable (by norm_num) x).hasDerivAt
      · exact fun x => ((hcJ t ht).differentiable one_ne_zero x).hasDerivAt
      · exact (hsu t ht).continuous_deriv (by norm_num)
      · exact (hcJ t ht).continuous_deriv_one)
    ha hw (fun t ht x _ => hcurrent t ht x) hderiv
    (fun x hx => sub_eq_zero.mpr (h₀ x hx))
  intro t ht x
  apply sub_eq_zero.mp
  change u (t,x)=0
  rw [← scalar_periodic_representative L hL (fun y => u (t,y)) (hperu t ht) x]
  exact hcell t ht _ (scalarCellRepresentative_mem L hL _)

end LSV

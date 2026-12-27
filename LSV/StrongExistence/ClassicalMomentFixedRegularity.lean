/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalCylinderRegularity
import LSV.StrongExistence.FixedMomentPlanarCoefficients

/-! Regularity of the actual conditional moment of a positive classical
periodic density, as used in Section 15.9. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

set_option maxHeartbeats 4500000 in
/-- The conditional moment of the positive comparator is bounded above
and separated from zero. Its logarithm has a uniform spatial Lipschitz
constant throughout the closed time cylinder. -/
theorem conditionalMoment_fixed_regular
    {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ} (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx = Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly = Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly) :
    let M := fun tx : ℝ × ℝ => classicalConditionalMoment Ly (fun z => p.density (tx.1,z)) (d tx.1).V tx.2
    (∀ t ∈ Icc 0 T, Function.Periodic (fun x => M (t,x)) Lx) ∧
    ContinuousOn M (Icc 0 T ×ˢ Icc 0 Lx) ∧
    (∀ t ∈ Icc 0 T, ∀ x, 0 < M (t,x)) ∧ LocalLogMomentLipschitz T M := by
  intro M
  let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
  let F := fun w : ℝ × (ℝ × ℝ) => V w*p.density w
  let S := Icc (0 : ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let A := Icc (0 : ℝ) T ×ˢ Icc 0 Lx
  let N := fun tx : ℝ × ℝ => marginal Ly (fun z => F (tx.1,z)) tx.2
  let N' := fun tx : ℝ × ℝ => marginal Ly (partialX (fun z => F (tx.1,z))) tx.2
  let q := p.price
  let q' := fun tx : ℝ × ℝ => marginal Ly (partialX (fun z => p.density (tx.1,z))) tx.2
  have hS : S ⊆ Icc (0 : ℝ) T ×ˢ (univ : Set (ℝ × ℝ)) := fun z hz => ⟨hz.1,mem_univ _⟩
  have hV : ContinuousOn V S := hd.variance.continuousOn.mono hS
  have hF : ContinuousOn F S := hV.mul p.continuous_density
  have hV' : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => partialX (fun z => V (w.1,z)) w.2) S :=
    (continuousOn_spatial_fderiv hT (hd.variance.of_le (by simp)) (1,0)).mono hS
  have hF' : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => partialX (fun z => F (w.1,z)) w.2) S := by
    refine ((hV'.mul p.continuous_density).add (hV.mul hj.partialX)).congr ?_
    intro z hz
    change partialX (fun x => (d z.1).V x*p.density (z.1,x)) z.2 = _
    have hp := ((p.spatial_regular z.1 hz.1).differentiable (by norm_num) z.2).hasFDerivAt
    have hv := ((d z.1).sV.differentiable (by simp) z.2).hasFDerivAt
    change (fderiv ℝ ((d z.1).V * (fun x => p.density (z.1,x))) z.2) (1,0) = _
    rw [(hv.mul hp).fderiv]
    simp [partialX,V,add_comm,mul_comm]
  have hN : ContinuousOn N A := continuousOn_marginal_cylinder hT.le hx.le hy.le _ hF
  have hN' : ContinuousOn N' A := continuousOn_marginal_cylinder hT.le hx.le hy.le _ hF'
  have hq : ContinuousOn q A := continuousOn_marginal_cylinder hT.le hx.le hy.le _ p.continuous_density
  have hq' : ContinuousOn q' A := continuousOn_marginal_cylinder hT.le hx.le hy.le _ hj.partialX
  have hq₀ (z : ℝ × ℝ) (hz : z ∈ A) : 0 < q z := by
    have hc : Continuous (fun y : ℝ => p.density (z.1,(z.2,y))) :=
      (p.spatial_regular z.1 hz.1).continuous.comp (continuous_const.prodMk continuous_id)
    have hh := positive_period_integral (fun y => p.density (z.1,(z.2,y))) Ly hy hc
      (fun y => p.positive z.1 hz.1 (z.2,y))
    simpa only [q,ClassicalCalibratedPeriodicSolution.price,marginal,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hy.le] using hh
  have hreg (t : ℝ) (ht : t ∈ Icc 0 T) :=
    classicalConditionalMoment_regular Lx Ly hy _ _ (p.spatial_regular t ht)
      ((d t).sV.of_le (by simp)) (p.positive t ht) (d t).pV (p.periodic t ht)
      (by rw [← perX t ht,← perY t ht]; exact (d t).per_V)
  have hpos (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : 0 < M (t,x) := (hreg t ht).2.2 x
  have hper (t : ℝ) (ht : t ∈ Icc 0 T) : Function.Periodic (fun x => M (t,x)) Lx :=
    (hreg t ht).2.1
  have hm : ContinuousOn M A := hN.div hq (fun z hz => (hq₀ z hz).ne')
  have hN₀ (z : ℝ × ℝ) (hz : z ∈ A) : 0 < N z := by
    have he : N z = M z*q z := (div_mul_cancel₀ _ (hq₀ z hz).ne').symm
    rw [he]
    exact mul_pos (hpos z.1 hz.1 z.2) (hq₀ z hz)
  let G := fun tx : ℝ × ℝ => deriv (fun x => Real.log (M (tx.1,x))) tx.2
  have hGD (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
      HasDerivAt (fun s => Real.log (M (t,s))) (N' (t,x)/N (t,x)-q' (t,x)/q (t,x)) x :=
    classicalConditionalMoment_log_derivative Ly hy _ _
      ((p.spatial_regular t ht).of_le (by norm_num)) ((d t).sV.of_le (by simp))
      (p.positive t ht) (d t).pV x
  have hG : ContinuousOn G A := by
    refine ((hN'.div hN (fun z hz => (hN₀ z hz).ne')).sub
      (hq'.div hq (fun z hz => (hq₀ z hz).ne'))).congr ?_
    exact fun z hz => (hGD z.1 hz.1 z.2).deriv
  have hAG : IsCompact A := isCompact_Icc.prod isCompact_Icc
  obtain ⟨c,hc,hcl⟩ := hAG.exists_forall_le' hm (fun z hz => hpos z.1 hz.1 z.2)
  obtain ⟨B,hB⟩ := hAG.exists_bound_of_continuousOn hm
  obtain ⟨K,hK⟩ := hAG.exists_bound_of_continuousOn hG
  have hx₀ (x : ℝ) : toIcoMod hx 0 x ∈ Icc 0 Lx := Ico_subset_Icc_self (toIcoMod_mem_Ico' hx x)
  have hbounds (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : M (t,x) ∈ Icc c |B| := by
    have he : M (t,x) = M (t,toIcoMod hx 0 x) := ((hper t ht).sub_zsmul_eq (toIcoDiv hx 0 x)).symm
    rw [he]
    exact ⟨hcl _ ⟨ht,hx₀ x⟩,(le_abs_self _).trans ((hB _ ⟨ht,hx₀ x⟩).trans (le_abs_self B))⟩
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : DifferentiableAt ℝ (fun s => Real.log (M (t,s))) x :=
    (hGD t ht x).differentiableAt
  have hboundG (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : |G (t,x)| ≤ |K| := by
    have hperLog : Function.Periodic (fun x => Real.log (M (t,x))) Lx := fun x => congrArg Real.log (hper t ht x)
    have hGper : Function.Periodic (fun x => G (t,x)) Lx :=
      derivative_periodic _ _ _ hperLog (fun x => (hdiff t ht x).hasDerivAt)
    have he : G (t,x) = G (t,toIcoMod hx 0 x) := (hGper.sub_zsmul_eq (toIcoDiv hx 0 x)).symm
    rw [he]
    exact (hK _ ⟨ht,hx₀ x⟩).trans (le_abs_self K)
  refine ⟨hper,hm,hpos,fun R _ => ⟨c,|B|,fun _ => |K|,hc,memLp_const _,?_⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' := Ioc_subset_Icc_self ht
  refine ⟨abs_nonneg _,fun x _ => hbounds t ht' x,?_⟩
  intro x hx x' hx'
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hdiff t ht' z) (fun z _ => by simpa only [Real.norm_eq_abs] using hboundG t ht' z)
    (mem_univ x') (mem_univ x)

end LSV.ClassicalCalibratedPeriodicSolution

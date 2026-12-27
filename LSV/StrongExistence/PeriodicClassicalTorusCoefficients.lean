/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalMomentFixedRegularity
import LSV.StrongExistence.PeriodicCorrelatedRotation

/-! The original coefficient fields and the comparator's conditional moment
as Borel functions on the physical price and factor circles. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace LSV

section Representatives

/-- Descend a function to the price or factor circle and clamp its time
argument to the closed cylinder. -/
def closedCircleField {T L : ℝ} (hT : 0 ≤ T) [Fact (0 < L)]
    (f : ℝ × ℝ → ℝ) (z : ℝ × AddCircle L) : ℝ :=
  f ((scalarTimeClamp T hT z.1).val,(AddCircle.equivIco L 0 z.2).val)

theorem closedCircleField_measurable {T L : ℝ} (hT : 0 ≤ T) [Fact (0 < L)]
    (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f (Icc 0 T ×ˢ Icc 0 L)) :
    Measurable (closedCircleField hT f : ℝ × AddCircle L → ℝ) := by
  let c (z : ℝ × AddCircle L) := ((scalarTimeClamp T hT z.1).val,(AddCircle.equivIco L 0 z.2).val)
  have hc : Measurable c :=
    (continuous_subtype_val.comp (scalarTimeClamp T hT).continuous).measurable.comp measurable_fst |>.prodMk
      (measurable_subtype_coe.comp ((AddCircle.measurableEquivIco L 0).measurable.comp measurable_snd))
  have hm (z : ℝ × AddCircle L) : c z ∈ Icc 0 T ×ˢ Icc 0 L :=
    ⟨(scalarTimeClamp T hT z.1).2,Ico_subset_Icc_self (by simpa only [zero_add] using
      (AddCircle.equivIco L 0 z.2).2)⟩
  exact hf.domRestrict.measurable.comp (hc.codRestrict hm)

private theorem circle_representative_periodic {L : ℝ} [hL : Fact (0 < L)]
    (f : ℝ → ℝ) (hf : Function.Periodic f L) (x : ℝ) :
    f (AddCircle.equivIco L 0 (x : AddCircle L)).val = f x := by
  have hc : (AddCircle.equivIco L 0 (x : AddCircle L)).val = toIcoMod hL.out 0 x := by
    change (QuotientAddGroup.equivIcoMod hL.out 0 (x : AddCircle L)).val = _
    rfl
  rw [hc]
  exact hf.sub_zsmul_eq (toIcoDiv hL.out 0 x)

theorem closedCircleField_lift {T L : ℝ} (hT : 0 ≤ T) [Fact (0 < L)]
    (f : ℝ × ℝ → ℝ) (hf : ∀ t ∈ Icc 0 T, Function.Periodic (fun x => f (t,x)) L)
    (t : ℝ) (x : ℝ) :
    closedCircleField hT f (t,(x : AddCircle L)) = f ((scalarTimeClamp T hT t).val,x) :=
  circle_representative_periodic _ (hf _ (scalarTimeClamp T hT t).2) x

/-- Descend both spatial coordinates on the physical rectangular torus. -/
def closedTorusField {T Lx Ly : ℝ} (hT : 0 ≤ T) [Fact (0 < Lx)] [Fact (0 < Ly)]
    (f : ℝ × (ℝ × ℝ) → ℝ) (z : ℝ × (AddCircle Lx × AddCircle Ly)) : ℝ :=
  f ((scalarTimeClamp T hT z.1).val,rectangularTorusRepresentative Lx Ly z.2)

theorem closedTorusField_measurable {T Lx Ly : ℝ} (hT : 0 ≤ T) [Fact (0 < Lx)] [Fact (0 < Ly)]
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) :
    Measurable (closedTorusField hT f : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ) := by
  let c (z : ℝ × (AddCircle Lx × AddCircle Ly)) :=
    ((scalarTimeClamp T hT z.1).val,rectangularTorusRepresentative Lx Ly z.2)
  have hc : Measurable c :=
    ((continuous_subtype_val.comp (scalarTimeClamp T hT).continuous).measurable.comp measurable_fst).prodMk
      ((rectangularTorusRepresentative_measurable Lx Ly).comp measurable_snd)
  have hm (z : ℝ × (AddCircle Lx × AddCircle Ly)) : c z ∈ Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) :=
    ⟨(scalarTimeClamp T hT z.1).2,mem_univ _⟩
  exact hf.domRestrict.measurable.comp (hc.codRestrict hm)

theorem closedTorusField_lift {T Lx Ly : ℝ} (hT : 0 ≤ T) [Fact (0 < Lx)] [Fact (0 < Ly)]
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : ∀ t ∈ Icc 0 T, PeriodicXY (fun x => f (t,x)) Lx Ly)
    (t : ℝ) (x : ℝ × ℝ) :
    closedTorusField hT f (t,rectangularTorusPoint Lx Ly x) = f ((scalarTimeClamp T hT t).val,x) := by
  let s := (scalarTimeClamp T hT t).val
  let y := (AddCircle.equivIco Ly 0 (x.2 : AddCircle Ly)).val
  change f (s,((AddCircle.equivIco Lx 0 (x.1 : AddCircle Lx)).val,y)) = _
  rw [circle_representative_periodic (fun k => f (s,(k,y))) ((hf s (scalarTimeClamp T hT t).2).1 y),
    circle_representative_periodic (fun k => f (s,(x.1,k))) ((hf s (scalarTimeClamp T hT t).2).2 x.1)]

end Representatives

/-- Smooth values on the closed time cylinder give the uniform local
spatial estimates used by the fixed-moment uniqueness theorem. -/
theorem uniformSpatialCoefficient_of_smooth {T : ℝ} (hT : 0 < T)
    (g : ℝ × (ℝ × ℝ) → ℝ) (hg : ContDiffOn ℝ ∞ g (Icc 0 T ×ˢ univ)) :
    UniformSpatialCoefficient T g := by
  intro R hR
  let K := Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : ℝ × ℝ) R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKu : K ⊆ Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) := fun _ hz => ⟨hz.1,mem_univ _⟩
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hKu)
  let D := fun z : ℝ × (ℝ × ℝ) => fderiv ℝ (fun x => g (z.1,x)) z.2
  have hD : ContinuousOn D (Icc 0 T ×ˢ univ) := by
    -- Spatial differentiation is the restriction of the joint derivative
    -- to the spatial subspace.
    let j : (ℝ × ℝ) →L[ℝ] (ℝ × (ℝ × ℝ)) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
    have hS : UniqueDiffOn ℝ (Icc (0 : ℝ) T ×ˢ (univ : Set (ℝ × ℝ))) :=
      (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
    have H := (hg.fderivWithin hS (by simp : (0 : ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))).continuousOn
    refine (H.clm_comp continuousOn_const : ContinuousOn
      (fun z => (fderivWithin ℝ g (Icc 0 T ×ˢ univ) z).comp j) _).congr ?_
    intro z hz
    have hd := (hg.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have hin := hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2
    have hm : ∀ᶠ x in 𝓝 z.2, (z.1,x) ∈ Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) :=
      Eventually.of_forall (fun _ => ⟨hz.1,mem_univ _⟩)
    exact (hd.comp_hasFDerivAt_of_eq z.2 hin hm (by rfl)).fderiv
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (hD.mono hKu)
  have hb (z : ℝ × ℝ) (hz : ‖z‖ ≤ R) : z ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
    simpa [Metric.mem_closedBall,dist_zero_right] using hz
  refine ⟨|B|,|A|,abs_nonneg _,abs_nonneg _,fun t ht => ⟨?_,?_⟩⟩
  · intro z hz
    exact (hB _ ⟨ht,hb z hz⟩).trans (le_abs_self B)
  · intro z z' hz hz'
    have hG : ContDiff ℝ ∞ (fun x : ℝ × ℝ => g (t,x)) := by
      apply contDiffOn_univ.mp
      exact hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht,mem_univ _⟩)
    simpa only [Real.norm_eq_abs] using (convex_closedBall (0 : ℝ × ℝ) R).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hG.differentiable (by simp) x)
      (fun x hx => (hA (t,x) ⟨ht,hx⟩).trans (le_abs_self A)) (hb z' hz') (hb z hz)

/-- A continuous strictly positive field on the cylinder has uniform
positive lower bounds on compact spatial sets. -/
theorem uniformSpatialPositive_of_continuous {T : ℝ} (g : ℝ × (ℝ × ℝ) → ℝ)
    (hg : ContinuousOn g (Icc 0 T ×ˢ univ)) (hp : ∀ t ∈ Icc 0 T, ∀ z, 0 < g (t,z)) :
    UniformSpatialPositive T g := by
  intro R hR
  let K := Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : ℝ × ℝ) R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKu : K ⊆ Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) := fun _ hz => ⟨hz.1,mem_univ _⟩
  obtain ⟨m,hm,hb⟩ := hK.exists_forall_le' (hg.mono hKu) (fun z hz => hp z.1 hz.1 z.2)
  exact ⟨m,hm,fun t ht z hz => hb (t,z) ⟨ht,by simpa [Metric.mem_closedBall,dist_zero_right] using hz⟩⟩

theorem localOneSidedFactorDrift_of_uniformSpatial {T : ℝ} {b : ℝ × ℝ → ℝ}
    (hb : UniformSpatialCoefficient T (fun z => b (z.1,z.2.2))) :
    LocalOneSidedFactorDrift T b := by
  intro R hR
  obtain ⟨B,C,hB,hC,h⟩ := hb R hR
  have hn (y : ℝ) (hy : y ∈ Icc (-R) R) : ‖((0 : ℝ),y)‖ ≤ R := by
    simpa [Prod.norm_def,Real.norm_eq_abs,abs_le.mpr hy,max_eq_right (abs_nonneg y)] using abs_le.mpr hy
  refine ⟨B,fun _ => C,hB,integrableOn_const (by simp),fun t ht y hy => (h t ht).1 (0,y) (hn y hy),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine ⟨hC,fun y hy y' hy' => ?_⟩
  have hb : |b (t,y)-b (t,y')| ≤ C*|y-y'| := by
    simpa [Prod.norm_def,Real.norm_eq_abs,max_eq_right (abs_nonneg (y-y'))] using
      (h t (Ioc_subset_Icc_self ht)).2 (0,y) (0,y') (hn y hy) (hn y' hy')
  calc
    _ ≤ |(y-y')*(b (t,y)-b (t,y'))| := le_abs_self _
    _ ≤ |y-y'| * (C*|y-y'|) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = _ := by rw [← mul_assoc,mul_comm |y-y'| C,mul_assoc,← pow_two,sq_abs]

/-- Borel torus coefficients corresponding to the original slices and
the comparator's own conditional moment. -/
structure ClassicalComparatorTorusCoefficients
    {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ} (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)
    (hT : 0 ≤ T) where
  a : ℝ × AddCircle Lx → ℝ
  M : ℝ × AddCircle Lx → ℝ
  b : ℝ × AddCircle Ly → ℝ
  η : ℝ × AddCircle Ly → ℝ
  v : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ
  ρ : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ
  a_lift : ∀ (t x : ℝ), a (t,(x : AddCircle Lx)) = (d (scalarTimeClamp T hT t).val).a x
  M_lift : ∀ (t x : ℝ), let s := (scalarTimeClamp T hT t).val
    M (t,(x : AddCircle Lx)) = classicalConditionalMoment Ly (fun z => p.density (s,z)) (d s).V x
  b_lift : ∀ (t y : ℝ), b (t,(y : AddCircle Ly)) = (d (scalarTimeClamp T hT t).val).b y
  eta_lift : ∀ (t y : ℝ), η (t,(y : AddCircle Ly)) = (d (scalarTimeClamp T hT t).val).eta y
  v_lift : ∀ t z, v (t,rectangularTorusPoint Lx Ly z) = (d (scalarTimeClamp T hT t).val).V z
  rho_lift : ∀ t z, ρ (t,rectangularTorusPoint Lx Ly z) = (d (scalarTimeClamp T hT t).val).rho z
  a_measurable : Measurable a
  M_measurable : Measurable M
  b_measurable : Measurable b
  eta_measurable : Measurable η
  v_measurable : Measurable v
  rho_measurable : Measurable ρ

namespace ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p : ClassicalCalibratedPeriodicSolution d T Lx Ly) (hT : 0 < T)
  [hX : Fact (0 < Lx)] [hY : Fact (0 < Ly)]
  (perX : ∀ t ∈ Icc 0 T, (d t).Lx = Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly = Ly)
  (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly)

/-- Take the periodic representatives of the actual coefficients and
the actual classical marginal quotient. -/
def comparatorTorusCoefficients : ClassicalComparatorTorusCoefficients p hT.le := by
  let a := fun w : ℝ × ℝ => (d w.1).a w.2
  let b := fun w : ℝ × ℝ => (d w.1).b w.2
  let η := fun w : ℝ × ℝ => (d w.1).eta w.2
  let M := fun w : ℝ × ℝ => classicalConditionalMoment Ly (fun z => p.density (w.1,z)) (d w.1).V w.2
  let v := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
  let ρ := fun w : ℝ × (ℝ × ℝ) => (d w.1).rho w.2
  obtain ⟨pM,hM,_,_⟩ := p.conditionalMoment_fixed_regular hT hX.out hY.out perX perY hd hj
  have hpA (t : ℝ) (ht : t ∈ Icc 0 T) : Function.Periodic (fun x => a (t,x)) Lx := by
    rw [← perX t ht]; exact (d t).per_a
  have hpB (t : ℝ) (ht : t ∈ Icc 0 T) : Function.Periodic (fun y => b (t,y)) Ly := by
    rw [← perY t ht]; exact (d t).per_b
  have hpE (t : ℝ) (ht : t ∈ Icc 0 T) : Function.Periodic (fun y => η (t,y)) Ly := by
    rw [← perY t ht]; exact (d t).per_eta
  have hpV (t : ℝ) (ht : t ∈ Icc 0 T) : PeriodicXY (fun z => v (t,z)) Lx Ly := by
    rw [← perX t ht,← perY t ht]; exact (d t).per_V
  have hpρ (t : ℝ) (ht : t ∈ Icc 0 T) : PeriodicXY (fun z => ρ (t,z)) Lx Ly := by
    rw [← perX t ht,← perY t ht]; exact (d t).per_rho
  exact ⟨closedCircleField hT.le a,closedCircleField hT.le M,closedCircleField hT.le b,
    closedCircleField hT.le η,closedTorusField hT.le v,closedTorusField hT.le ρ,
    closedCircleField_lift hT.le a hpA,closedCircleField_lift hT.le M pM,
    closedCircleField_lift hT.le b hpB,closedCircleField_lift hT.le η hpE,
    closedTorusField_lift hT.le v hpV,closedTorusField_lift hT.le ρ hpρ,
    closedCircleField_measurable hT.le a (hd.price.continuousOn.mono (fun _ hz => ⟨hz.1,mem_univ _⟩)),
    closedCircleField_measurable hT.le M hM,
    closedCircleField_measurable hT.le b (hd.drift.continuousOn.mono (fun _ hz => ⟨hz.1,mem_univ _⟩)),
    closedCircleField_measurable hT.le η (hd.factor.continuousOn.mono (fun _ hz => ⟨hz.1,mem_univ _⟩)),
    closedTorusField_measurable hT.le v hd.variance.continuousOn,
    closedTorusField_measurable hT.le ρ hd.correlation.continuousOn⟩

include perX perY hd hj hX hY in
/-- The descended coefficients satisfy the exact fixed-moment bounds
used by the periodic version of Proposition 15.1. -/
def comparatorFixedMomentRegularity
    (c : ClassicalComparatorTorusCoefficients p hT.le)
    {ρmax : ℝ} (hρmax : ρmax < 1) (hρ : ∀ t ∈ Icc 0 T, ∀ z, |(d t).rho z| ≤ ρmax) :
    FixedMomentRegularity T
      (fun z => c.a (z.1,(z.2 : AddCircle Lx))) (fun z => c.M (z.1,(z.2 : AddCircle Lx)))
      (fun z => c.b (z.1,(z.2 : AddCircle Ly))) (fun z => c.η (z.1,(z.2 : AddCircle Ly)))
      (fun z => c.v (z.1,rectangularTorusPoint Lx Ly z.2)) (fun z => c.ρ (z.1,rectangularTorusPoint Lx Ly z.2)) := by
  let a := fun w : ℝ × (ℝ × ℝ) => c.a (w.1,(w.2.1 : AddCircle Lx))
  let M := fun w : ℝ × ℝ => c.M (w.1,(w.2 : AddCircle Lx))
  let b := fun w : ℝ × (ℝ × ℝ) => c.b (w.1,(w.2.2 : AddCircle Ly))
  let η := fun w : ℝ × (ℝ × ℝ) => c.η (w.1,(w.2.2 : AddCircle Ly))
  let v := fun w : ℝ × (ℝ × ℝ) => c.v (w.1,rectangularTorusPoint Lx Ly w.2)
  let ρ := fun w : ℝ × (ℝ × ℝ) => c.ρ (w.1,rectangularTorusPoint Lx Ly w.2)
  let S := Icc (0 : ℝ) T ×ˢ (univ : Set (ℝ × ℝ))
  have heA (w : ℝ × (ℝ × ℝ)) (ht : w.1 ∈ Icc 0 T) : a w = (d w.1).a w.2.1 := by
    change c.a _ = _
    rw [c.a_lift,scalarTimeClamp_value T hT.le _ ht]
  have heB (w : ℝ × (ℝ × ℝ)) (ht : w.1 ∈ Icc 0 T) : b w = (d w.1).b w.2.2 := by
    change c.b _ = _
    rw [c.b_lift,scalarTimeClamp_value T hT.le _ ht]
  have heE (w : ℝ × (ℝ × ℝ)) (ht : w.1 ∈ Icc 0 T) : η w = (d w.1).eta w.2.2 := by
    change c.η _ = _
    rw [c.eta_lift,scalarTimeClamp_value T hT.le _ ht]
  have heV (w : ℝ × (ℝ × ℝ)) (ht : w.1 ∈ Icc 0 T) : v w = (d w.1).V w.2 := by
    change c.v _ = _
    rw [c.v_lift,scalarTimeClamp_value T hT.le _ ht]
  have heρ (w : ℝ × (ℝ × ℝ)) (ht : w.1 ∈ Icc 0 T) : ρ w = (d w.1).rho w.2 := by
    change c.ρ _ = _
    rw [c.rho_lift,scalarTimeClamp_value T hT.le _ ht]
  have ha : ContDiffOn ℝ ∞ a S :=
    (hd.price.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
      (fun w hw => ⟨hw.1,mem_univ _⟩)).congr (fun w hw => heA w hw.1)
  have hb : ContDiffOn ℝ ∞ b S :=
    (hd.drift.comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      (fun w hw => ⟨hw.1,mem_univ _⟩)).congr (fun w hw => heB w hw.1)
  have hη : ContDiffOn ℝ ∞ η S :=
    (hd.factor.comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      (fun w hw => ⟨hw.1,mem_univ _⟩)).congr (fun w hw => heE w hw.1)
  have hv : ContDiffOn ℝ ∞ v S := hd.variance.congr (fun w hw => heV w hw.1)
  have hρ' : ContDiffOn ℝ ∞ ρ S := hd.correlation.congr (fun w hw => heρ w hw.1)
  let M₀ := fun w : ℝ × ℝ => classicalConditionalMoment Ly (fun z => p.density (w.1,z)) (d w.1).V w.2
  obtain ⟨_,_,hMpos,hMreg⟩ := p.conditionalMoment_fixed_regular hT hX.out hY.out perX perY hd hj
  have heM (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : M (t,x) = M₀ (t,x) := by
    change c.M _ = _
    rw [c.M_lift]
    dsimp only [M₀]
    rw [scalarTimeClamp_value T hT.le _ ht]
  have hM : LocalLogMomentLipschitz T M := by
    intro R hR
    obtain ⟨m,B,k,hm,hk,h⟩ := hMreg R hR
    refine ⟨m,B,k,hm,hk,?_⟩
    filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with t ht ht'
    simpa only [heM t (Ioc_subset_Icc_self ht')] using ht
  have hxmap : Measurable (fun z : ℝ × ℝ => (z.1,(fun x => (x : AddCircle Lx)) z.2)) :=
    measurable_fst.prodMk ((AddCircle.continuous_mk' Lx).measurable.comp measurable_snd)
  have hymap : Measurable (fun z : ℝ × ℝ => (z.1,(fun x => (x : AddCircle Ly)) z.2)) :=
    measurable_fst.prodMk ((AddCircle.continuous_mk' Ly).measurable.comp measurable_snd)
  have hzmap : Measurable (fun z : ℝ × (ℝ × ℝ) => (z.1,(fun x => rectangularTorusPoint Lx Ly x) z.2)) :=
    measurable_fst.prodMk ((rectangularTorusPoint_continuous Lx Ly).measurable.comp measurable_snd)
  refine ⟨c.a_measurable.comp hxmap,c.M_measurable.comp hxmap,c.b_measurable.comp hymap,
    c.eta_measurable.comp hymap,c.v_measurable.comp hzmap,c.rho_measurable.comp hzmap,
    uniformSpatialCoefficient_of_smooth hT a ha,uniformSpatialCoefficient_of_smooth hT v hv,
    uniformSpatialCoefficient_of_smooth hT η hη,uniformSpatialCoefficient_of_smooth hT ρ hρ',
    uniformSpatialPositive_of_continuous a ha.continuousOn (fun t ht z => by rw [heA (t,z) ht]; exact (d t).pa _),
    uniformSpatialPositive_of_continuous v hv.continuousOn (fun t ht z => by rw [heV (t,z) ht]; exact (d t).pV _),
    uniformSpatialPositive_of_continuous η hη.continuousOn (fun t ht z => by rw [heE (t,z) ht]; exact (d t).peta _),
    (fun t ht x => by change 0 < M (t,x); rw [heM t ht x]; exact hMpos t ht x),hM,
    localOneSidedFactorDrift_of_uniformSpatial (uniformSpatialCoefficient_of_smooth hT b hb),
    ρmax,(abs_nonneg _).trans (hρ 0 ⟨le_rfl,hT.le⟩ 0),hρmax,?_⟩
  intro t ht z
  change |ρ (t,z)| ≤ ρmax
  rw [heρ (t,z) ht]
  exact hρ t ht z

end ClassicalCalibratedPeriodicSolution

end LSV

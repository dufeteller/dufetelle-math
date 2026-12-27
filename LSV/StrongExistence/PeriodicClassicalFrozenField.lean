/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalCurrentJets
import LSV.StrongExistence.PeriodicSpatialDerivatives
import LSV.PlanarCoefficientField
import LSV.ScalarPathGeneratorAction

/-! The frozen planar generator built from a positive classical periodic
density and its actual conditional moment. -/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)

/-- The three covariance entries and factor drift of the frozen model. -/
def frozenCoefficient (i : Fin 4) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let c := d w.1
  let P := fun z => p.density (w.1,z)
  ![c.classicalPriceVariance P w.2,
    c.classicalMixedKernel w.2 / Real.sqrt (classicalConditionalMoment c.Ly P c.V w.2.1),
    (c.eta w.2.2)^2,c.b w.2.2] i

set_option maxHeartbeats 2600000 in
/-- Each frozen coefficient has continuous genuine spatial derivatives
on the cylinder, including at the endpoints in time. -/
theorem frozenCoefficient_spatialDerivatives (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly)
    (i : Fin 4) :
    ContinuousSpatialDerivatives (p.frozenCoefficient i) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, PeriodicXY (fun z => p.frozenCoefficient i (t,z)) Lx Ly := by
  let S := Icc (0 : ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let A := fun w : ℝ × (ℝ × ℝ) => (d w.1).a w.2.1*(d w.1).V w.2
  let K := fun w : ℝ × (ℝ × ℝ) => (d w.1).classicalMixedKernel w.2
  let M := fun w : ℝ × (ℝ × ℝ) => classicalConditionalMoment (d w.1).Ly
    (fun z => p.density (w.1,z)) (d w.1).V w.2.1
  have hM t (ht : t ∈ Icc 0 T) :=
    classicalConditionalMoment_regular (d t).Lx (d t).Ly (d t).hLy (fun z => p.density (t,z))
      (d t).V (p.spatial_regular t ht) ((d t).sV.of_le (by simp)) (p.positive t ht) (d t).pV
      (by rw [perX t ht,perY t ht]; exact p.periodic t ht) (d t).per_V
  have sI t (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (fun z => (M (t,z))⁻¹) :=
    ((hM t ht).1.comp contDiff_fst).inv (fun z => ((hM t ht).2.2 z.1).ne')
  have sR t (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (fun z => (Real.sqrt (M (t,z)))⁻¹) :=
    (((hM t ht).1.comp contDiff_fst).sqrt (fun z => ((hM t ht).2.2 z.1).ne')).inv
      (fun z => (Real.sqrt_pos.mpr ((hM t ht).2.2 z.1)).ne')
  have sA t : ContDiff ℝ 2 (fun z => A (t,z)) :=
    (((d t).sa.of_le (by simp)).comp contDiff_fst).mul ((d t).sV.of_le (by simp))
  have sK t : ContDiff ℝ 2 (fun z => K (t,z)) := (d t).classicalMixedKernel_regular.1
  have hA : ContDiffOn ℝ 2 A (Icc 0 T ×ˢ univ) :=
    ((hd.price.of_le (by simp)).comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
      (fun w hw => ⟨hw.1,mem_univ _⟩)).mul (hd.variance.of_le (by simp))
  have cA := continuousOn_spatial_smooth_jets (Lx := Lx) (Ly := Ly) hT A hA
  have cK := continuousOn_spatial_smooth_jets (Lx := Lx) (Ly := Ly) hT K (hd.mixedKernel.of_le (by simp))
  have cI (j : Fin 6) : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => (M (w.1,z))⁻¹) j w.2) S := by
    simpa only [Real.rpow_one] using p.continuousOn_classical_inverse_moment_jets hT hx.le hy perY hd hj 1 j
  have cR (j : Fin 6) : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => (Real.sqrt (M (w.1,z)))⁻¹) j w.2) S := by
    simpa only [← Real.sqrt_eq_rpow,Real.sqrt_inv] using
      p.continuousOn_classical_inverse_moment_jets hT hx.le hy perY hd hj (1/2) j
  have hMp t (ht : t ∈ Icc 0 T) : PeriodicXY (fun z => M (t,z)) Lx Ly := by
    change PeriodicXY (liftX (classicalConditionalMoment (d t).Ly (fun z => p.density (t,z)) (d t).V)) Lx Ly
    have H := periodic_liftX _ (d t).Lx Ly (hM t ht).2.1
    rwa [perX t ht] at H
  have hAp t (ht : t ∈ Icc 0 T) : PeriodicXY (fun z => A (t,z)) Lx Ly := by
    rw [← perX t ht,← perY t ht]
    exact (periodic_liftX _ _ _ (d t).per_a).mul (d t).per_V
  have hKp t (ht : t ∈ Icc 0 T) : PeriodicXY (fun z => K (t,z)) Lx Ly := by
    rw [← perX t ht,← perY t ht]
    exact (d t).classicalMixedKernel_regular.2
  have hη : ContDiffOn ℝ 2 (fun w : ℝ × (ℝ × ℝ) => (d w.1).eta w.2.2) (Icc 0 T ×ˢ univ) :=
    (hd.factor.of_le (by simp)).comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      (fun w hw => ⟨hw.1,mem_univ _⟩)
  have hb : ContDiffOn ℝ 2 (fun w : ℝ × (ℝ × ℝ) => (d w.1).b w.2.2) (Icc 0 T ×ˢ univ) :=
    (hd.drift.of_le (by simp)).comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      (fun w hw => ⟨hw.1,mem_univ _⟩)
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : PeriodicXY (fun z => p.frozenCoefficient i (t,z)) Lx Ly := by
    fin_cases i
    · exact (hAp t ht).map₂ (hMp t ht) (· / ·)
    · exact (hKp t ht).map₂ ((hMp t ht).map Real.sqrt) (· / ·)
    · change PeriodicXY (fun z => ((d t).eta z.2)^2) Lx Ly
      rw [← perX t ht,← perY t ht]
      exact (periodic_liftY _ _ _ (d t).per_eta).map (· ^ (2 : ℕ))
    · change PeriodicXY (liftY (d t).b) Lx Ly
      rw [← perX t ht,← perY t ht]
      exact periodic_liftY _ _ _ (d t).per_b
  refine ⟨continuousSpatialDerivatives_of_periodic_test_jets hx hy _ ?_ hp ?_,hp⟩
  · intro t ht
    fin_cases i
    · change ContDiff ℝ 2 (fun z => A (t,z)/M (t,z))
      simpa only [div_eq_mul_inv] using (sA t).mul (sI t ht)
    · change ContDiff ℝ 2 (fun z => K (t,z)/Real.sqrt (M (t,z)))
      simpa only [div_eq_mul_inv] using (sK t).mul (sR t ht)
    · exact (((d t).seta.of_le (by simp)).comp contDiff_snd).pow 2
    · exact ((d t).sb.of_le (by simp)).comp contDiff_snd
  · intro j
    fin_cases i
    · change ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
        spatialTestJet (fun z => A (w.1,z)/M (w.1,z)) j w.2) S
      simpa only [div_eq_mul_inv] using continuousOn_spatial_product_jets A (fun w => (M w)⁻¹)
        (fun t _ => sA t) sI cA cI j
    · change ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
        spatialTestJet (fun z => K (w.1,z)/Real.sqrt (M (w.1,z))) j w.2) S
      simpa only [div_eq_mul_inv] using continuousOn_spatial_product_jets K (fun w => (Real.sqrt (M w))⁻¹)
        (fun t _ => sK t) sR cK cR j
    · exact continuousOn_spatial_smooth_jets hT _ (hη.pow 2) j
    · exact continuousOn_spatial_smooth_jets hT _ hb j

/-- Constant extension of the time argument of the frozen coefficients.
On the original time interval each entry is unchanged. -/
def extendedFrozenCoefficient (hT : 0 ≤ T) (i : Fin 4) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  p.frozenCoefficient i ((scalarTimeClamp T hT w.1).val,w.2)

theorem extendedFrozenCoefficient_spatialDerivatives
    {hT : 0 < T} (i : Fin 4)
    (hi : ContinuousSpatialDerivatives (p.frozenCoefficient i) (Icc 0 T)) :
    ContinuousSpatialDerivatives (p.extendedFrozenCoefficient hT.le i) univ :=
  hi.reparametrize (fun s => (scalarTimeClamp T hT.le s).val)
    (continuous_subtype_val.comp (scalarTimeClamp T hT.le).continuous).continuousOn
    (fun s _ => (scalarTimeClamp T hT.le s).2)

/-- The generator on the plane whose projection is the frozen
generator of the classical comparator. -/
def frozenPlanarField {hT : 0 < T}
    (h : ∀ i, ContinuousSpatialDerivatives (p.frozenCoefficient i) (Icc 0 T)) : PlanarCoefficientField where
  drift := ![fun w => -(p.extendedFrozenCoefficient hT.le 0 w)/2,p.extendedFrozenCoefficient hT.le 3]
  covariance := fun i => p.extendedFrozenCoefficient hT.le ⟨i.val,i.isLt.trans (by decide)⟩
  drift_measurable := by
    have H (i : Fin 4) : Measurable (p.extendedFrozenCoefficient hT.le i) :=
      (continuousOn_univ.mp (by simpa only [univ_prod_univ] using
        (p.extendedFrozenCoefficient_spatialDerivatives (hT := hT) i (h i)).value)).measurable
    intro i
    fin_cases i
    · exact (H 0).neg.div_const 2
    · exact H 3
  covariance_measurable := by
    intro i
    exact (continuousOn_univ.mp (by simpa only [univ_prod_univ] using
      (p.extendedFrozenCoefficient_spatialDerivatives (hT := hT) ⟨i.val,i.isLt.trans (by decide)⟩ (h _)).value)).measurable

/-- Uniformly positive pivots and bounded correlation give the uniform
ellipticity of the genuine frozen covariance. -/
theorem frozenPlanarField_elliptic {hT : 0 < T} {ρmax : ℝ} (hρmax : ρmax < 1)
    (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hρ : ∀ t ∈ Icc 0 T, ∀ z, |(d t).rho z| ≤ ρmax)
    (hF : ∀ i, ContinuousSpatialDerivatives (p.frozenCoefficient i) (Icc 0 T))
    (hper : ∀ i t, t ∈ Icc 0 T → PeriodicXY (fun z => p.frozenCoefficient i (t,z)) Lx Ly) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t z u v, let G := p.frozenPlanarField (hT := hT) hF
      ε*(u^2+v^2) ≤ G.covariance 0 (t,z)*u^2+2*G.covariance 1 (t,z)*u*v+G.covariance 2 (t,z)*v^2 := by
  let S := Icc (0 : ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hS : S ⊆ Icc (0 : ℝ) T ×ˢ (univ : Set (ℝ × ℝ)) := fun _ h => ⟨h.1,mem_univ _⟩
  have hM (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
      0 < classicalConditionalMoment (d t).Ly (fun z => p.density (t,z)) (d t).V x :=
    (classicalConditionalMoment_regular (d t).Lx (d t).Ly (d t).hLy (fun z => p.density (t,z))
      (d t).V (p.spatial_regular t ht) ((d t).sV.of_le (by simp)) (p.positive t ht) (d t).pV
      (by rw [perX t ht,perY t ht]; exact p.periodic t ht) (d t).per_V).2.2 x
  have hA (w : ℝ × (ℝ × ℝ)) (ht : w.1 ∈ Icc 0 T) : 0 < p.frozenCoefficient 0 w :=
    div_pos (mul_pos ((d w.1).pa w.2.1) ((d w.1).pV w.2)) (hM w.1 ht w.2.1)
  have hE (w : ℝ × (ℝ × ℝ)) : 0 < p.frozenCoefficient 2 w :=
    sq_pos_of_pos ((d w.1).peta w.2.2)
  obtain ⟨α,hα,hAl⟩ := hc.exists_forall_le' ((hF 0).value.mono hS) (fun w hw => hA w hw.1)
  obtain ⟨η,hη,hEl⟩ := hc.exists_forall_le' ((hF 2).value.mono hS) (fun w _ => hE w)
  let ε := (1-ρmax)*min α η
  refine ⟨ε,mul_pos (sub_pos.mpr hρmax) (lt_min hα hη),?_⟩
  intro t z u v
  let s := (scalarTimeClamp T hT.le t).val
  have hs : s ∈ Icc 0 T := (scalarTimeClamp T hT.le t).2
  let A := p.frozenCoefficient 0 (s,z)
  let C := p.frozenCoefficient 1 (s,z)
  let E := p.frozenCoefficient 2 (s,z)
  have hAl' : α ≤ A :=
    periodic_cell_le (E := OrderDual ℝ) hx hy (fun z => p.frozenCoefficient 0 (s,z))
      (hper 0 s hs).1 (hper 0 s hs).2 α (fun w hw => hAl (s,w) ⟨hs,hw⟩) z
  have hEl' : η ≤ E :=
    periodic_cell_le (E := OrderDual ℝ) hx hy (fun z => p.frozenCoefficient 2 (s,z))
      (hper 2 s hs).1 (hper 2 s hs).2 η (fun w hw => hEl (s,w) ⟨hs,hw⟩) z
  have hAp : 0 < A := hA _ hs
  have hEp : 0 < E := hE _
  have hC : C = (d s).rho z * Real.sqrt A * Real.sqrt E := by
    change (d s).rho z*(d s).eta z.2*Real.sqrt ((d s).a z.1*(d s).V z) /
        Real.sqrt (classicalConditionalMoment (d s).Ly (fun z => p.density (s,z)) (d s).V z.1) =
      (d s).rho z * Real.sqrt (((d s).a z.1*(d s).V z) /
        classicalConditionalMoment (d s).Ly (fun z => p.density (s,z)) (d s).V z.1) *
        Real.sqrt (((d s).eta z.2)^2)
    rw [Real.sqrt_sq ((d s).peta z.2).le,
      Real.sqrt_div (mul_pos ((d s).pa z.1) ((d s).pV z)).le]
    ring
  have H := correlation_coercivity_uniform ((d s).rho z) ρmax (Real.sqrt A*u) (Real.sqrt E*v) (hρ s hs z)
  have hL : min α η*(u^2+v^2) ≤ A*u^2+E*v^2 := by
    have h₁ := mul_le_mul_of_nonneg_right ((min_le_left α η).trans hAl') (sq_nonneg u)
    have h₂ := mul_le_mul_of_nonneg_right ((min_le_right α η).trans hEl') (sq_nonneg v)
    linarith
  change ε*(u^2+v^2) ≤ A*u^2+2*C*u*v+E*v^2
  calc
    _ ≤ (1-ρmax)*(A*u^2+E*v^2) := by
      convert mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hρmax.le) using 1
      dsimp [ε]
      ring
    _ ≤ _ := by
      rw [hC]
      rw [mul_pow,mul_pow,Real.sq_sqrt hAp.le,Real.sq_sqrt hEp.le] at H
      linarith


/-- The extension is spatially periodic and has a uniform second-order
budget on the full time axis. -/
theorem frozenPlanarField_spatial_bounds {hT : 0 < T} (hx : 0 < Lx) (hy : 0 < Ly)
    (hF : ∀ i, ContinuousSpatialDerivatives (p.frozenCoefficient i) (Icc 0 T))
    (hper : ∀ i t, t ∈ Icc 0 T → PeriodicXY (fun z => p.frozenCoefficient i (t,z)) Lx Ly) :
    let G := p.frozenPlanarField (hT := hT) hF
    (∀ i, ContinuousSpatialDerivatives (G.drift i) univ ∧
      ∀ t, PeriodicXY (fun z => G.drift i (t,z)) Lx Ly) ∧
    (∀ i, ContinuousSpatialDerivatives (G.covariance i) univ ∧
      ∀ t, PeriodicXY (fun z => G.covariance i (t,z)) Lx Ly) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t,
      (∀ i, GaussianProfileDerivativeBound 2 (fun z => G.drift i (t,z)) B) ∧
      (∀ i, GaussianProfileDerivativeBound 2 (fun z => G.covariance i (t,z)) B) := by
  intro G
  have K (i : Fin 4) := (hF i).periodic_global_budget isCompact_Icc hx hy (hper i)
  choose B hB₀ hB using K
  let C := ∑ i : Fin 4, B i
  have hc : 0 ≤ C := Finset.sum_nonneg (fun i _ => hB₀ i)
  have hC (i : Fin 4) : B i ≤ C :=
    Finset.single_le_sum (fun j _ => hB₀ j) (Finset.mem_univ _)
  have hFl (i : Fin 4) := p.extendedFrozenCoefficient_spatialDerivatives (hT := hT) i (hF i)
  have hpl (i : Fin 4) (t : ℝ) : PeriodicXY (fun z => p.extendedFrozenCoefficient hT.le i (t,z)) Lx Ly :=
    hper i _ (scalarTimeClamp T hT.le t).2
  have hBl (i : Fin 4) (t : ℝ) :
      GaussianProfileDerivativeBound 2 (fun z => p.extendedFrozenCoefficient hT.le i (t,z)) C :=
    (hB i _ (scalarTimeClamp T hT.le t).2).mono (hC i)
  refine ⟨?_,?_,C,hc,?_⟩
  · intro i
    fin_cases i
    · change ContinuousSpatialDerivatives (G.drift 0) univ ∧
        ∀ t, PeriodicXY (fun z => G.drift 0 (t,z)) Lx Ly
      have h : G.drift 0 = fun w => (-1/2 : ℝ)*p.extendedFrozenCoefficient hT.le 0 w := by
        funext w
        change -(p.extendedFrozenCoefficient hT.le 0 w)/2 = _
        ring
      rw [h]
      exact ⟨(hFl 0).const_mul _,fun t => (hpl 0 t).map ((-1/2 : ℝ)* ·)⟩
    · exact ⟨hFl 3,hpl 3⟩
  · intro i
    let j : Fin 4 := ⟨i.val,i.isLt.trans (by decide)⟩
    exact ⟨hFl j,hpl j⟩
  · intro t
    refine ⟨?_,fun i => hBl ⟨i.val,i.isLt.trans (by decide)⟩ t⟩
    intro i
    fin_cases i
    · change GaussianProfileDerivativeBound 2 (fun z => G.drift 0 (t,z)) C
      have h : (fun z => G.drift 0 (t,z)) =
          fun z => (-1/2 : ℝ)*p.extendedFrozenCoefficient hT.le 0 (t,z) := by
        funext z
        change -(p.extendedFrozenCoefficient hT.le 0 (t,z))/2 = _
        ring
      rw [h]
      apply ((hBl 0 t).const_mul (-1/2)).mono
      rw [abs_of_nonpos (by norm_num : (-1/2 : ℝ) ≤ 0)]
      linarith
    · exact hBl 3 t


end LSV.ClassicalCalibratedPeriodicSolution

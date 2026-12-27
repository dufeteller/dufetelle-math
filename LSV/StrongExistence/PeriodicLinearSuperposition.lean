/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicLinearEulerDefects
import LSV.PlanarPathOriginalSDE

/-! A continuous-path law with the prescribed one-time probabilities of
a classical periodic linear forward equation. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace LSV.ClassicalPeriodicForwardData

variable {d : PlanarCoefficientField} {p pdot : ℝ × (ℝ × ℝ) → ℝ} {T Lx Ly : ℝ}
  (D : ClassicalPeriodicForwardData d p pdot T Lx Ly)

def cellLaw (hT : 0 ≤ T) (t : ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  let s := scalarTimeClamp T hT t
  ⟨(rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal (p (s.val,z))), by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ (fun z => D.density_positive _ s.2 z)),
      D.density_mass _ s.2,ENNReal.ofReal_one]
    rw [rectangleMeasure,Measure.prod_restrict]
    exact (D.density.spatial _ s.2).continuous.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)⟩

theorem cellLaw_integral (hT : 0 ≤ T) (t : ℝ) (ht : t ∈ Icc 0 T) (φ : ℝ × ℝ → ℝ) :
    (∫ x, φ x ∂(D.cellLaw hT t : Measure _)) =
      ∫ x, p (t,x)*φ x ∂rectangleMeasure Lx Ly := by
  change (∫ x, φ x ∂(rectangleMeasure Lx Ly).withDensity
    (fun z => ENNReal.ofReal (p ((scalarTimeClamp T hT t).val,z)))) = _
  rw [scalarTimeClamp_value T hT t ht,
    integral_withDensity_eq_integral_toReal_smul (D.density.spatial _ ht).continuous.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (D.density_positive t ht _),smul_eq_mul]

theorem cellLaw_continuous (hT : 0 ≤ T) : Continuous (D.cellLaw hT) := by
  let c : ℝ → ℝ := fun t => (scalarTimeClamp T hT t).val
  have hc : Continuous c := continuous_subtype_val.comp (scalarTimeClamp T hT).continuous
  have hC (t : ℝ) : c t ∈ Icc 0 T := (scalarTimeClamp T hT t).2
  have hP : Continuous (fun w : ℝ × (ℝ × ℝ) => p (c w.1,w.2)) :=
    D.density.value.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨hC z.1,mem_univ _⟩)
  refine continuous_iff_continuousAt.mpr (fun t => ?_)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  have H (s : ℝ) : (∫ x, φ x ∂(D.cellLaw hT s : Measure _)) =
      ∫ x, p (c s,x)*φ x ∂rectangleMeasure Lx Ly := by
    have hc' : (scalarTimeClamp T hT (c s)).val = c s := scalarTimeClamp_value T hT (c s) (hC s)
    have hQ : D.cellLaw hT s = D.cellLaw hT (c s) := by
      apply Subtype.ext
      change (rectangleMeasure Lx Ly).withDensity (fun x => ENNReal.ofReal (p (c s,x))) =
        (rectangleMeasure Lx Ly).withDensity (fun x => ENNReal.ofReal (p ((scalarTimeClamp T hT (c s)).val,x)))
      rw [hc']
    rw [hQ,D.cellLaw_integral hT (c s) (hC s)]
  have he : Continuous (fun s => ∫ x, p (c s,x)*φ x ∂rectangleMeasure Lx Ly) := by
    have M : rectangleMeasure Lx Ly = volume.restrict (Icc 0 Lx ×ˢ Icc 0 Ly) :=
      Measure.prod_restrict _ _
    simp_rw [M]
    exact continuous_parametric_integral_of_continuous (hP.mul (φ.continuous.comp continuous_snd))
      (isCompact_Icc.prod isCompact_Icc)
  simpa only [H] using (show Tendsto _ (𝓝 t) _ from he.continuousAt)

include D

theorem eulerStep_update_continuous (t h : ℝ) (hh : 0 < h) :
    let S := d.eulerStep t h
    Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => S.update w.1 w.2) := by
  intro S
  let a := fun i z => averageCovariance d i ((t,h),z)
  let b := fun i z => averageDrift d i ((t,h),z)
  let L := fun i z => averageCholesky d i ((t,h),z)
  have heA (i : Fin 3) (z : ℝ × ℝ) :
      planarCellIntegral (d.covariance i) t h z = h*a i z := by
    have H := congrFun (averageCovariance_eq d i t h hh) z
    change a i z = planarCellIntegral (d.covariance i) t h z / h at H
    exact ((eq_div_iff hh.ne').mp H).symm.trans (mul_comm _ _)
  have heB (i : Fin 2) (z : ℝ × ℝ) :
      planarCellIntegral (d.drift i) t h z = h*b i z := by
    have H := congrFun (averageDrift_eq d i t h hh) z
    change b i z = planarCellIntegral (d.drift i) t h z / h at H
    exact ((eq_div_iff hh.ne').mp H).symm.trans (mul_comm _ _)
  have heL (i : Fin 3) (z : ℝ × ℝ) :
      planarCholesky (planarCellIntegral (d.covariance 0) t h z)
        (planarCellIntegral (d.covariance 1) t h z) (planarCellIntegral (d.covariance 2) t h z) i =
        Real.sqrt h*L i z := by
    rw [heA 0,heA 1,heA 2]
    have H := planarCholesky_parabolic_scale (a 0 z) (a 1 z) (a 2 z) (Real.sqrt h)
      (Real.sqrt_pos.mpr hh) i
    rwa [Real.sq_sqrt hh.le] at H
  have hEq : (fun w : (ℝ × ℝ) × (ℝ × ℝ) => S.update w.1 w.2) =
      fun w => (w.1.1 + h*b 0 w.1 + Real.sqrt h*L 0 w.1*w.2.1,
        w.1.2 + h*b 1 w.1 + Real.sqrt h*L 1 w.1*w.2.1 + Real.sqrt h*L 2 w.1*w.2.2) := by
    funext w
    dsimp only [S,PlanarGaussianStep.update,PlanarCoefficientField.eulerStep]
    rw [heB 0,heB 1,heL 0,heL 1,heL 2]
  have hb (i : Fin 2) : Continuous (b i) := ((D.average_spatial.1 i).spatial _ (mem_univ _)).continuous
  have hL (i : Fin 3) : Continuous (L i) :=
    ((D.cholesky_continuousSpatialDerivatives i).spatial _ (mem_univ _)).continuous
  rw [hEq]
  fun_prop

omit D in
theorem eulerStep_equivariant (t h : ℝ) (shift : ℝ × ℝ)
    (hb : ∀ i s, Function.Periodic (fun z => d.drift i (s,z)) shift)
    (ha : ∀ i s, Function.Periodic (fun z => d.covariance i (s,z)) shift) :
    ∀ x g, (d.eulerStep t h).update (x+shift) g = (d.eulerStep t h).update x g+shift := by
  have hA (i : Fin 3) (x : ℝ × ℝ) :
      planarCellIntegral (d.covariance i) t h (x+shift) = planarCellIntegral (d.covariance i) t h x :=
    integral_congr_ae (ae_of_all _ (fun s => ha i s x))
  have hB (i : Fin 2) (x : ℝ × ℝ) :
      planarCellIntegral (d.drift i) t h (x+shift) = planarCellIntegral (d.drift i) t h x :=
    integral_congr_ae (ae_of_all _ (fun s => hb i s x))
  intro x g
  simp only [PlanarGaussianStep.update,PlanarCoefficientField.eulerStep,hA,hB]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

/-- The spatial derivative budgets give the bounded Lipschitz coefficients
needed for the Gaussian approximation and Brownian reconstruction. -/
theorem stochastic_bounds :
    ∃ (K : ℝ) (L : ℝ≥0) (ε : ℝ), 0 ≤ K ∧ 0 < ε ∧
      (∀ᵐ s ∂volume, ∀ i z, ‖d.drift i (s,z)‖ ≤ K) ∧
      (∀ᵐ s ∂volume, ∀ i z, ‖d.covariance i (s,z)‖ ≤ K) ∧
      (∀ᵐ s ∂volume, ∀ i, LipschitzWith L (fun z => d.drift i (s,z))) ∧
      (∀ᵐ s ∂volume, ∀ i, LipschitzWith L (fun z => d.covariance i (s,z))) ∧
      ∀ᵐ s ∂volume, ∀ z u v, ε*(u^2+v^2) ≤
        d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+d.covariance 2 (s,z)*v^2 := by
  obtain ⟨K,hK,hb⟩ := D.uniform_bounds
  obtain ⟨ε,hε,hell⟩ := D.elliptic
  let L : ℝ≥0 := ⟨K,hK⟩
  have hbd : ∀ᵐ s ∂volume, ∀ i z, ‖d.drift i (s,z)‖ ≤ K := ae_of_all _ (fun s i z => by
    simpa only [norm_iteratedFDeriv_zero] using ((hb s).1 i).bound z 0 (by decide))
  have hbc : ∀ᵐ s ∂volume, ∀ i z, ‖d.covariance i (s,z)‖ ≤ K := ae_of_all _ (fun s i z => by
    simpa only [norm_iteratedFDeriv_zero] using ((hb s).2 i).bound z 0 (by decide))
  have hLd : ∀ᵐ s ∂volume, ∀ i, LipschitzWith L (fun z => d.drift i (s,z)) := ae_of_all _ (fun s i =>
    lipschitzWith_of_nnnorm_fderiv_le (((hb s).1 i).smooth.differentiable (by norm_num)) (fun z => by
      apply NNReal.coe_le_coe.mp
      change ‖fderiv ℝ _ z‖ ≤ K
      simpa only [norm_iteratedFDeriv_one] using ((hb s).1 i).bound z 1 (by decide)))
  have hLc : ∀ᵐ s ∂volume, ∀ i, LipschitzWith L (fun z => d.covariance i (s,z)) := ae_of_all _ (fun s i =>
    lipschitzWith_of_nnnorm_fderiv_le (((hb s).2 i).smooth.differentiable (by norm_num)) (fun z => by
      apply NNReal.coe_le_coe.mp
      change ‖fderiv ℝ _ z‖ ≤ K
      simpa only [norm_iteratedFDeriv_one] using ((hb s).2 i).bound z 1 (by decide)))
  exact ⟨K,L,ε,hK,hε,hbd,hbc,hLd,hLc,ae_of_all _ hell⟩

/-- A subsequential limit of the actual Gaussian Euler path laws has
the requested projected marginal at every time and solves the frozen
generator martingale problem on the same path space. -/
theorem exists_periodic_linear_superposition (hT : 0 < T)
    (hx : 0 < Lx) (hy : 0 < Ly) [Fact (0 < Lx)] [Fact (0 < Ly)] :
    ∃ P : ProbabilityMeasure (VectorPath T),
      P.map (fun x => x ⟨0,le_rfl,hT.le⟩) = D.cellLaw hT.le 0 ∧
      (∀ t : Icc (0 : ℝ) T, P.map (fun x => rectangularTorusPoint Lx Ly (x t)) =
        (D.cellLaw hT.le t.val).map (rectangularTorusPoint Lx Ly)) ∧
      d.PathCovarianceMartingales T hT.le P := by
  obtain ⟨K,L,ε,hK,hε,hbd,hbc,hLd,hLc,hell⟩ := D.stochastic_bounds
  let Q := D.cellLaw hT.le
  obtain ⟨P,σ,hσ,hlim,hinit,_⟩ :=
    d.euler_exists_continuous_path_limit ε K T hε hK hT hbd hbc hell (Q 0)
  obtain ⟨e,he₀,he,hmax⟩ := D.grid_error_vanishes hT hx hy
  refine ⟨P,hinit,?_,d.euler_limit_covariance_martingales ε K T hε hK hT L hbd hLd hbc hLc
    hell (Q 0) σ hσ P hlim⟩
  apply d.periodic_marginals_of_euler_defect T hT Lx Ly Q (D.cellLaw_continuous hT.le).continuousOn
    e he₀ he ?_ P σ hσ hlim
  intro n k hk h S φ hcφ hpφ B hB ψ
  let t := (k : ℝ)*h
  have hh : 0 < h := planarEulerMesh_pos T hT n
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hh.le
  have htT : t+h ≤ T := by
    have hh' : (k : ℝ)+1 ≤ (n+1 : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hk
    have H := mul_le_mul_of_nonneg_right hh' hh.le
    rw [planarEulerMesh_covers T n] at H
    simpa only [add_mul,one_mul,t] using H
  have H := D.local_test_error hx hy ht hh htT φ hcφ hpφ B hB
  have hxx (f : ℝ × ℝ → ℝ) (hf : PeriodicXY f Lx Ly) :
      Function.Periodic f (Lx,0) ∧ Function.Periodic f (0,Ly) := by
    refine ⟨?_,?_⟩
    · rintro ⟨x,y⟩
      simpa only [Prod.mk_add_mk,add_zero] using hf.1 y x
    · rintro ⟨x,y⟩
      simpa only [Prod.mk_add_mk,add_zero] using hf.2 x y
  have hp := S.periodic_test_kernel Lx Ly (D.eulerStep_update_continuous t h hh)
    (eulerStep_equivariant (d := d) t h (Lx,0) (fun i s => (hxx _ (D.drift_periodic i s)).1)
      (fun i s => (hxx _ (D.covariance_periodic i s)).1))
    (eulerStep_equivariant (d := d) t h (0,Ly) (fun i s => (hxx _ (D.drift_periodic i s)).2)
      (fun i s => (hxx _ (D.covariance_periodic i s)).2)) φ hcφ hpφ B hB
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  have hEq : ((k+1 : ℕ) : ℝ)*h = t+h := by push_cast; dsimp [t]; ring
  change |(∫ x, ψ x ∂(D.cellLaw hT.le t : Measure _)) -
    (∫ x, φ x ∂(D.cellLaw hT.le (((k+1 : ℕ) : ℝ)*h) : Measure _))| ≤ _
  rw [hEq,D.cellLaw_integral hT.le t ⟨ht,by linarith⟩,D.cellLaw_integral hT.le (t+h) ⟨by linarith,htT⟩]
  exact H.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmax n k hk) hh.le)
    ((norm_nonneg _).trans (hB 0)))

omit D in
/-- Reconstruct the genuine Itô integrals on the same path measure
that has all prescribed projected one-time laws. -/
theorem exists_periodic_linear_brownian_sde
    (c : OriginalLSVCoefficientValues) (hT : 0 < c.T) [Fact (0 ≤ c.T)]
    (D' : ClassicalPeriodicForwardData d p pdot c.T Lx Ly)
    (hx : 0 < Lx) (hy : 0 < Ly) [Fact (0 < Lx)] [Fact (0 < Ly)] :
    ∃ P : ProbabilityMeasure (VectorPath c.T),
      P.map (fun x => x ⟨0,le_rfl,hT.le⟩) = D'.cellLaw hT.le 0 ∧
      (∀ t : Icc (0 : ℝ) c.T, P.map (fun x => rectangularTorusPoint Lx Ly (x t)) =
        (D'.cellLaw hT.le t.val).map (rectangularTorusPoint Lx Ly)) ∧
      c.HasPlanarBrownianPathSDE hT.le d P := by
  obtain ⟨P,h₀,hp,hM,hQ₀,hQ₁,hQ₂⟩ := D'.exists_periodic_linear_superposition hT hx hy
  obtain ⟨K,L,ε,hK,hε,hbd,hbc,_,hLc,hell⟩ := D'.stochastic_bounds
  exact ⟨P,h₀,hp,c.planar_path_martingales_original_sde hT d ε K L hε hK hbd hbc hLc hell
    P hM hQ₀ hQ₁ hQ₂⟩

end LSV.ClassicalPeriodicForwardData

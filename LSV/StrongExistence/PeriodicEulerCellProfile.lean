/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ContinuousSpatialTimeAverage
import LSV.StrongExistence.PeriodicSpatialDerivatives
import LSV.PlanarAdjointGaussianEnvelope

/-! Regularity of Euler profiles on a periodic cylinder. Time intervals
are averaged before taking the Cholesky factor. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology

noncomputable section

namespace LSV

/-- Linear averaging preserves the spatial periods and uses the same
covariance ellipticity constant on the extended time axis. -/
theorem continuousCellAverage_periodic
    (f : ℝ × (ℝ × ℝ) → ℝ) (Lx Ly : ℝ)
    (hp : ∀ t, PeriodicXY (fun z => f (t,z)) Lx Ly) (a : ℝ × ℝ) :
    PeriodicXY (fun z => continuousCellAverage f (a,z)) Lx Ly := by
  refine ⟨fun y x => ?_,fun x y => ?_⟩
  · exact integral_congr_ae (ae_of_all _ (fun u => (hp (a.1+a.2*u)).1 y x))
  · exact integral_congr_ae (ae_of_all _ (fun u => (hp (a.1+a.2*u)).2 x y))

theorem continuousCellAverage_covariance_elliptic
    (c : Fin 3 → ℝ × (ℝ × ℝ) → ℝ) (hc : ∀ i, Continuous (c i)) (ε : ℝ)
    (hell : ∀ t x u v, ε*(u^2+v^2) ≤ c 0 (t,x)*u^2+2*c 1 (t,x)*u*v+c 2 (t,x)*v^2)
    (a : ℝ × ℝ) (x : ℝ × ℝ) (u v : ℝ) :
    ε*(u^2+v^2) ≤ continuousCellAverage (c 0) (a,x)*u^2+
      2*continuousCellAverage (c 1) (a,x)*u*v+continuousCellAverage (c 2) (a,x)*v^2 := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  let A (i : Fin 3) (z : ℝ) := c i (a.1+a.2*z,x)
  have hi (i : Fin 3) : Integrable (A i) μ :=
    ((hc i).comp (show Continuous (fun z : ℝ => (a.1+a.2*z,x)) by fun_prop)).continuousOn.integrableOn_compact
      isCompact_Icc
  have H := integral_mono (integrable_const (μ := μ) (ε*(u^2+v^2)))
    (((hi 0).mul_const (u^2)).add ((hi 1).mul_const (2*u*v)) |>.add ((hi 2).mul_const (v^2)))
    (fun z => by
      change ε*(u^2+v^2) ≤ A 0 z*u^2+A 1 z*(2*u*v)+A 2 z*v^2
      have hh := hell (a.1+a.2*z) x u v
      change ε*(u^2+v^2) ≤ A 0 z*u^2+2*A 1 z*u*v+A 2 z*v^2 at hh
      linarith)
  have hμ : μ.real univ = 1 := by simp [μ,Measure.real,Real.volume_Icc]
  have H₂ := integral_add (((hi 0).mul_const (u^2)).add ((hi 1).mul_const (2*u*v)))
    ((hi 2).mul_const (v^2))
  have H₁ := integral_add ((hi 0).mul_const (u^2)) ((hi 1).mul_const (2*u*v))
  simp only [Pi.add_apply] at H H₁ H₂
  rw [integral_const,hμ,one_smul,H₂,H₁] at H
  simp only [integral_mul_const] at H
  change _ ≤ (∫ z, A 0 z ∂μ)*u^2+2*(∫ z, A 1 z ∂μ)*u*v+(∫ z, A 2 z ∂μ)*v^2
  linarith

/-- The spatial regularity of the Cholesky pivots follows by smooth
composition on the open positive-definite region. -/
theorem continuousSpatialDerivatives_planarCholesky
    {P : Type*} [TopologicalSpace P] {K : Set P}
    (c : Fin 3 → P × (ℝ × ℝ) → ℝ) (hc : ∀ i, ContinuousSpatialDerivatives (c i) K)
    (ε : ℝ) (hε : 0 < ε)
    (hell : ∀ t ∈ K, ∀ x u v, ε*(u^2+v^2) ≤
      c 0 (t,x)*u^2+2*c 1 (t,x)*u*v+c 2 (t,x)*v^2) (i : Fin 3) :
    ContinuousSpatialDerivatives (fun w => planarCholesky (c 0 w) (c 1 w) (c 2 w) i) K := by
  let A := fun w => (c 0 w,c 1 w,c 2 w)
  let U : Set (ℝ × (ℝ × ℝ)) := {z | 0 < z.1 ∧ 0 < z.2.2-z.2.1^2/z.1}
  have hU : IsOpen U := by
    let V : Set (ℝ × (ℝ × ℝ)) := {z | 0 < z.1}
    have hV : IsOpen V := isOpen_lt continuous_const continuous_fst
    have hc' : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => z.2.2-z.2.1^2/z.1) V :=
      continuous_snd.snd.continuousOn.sub
        ((continuous_snd.fst.pow 2).continuousOn.div continuous_fst.continuousOn
          (fun _ hz => ne_of_gt hz))
    exact hc'.isOpen_inter_preimage hV isOpen_Ioi
  have hg : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => planarCholesky z.1 z.2.1 z.2.2 i) U :=
    fun z hz => (planarCholesky_contDiffAt _ _ _ z contDiff_fst.contDiffAt
      contDiff_snd.fst.contDiffAt contDiff_snd.snd.contDiffAt hz.1 hz.2 i).contDiffWithinAt
  have hm : MapsTo A (K ×ˢ univ) U := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := planar_elliptic_pivots _ _ _ ε hε (hell w.1 hw.1 w.2)
    exact ⟨hε.trans_le h₁,hε.trans_le h₂⟩
  exact ((hc 0).prodMk ((hc 1).prodMk (hc 2))).comp _ U hU hg hm

/-- The spatial jets of the actual Gaussian source are continuous in
the parameters, with the original two positive Cholesky pivots. -/
theorem ContinuousSpatialDerivatives.planarAdjointGaussianSource
    {P : Type*} [TopologicalSpace P] {K : Set P}
    (p m₁ m₂ a b c : P × (ℝ × ℝ) → ℝ)
    (hp : ContinuousSpatialDerivatives p K)
    (h₁ : ContinuousSpatialDerivatives m₁ K) (h₂ : ContinuousSpatialDerivatives m₂ K)
    (ha : ContinuousSpatialDerivatives a K) (hb : ContinuousSpatialDerivatives b K)
    (hc : ContinuousSpatialDerivatives c K)
    (ha₀ : ∀ w ∈ K ×ˢ univ, 0 < a w) (hc₀ : ∀ w ∈ K ×ˢ univ, 0 < c w)
    (z : ℝ × ℝ) :
    ContinuousSpatialDerivatives (fun w => LSV.planarAdjointGaussianSource
      (fun x => p (w.1,x)) (fun x => m₁ (w.1,x)) (fun x => m₂ (w.1,x)) (fun x => a (w.1,x))
        (fun x => b (w.1,x)) (fun x => c (w.1,x)) w.2 z) K := by
  let Z₁ : P × (ℝ × ℝ) → ℝ := fun _ => z.1
  let Z₂ : P × (ℝ × ℝ) → ℝ := fun _ => z.2
  have hZ₁ : ContinuousSpatialDerivatives Z₁ K := of_parameter (fun _ => z.1) continuousOn_const
  have hZ₂ : ContinuousSpatialDerivatives Z₂ K := of_parameter (fun _ => z.2) continuousOn_const
  have hAi := ha.inv (fun w hw => (ha₀ w hw).ne')
  have hCi := hc.inv (fun w hw => (hc₀ w hw).ne')
  let u := fun w => (Z₁ w-m₁ w)*(a w)⁻¹
  let v := fun w => (Z₂ w-m₂ w-b w*u w)*(c w)⁻¹
  have hu : ContinuousSpatialDerivatives u K := (hZ₁.sub h₁).mul hAi
  have hv : ContinuousSpatialDerivatives v K := ((hZ₂.sub h₂).sub (hb.mul hu)).mul hCi
  have hh := hp.mul ((((hAi.mul hCi).const_mul ((2*Real.pi)⁻¹))).mul
    (((hu.mul hu).add (hv.mul hv)).const_mul (-1/2)).exp)
  refine hh.congr ?_
  intro w hw
  change p w * planarTriangularGaussianDensity (m₁ w) (m₂ w) (a w) (b w) (c w) z = _
  rw [planarTriangularGaussianDensity_eq_quadratic _ _ _ _ _ (ha₀ w hw) (hc₀ w hw)]
  congr 1
  dsimp only [u,v,Z₁,Z₂]
  rw [planarGaussianQuadratic]
  simp only [div_eq_mul_inv]
  ring_nf


/-- The order-two spatial budget stays uniform after averaging. -/
theorem continuousCellAverage_spatial_budget
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : ContinuousSpatialDerivatives f univ)
    (B : ℝ) (hB : ∀ t, GaussianProfileDerivativeBound 2 (fun z => f (t,z)) B) :
    ContinuousSpatialDerivatives (continuousCellAverage f) univ ∧
    ∀ a : ℝ × ℝ, GaussianProfileDerivativeBound 2 (fun z => continuousCellAverage f (a,z)) B := by
  have hb₁ (t : ℝ) (z : ℝ × ℝ) : ‖fderiv ℝ (fun y => f (t,y)) z‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_one] using (hB t).bound z 1 (by decide)
  have hb₂ (t : ℝ) (z : ℝ × ℝ) : ‖fderiv ℝ (fderiv ℝ (fun y => f (t,y))) z‖ ≤ B := by
    simpa only [spatial_norm_iteratedFDeriv_two] using (hB t).bound z 2 (by decide)
  obtain ⟨H,h₁,h₂⟩ := hf.cellAverage f B (fun t z => ⟨hb₁ t z,hb₂ t z⟩)
  have hμ : (volume.restrict (Icc (0 : ℝ) 1)).real (univ : Set ℝ) = 1 := by
    simp [Measure.real,Real.volume_Icc]
  refine ⟨H,fun a => ⟨H.spatial a (mem_univ a),?_⟩⟩
  intro z n hn
  interval_cases n
  · rw [norm_iteratedFDeriv_zero]
    simpa only [continuousCellAverage,hμ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := volume.restrict (Icc (0:ℝ) 1))
        (f := fun u => f (a.1+a.2*u,z))
        (C := B) (ae_of_all _ (fun u => by
          simpa only [norm_iteratedFDeriv_zero] using (hB (a.1+a.2*u)).bound z 0 (by decide)))
  · rw [norm_iteratedFDeriv_one,h₁]
    simpa only [continuousCellAverage,hμ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := volume.restrict (Icc (0:ℝ) 1))
        (C := B) (ae_of_all _ (fun u => hb₁ (a.1+a.2*u) z))
  · rw [spatial_norm_iteratedFDeriv_two,h₂]
    simpa only [continuousCellAverage,hμ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := volume.restrict (Icc (0:ℝ) 1))
        (C := B) (ae_of_all _ (fun u => hb₂ (a.1+a.2*u) z))


end LSV

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicEulerCellProfile
import LSV.StrongExistence.PeriodicEulerAdjoint
import LSV.StrongExistence.PeriodicEulerLawLimit

/-! Local Euler consistency for the linear periodic forward equation
associated with a fixed coefficient field. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology NNReal ENNReal

noncomputable section

namespace LSV

/-- The classical linear forward equation on a periodic rectangle.
The coefficient field is defined on the real time axis, with the original
equation imposed on the specified interval. -/
structure ClassicalPeriodicForwardData
    (d : PlanarCoefficientField) (p pdot : ℝ × (ℝ × ℝ) → ℝ) (T Lx Ly : ℝ) : Prop where
  drift : ∀ i, ContinuousSpatialDerivatives (d.drift i) univ
  covariance : ∀ i, ContinuousSpatialDerivatives (d.covariance i) univ
  drift_periodic : ∀ i t, PeriodicXY (fun z => d.drift i (t,z)) Lx Ly
  covariance_periodic : ∀ i t, PeriodicXY (fun z => d.covariance i (t,z)) Lx Ly
  uniform_bounds : ∃ K : ℝ, 0 ≤ K ∧ ∀ t,
    (∀ i, GaussianProfileDerivativeBound 2 (fun z => d.drift i (t,z)) K) ∧
    (∀ i, GaussianProfileDerivativeBound 2 (fun z => d.covariance i (t,z)) K)
  elliptic : ∃ ε : ℝ, 0 < ε ∧ ∀ t z u v, ε*(u^2+v^2) ≤
    d.covariance 0 (t,z)*u^2+2*d.covariance 1 (t,z)*u*v+d.covariance 2 (t,z)*v^2
  density : ContinuousSpatialDerivatives p (Icc 0 T)
  density_periodic : ∀ t ∈ Icc 0 T, PeriodicXY (fun z => p (t,z)) Lx Ly
  density_positive : ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ p (t,z)
  density_mass : ∀ t ∈ Icc 0 T, ∫ z, p (t,z) ∂rectangleMeasure Lx Ly = 1
  temporal_continuous : ContinuousOn pdot (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly))
  temporal_derivative : ∀ t ∈ Ioo 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, HasDerivAt (fun s => p (s,z)) (pdot (t,z)) t
  forward : ∀ t ∈ Ioo 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, pdot (t,z) =
    spatialAdjointDensity (fun i y => d.drift i (t,y)) (fun i y => d.covariance i (t,y)) (fun y => p (t,y)) z

namespace ClassicalPeriodicForwardData

variable {d : PlanarCoefficientField} {p pdot : ℝ × (ℝ × ℝ) → ℝ} {T Lx Ly : ℝ}

/-- The compact set of left times and mesh lengths, including zero mesh. -/
def cellParameters (T : ℝ) : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc 0 T

def sourceWeight (p : ℝ × (ℝ × ℝ) → ℝ) (w : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := p (w.1.1,w.2)

def averageDrift (d : PlanarCoefficientField) (i : Fin 2) := continuousCellAverage (d.drift i)

def averageCovariance (d : PlanarCoefficientField) (i : Fin 3) := continuousCellAverage (d.covariance i)

def averageCholesky (d : PlanarCoefficientField) (i : Fin 3) (w : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  planarCholesky (averageCovariance d 0 w) (averageCovariance d 1 w) (averageCovariance d 2 w) i

def normalizedDrift (d : PlanarCoefficientField) (i : Fin 2) (w : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Real.sqrt w.1.2*averageDrift d i w

/-- The normalized source of the same Gaussian Euler kernel. -/
def normalizedSource (d : PlanarCoefficientField) (p : ℝ × (ℝ × ℝ) → ℝ)
    (a x z : ℝ × ℝ) : ℝ :=
  planarAdjointGaussianSource (fun w => sourceWeight p (a,w))
    (fun w => normalizedDrift d 0 (a,w)) (fun w => normalizedDrift d 1 (a,w))
    (fun w => averageCholesky d 0 (a,w)) (fun w => averageCholesky d 1 (a,w))
    (fun w => averageCholesky d 2 (a,w)) x z

theorem averageDrift_eq (d : PlanarCoefficientField) (i : Fin 2) (t h : ℝ) (hh : 0 < h) :
    (fun x => averageDrift d i ((t,h),x)) = d.eulerAveragedDrift t h i := by
  funext x
  rw [averageDrift,continuousCellAverage_eq_div _ t h hh]
  simp only [PlanarCoefficientField.eulerAveragedDrift,planarCellIntegral,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem averageCovariance_eq (d : PlanarCoefficientField) (i : Fin 3) (t h : ℝ) (hh : 0 < h) :
    (fun x => averageCovariance d i ((t,h),x)) = d.eulerAveragedCovariance t h i := by
  funext x
  rw [averageCovariance,continuousCellAverage_eq_div _ t h hh]
  simp only [PlanarCoefficientField.eulerAveragedCovariance,planarCellIntegral,smul_eq_mul,div_eq_mul_inv,mul_comm]

variable (D : ClassicalPeriodicForwardData d p pdot T Lx Ly)

include D

theorem weight_spatial : ContinuousSpatialDerivatives (sourceWeight p) (cellParameters T) :=
  D.density.reparametrize Prod.fst continuous_fst.continuousOn (fun _ h => h.1)

theorem average_spatial :
    (∀ i, ContinuousSpatialDerivatives (averageDrift d i) univ) ∧
      (∀ i, ContinuousSpatialDerivatives (averageCovariance d i) univ) := by
  obtain ⟨B,_,hB⟩ := D.uniform_bounds
  exact ⟨fun i => (continuousCellAverage_spatial_budget _ (D.drift i) B (fun t => (hB t).1 i)).1,
    fun i => (continuousCellAverage_spatial_budget _ (D.covariance i) B (fun t => (hB t).2 i)).1⟩

theorem average_elliptic :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a z u v, ε*(u^2+v^2) ≤ averageCovariance d 0 (a,z)*u^2+
      2*averageCovariance d 1 (a,z)*u*v+averageCovariance d 2 (a,z)*v^2 := by
  obtain ⟨ε,hε,h⟩ := D.elliptic
  exact ⟨ε,hε,continuousCellAverage_covariance_elliptic d.covariance
    (fun i => continuousOn_univ.mp (by simpa only [univ_prod_univ] using (D.covariance i).value)) ε h⟩

theorem cholesky_continuousSpatialDerivatives :
    ∀ i, ContinuousSpatialDerivatives (averageCholesky d i) univ := by
  obtain ⟨ε,hε,h⟩ := D.average_elliptic
  exact fun i => continuousSpatialDerivatives_planarCholesky (averageCovariance d) D.average_spatial.2
    ε hε (fun a _ => h a) i

theorem cholesky_factor :
    ∃ ε > 0, ∀ a z,
      Real.sqrt ε ≤ averageCholesky d 0 (a,z) ∧ Real.sqrt ε ≤ averageCholesky d 2 (a,z) ∧
      (averageCholesky d 0 (a,z))^2 = averageCovariance d 0 (a,z) ∧
      averageCholesky d 0 (a,z)*averageCholesky d 1 (a,z) = averageCovariance d 1 (a,z) ∧
      (averageCholesky d 1 (a,z))^2 + (averageCholesky d 2 (a,z))^2 = averageCovariance d 2 (a,z) := by
  obtain ⟨ε,hε,h⟩ := D.average_elliptic
  refine ⟨ε,hε,fun a z => ?_⟩
  let A := averageCovariance d 0 (a,z)
  let C := averageCovariance d 1 (a,z)
  let E := averageCovariance d 2 (a,z)
  obtain ⟨hA,hE⟩ := planar_elliptic_pivots A C E ε hε (h a z)
  have he := planarCholesky_covariance A C E (hε.trans_le hA) (hε.le.trans hE)
  exact ⟨Real.sqrt_le_sqrt hA,Real.sqrt_le_sqrt hE,he⟩

theorem normalizedDrift_spatial (i : Fin 2) :
    ContinuousSpatialDerivatives (normalizedDrift d i) (cellParameters T) := by
  have H := ContinuousSpatialDerivatives.of_parameter (E := ℝ × ℝ)
    (K := cellParameters T) (fun u : ℝ × ℝ => Real.sqrt u.2) continuous_snd.sqrt.continuousOn
  have h := (D.average_spatial.1 i).reparametrize (L := cellParameters T) id continuous_id.continuousOn (fun _ _ => mem_univ _)
  exact H.mul h

theorem normalizedDrift_periodic (a : ℝ × ℝ) (i : Fin 2) :
    PeriodicXY (fun x => normalizedDrift d i (a,x)) Lx Ly :=
  (continuousCellAverage_periodic _ Lx Ly (D.drift_periodic i) a).map (Real.sqrt a.2 * ·)

theorem cholesky_periodic (a : ℝ × ℝ) (i : Fin 3) :
    PeriodicXY (fun x => averageCholesky d i (a,x)) Lx Ly := by
  have hc (j : Fin 3) := continuousCellAverage_periodic _ Lx Ly (D.covariance_periodic j) a
  refine ⟨fun y x => ?_,fun x y => ?_⟩
  · change planarCholesky (averageCovariance d 0 (a,(x+Lx,y))) (averageCovariance d 1 (a,(x+Lx,y)))
      (averageCovariance d 2 (a,(x+Lx,y))) i = planarCholesky _ _ _ _
    have h (j : Fin 3) : averageCovariance d j (a,(x+Lx,y)) = averageCovariance d j (a,(x,y)) :=
      (hc j).1 y x
    rw [h 0,h 1,h 2]
  · change planarCholesky (averageCovariance d 0 (a,(x,y+Ly))) (averageCovariance d 1 (a,(x,y+Ly)))
      (averageCovariance d 2 (a,(x,y+Ly))) i = planarCholesky _ _ _ _
    have h (j : Fin 3) : averageCovariance d j (a,(x,y+Ly)) = averageCovariance d j (a,(x,y)) :=
      (hc j).2 x y
    rw [h 0,h 1,h 2]

theorem normalizedSource_periodic (a : ℝ × ℝ) (ha : a ∈ cellParameters T) (z : ℝ × ℝ) :
    PeriodicXY (fun x => normalizedSource d p a x z) Lx Ly := by
  have hb (i : Fin 2) := D.normalizedDrift_periodic a i
  have hL (i : Fin 3) := D.cholesky_periodic a i
  have hp := D.density_periodic a.1 ha.1
  let F : (ℝ × ℝ) → ℝ := fun x => p (a.1,x)
  let A (i : Fin 2) : (ℝ × ℝ) → ℝ := fun x => normalizedDrift d i (a,x)
  let B (i : Fin 3) : (ℝ × ℝ) → ℝ := fun x => averageCholesky d i (a,x)
  have he (x : ℝ × ℝ) : normalizedSource d p a x z =
      F x*planarTriangularGaussianDensity (A 0 x) (A 1 x) (B 0 x) (B 1 x) (B 2 x) z := rfl
  refine ⟨fun y x => ?_,fun x y => ?_⟩
  · change normalizedSource d p a (x+Lx,y) z = normalizedSource d p a (x,y) z
    have hF : F (x+Lx,y) = F (x,y) := hp.1 y x
    have hA (i : Fin 2) : A i (x+Lx,y) = A i (x,y) := (hb i).1 y x
    have hB (i : Fin 3) : B i (x+Lx,y) = B i (x,y) := (hL i).1 y x
    rw [he,he,hF,hA 0,hA 1,hB 0,hB 1,hB 2]
  · change normalizedSource d p a (x,y+Ly) z = normalizedSource d p a (x,y) z
    have hF : F (x,y+Ly) = F (x,y) := hp.2 x y
    have hA (i : Fin 2) : A i (x,y+Ly) = A i (x,y) := (hb i).2 x y
    have hB (i : Fin 3) : B i (x,y+Ly) = B i (x,y) := (hL i).2 x y
    rw [he,he,hF,hA 0,hA 1,hB 0,hB 1,hB 2]


theorem normalizedSource_spatial (z : ℝ × ℝ) :
    ContinuousSpatialDerivatives (fun w => normalizedSource d p w.1 w.2 z) (cellParameters T) := by
  obtain ⟨ε,hε,h⟩ := D.cholesky_factor
  have hL (i : Fin 3) := (D.cholesky_continuousSpatialDerivatives i).reparametrize
    (L := cellParameters T) id continuous_id.continuousOn (fun _ _ => mem_univ _)
  exact ContinuousSpatialDerivatives.planarAdjointGaussianSource
    (sourceWeight p) (normalizedDrift d 0) (normalizedDrift d 1) (averageCholesky d 0)
    (averageCholesky d 1) (averageCholesky d 2) D.weight_spatial
    (D.normalizedDrift_spatial 0) (D.normalizedDrift_spatial 1) (hL 0) (hL 1) (hL 2)
    (fun w _ => (Real.sqrt_pos.mpr hε).trans_le (h w.1 w.2).1)
    (fun w _ => (Real.sqrt_pos.mpr hε).trans_le (h w.1 w.2).2.1) z

theorem normalizedSource_joint {a : ℝ × ℝ} (ha : a ∈ cellParameters T) :
    ContDiff ℝ 2 (fun w : (ℝ × ℝ) × (ℝ × ℝ) => normalizedSource d p a w.1 w.2) := by
  obtain ⟨ε,hε,h⟩ := D.cholesky_factor
  let V := (ℝ × ℝ) × (ℝ × ℝ)
  let m₁ (x : ℝ × ℝ) := normalizedDrift d 0 (a,x)
  let m₂ (x : ℝ × ℝ) := normalizedDrift d 1 (a,x)
  let L (i : Fin 3) (x : ℝ × ℝ) := averageCholesky d i (a,x)
  have hc := planarTriangularGaussianDensity_contDiff_parameters
    (fun z : V => m₁ z.1) (fun z : V => m₂ z.1) (fun z : V => L 0 z.1)
    (fun z : V => L 1 z.1) (fun z : V => L 2 z.1) (fun z : V => z.2.1) (fun z : V => z.2.2)
    (((D.normalizedDrift_spatial 0).spatial a ha).comp contDiff_fst)
    (((D.normalizedDrift_spatial 1).spatial a ha).comp contDiff_fst)
    (((D.cholesky_continuousSpatialDerivatives 0).spatial a (mem_univ _)).comp contDiff_fst)
    (((D.cholesky_continuousSpatialDerivatives 1).spatial a (mem_univ _)).comp contDiff_fst)
    (((D.cholesky_continuousSpatialDerivatives 2).spatial a (mem_univ _)).comp contDiff_fst)
    contDiff_snd.fst contDiff_snd.snd
    (fun z => ne_of_gt ((Real.sqrt_pos.mpr hε).trans_le (h a z.1).1))
    (fun z => ne_of_gt ((Real.sqrt_pos.mpr hε).trans_le (h a z.1).2.1))
  exact ((D.weight_spatial.spatial a ha).comp contDiff_fst).mul hc

theorem normalizedSource_uniform_envelope (hx : 0 < Lx) (hy : 0 < Ly) :
    ∃ B : (ℝ × ℝ) → ℝ, Integrable B volume ∧ Integrable (fun z => (1+‖z‖)^2*B z) volume ∧
      Integrable (fun z => B z*‖z‖^2) volume ∧
      ∀ a ∈ cellParameters T, ∀ n ≤ 2, ∀ x z, ‖iteratedFDeriv ℝ n
        (fun y => normalizedSource d p a y z) x‖ ≤ B z := by
  have hK : IsCompact (cellParameters T) := isCompact_Icc.prod isCompact_Icc
  have hL (i : Fin 3) := (D.cholesky_continuousSpatialDerivatives i).reparametrize
    (L := cellParameters T) id continuous_id.continuousOn (fun _ _ => mem_univ _)
  obtain ⟨R,hR,hr⟩ := D.weight_spatial.periodic_global_budget hK hx hy
    (fun a ha => D.density_periodic a.1 ha.1)
  have hD (i : Fin 2) := (D.normalizedDrift_spatial i).periodic_global_budget hK hx hy
    (fun a _ => D.normalizedDrift_periodic a i)
  have hi (i : Fin 3) := (hL i).periodic_global_budget hK hx hy
    (fun a _ => D.cholesky_periodic a i)
  choose P hP₀ hP using hD
  choose Q hQ₀ hQ using hi
  let K := (∑ i, P i)+(∑ i, Q i)
  have hPSum : 0 ≤ ∑ i, P i := Finset.sum_nonneg (fun _ _ => hP₀ _)
  have hQSum : 0 ≤ ∑ i, Q i := Finset.sum_nonneg (fun _ _ => hQ₀ _)
  have hK₀ : 0 ≤ K := add_nonneg hPSum hQSum
  have hb (a : ℝ × ℝ) (ha : a ∈ cellParameters T) (i : Fin 2) :
      GaussianProfileDerivativeBound 2 (fun z => normalizedDrift d i (a,z)) K :=
    (hP i a ha).mono ((Finset.single_le_sum (fun j _ => hP₀ j) (Finset.mem_univ _)).trans (le_add_of_nonneg_right hQSum))
  have hl (a : ℝ × ℝ) (ha : a ∈ cellParameters T) (i : Fin 3) :
      GaussianProfileDerivativeBound 2 (fun z => averageCholesky d i (a,z)) K :=
    (hQ i a ha).mono ((Finset.single_le_sum (fun j _ => hQ₀ j) (Finset.mem_univ _)).trans (le_add_of_nonneg_left hPSum))
  obtain ⟨ε,hε,hf⟩ := D.cholesky_factor
  obtain ⟨C,γ,hC,hγ,hE,_,hB⟩ := planarAdjointGaussianSource_uniform_derivative_envelope_order
    (k := 2) (by decide) (Real.sqrt ε) K K R (Real.sqrt_pos.mpr hε) hK₀ hK₀ hR
  let B : (ℝ × ℝ) → ℝ := fun z => C*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2)
  have hBi : Integrable (fun z => (1+‖z‖)^2*B z) volume := by
    convert planar_polynomial_gaussian_const_integrable C 8 γ hγ using 1
    funext z
    dsimp [B]
    ring
  have hBi' : Integrable (fun z => B z*‖z‖^2) volume := by
    have hc : Continuous B := by fun_prop
    apply hBi.mono' (hc.mul (continuous_norm.pow 2)).aestronglyMeasurable
    exact ae_of_all _ (fun z => by
      have hB₀ : 0 ≤ B z := by dsimp [B]; positivity
      change ‖B z*‖z‖^2‖ ≤ (1+‖z‖)^2*B z
      rw [Real.norm_of_nonneg (mul_nonneg hB₀ (sq_nonneg _)),mul_comm (B z)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg z] : ‖z‖^2 ≤ (1+‖z‖)^2) hB₀)
  refine ⟨B,hE,hBi,hBi',?_⟩
  intro a ha n hn x z
  have db (i : Fin 2) (x : ℝ × ℝ) : |normalizedDrift d i (a,x)| ≤ K := by
    simpa only [Real.norm_eq_abs,norm_iteratedFDeriv_zero] using (hb a ha i).bound x 0 (by decide)
  have dl (i : Fin 3) (x : ℝ × ℝ) : |averageCholesky d i (a,x)| ≤ K := by
    simpa only [Real.norm_eq_abs,norm_iteratedFDeriv_zero] using (hl a ha i).bound x 0 (by decide)
  exact hB _ _ _ _ _ _ (hr a ha) (hb a ha 0) (hb a ha 1) (hl a ha 0) (hl a ha 1) (hl a ha 2)
    (fun x => ⟨(hf a x).1,(hf a x).2.1⟩)
    (fun x => ⟨db 0 x,db 1 x,dl 0 x,dl 1 x,dl 2 x⟩) z x n hn


end ClassicalPeriodicForwardData
end LSV

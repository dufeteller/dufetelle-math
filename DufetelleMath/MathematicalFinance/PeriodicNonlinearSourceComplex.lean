/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.BanachComplexifiedNonlinearSource
import DufetelleMath.MathematicalFinance.PeriodicNonlinearSourceAnalytic
import Foundations.Analysis.ComplexCauchyBounds
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Holomorphic extension and Cauchy estimates for the periodic nonlinear source. -/

open MeasureTheory Metric Set
open scoped Ring

namespace DufetelleMath.MathematicalFinance

open Analysis Analysis.Complexification

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private abbrev Z := PeriodicSobolevTimeAlgebra hT s
private noncomputable abbrev Y (T : ℝ) (s : ℕ) :=
  Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The projectively complexified source on the six field increments. The coefficients and
inverse fields that specify the unperturbed reference are embedded from the real time algebra. -/
noncomputable def periodicComplexNonlinearSourceOnIncrements
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s)) :
    (Fin 6 → Complexification (Z (hT := hT) (s := s))) → Complexification (Y T s) :=
  BanachLSV.sourceOnIncrements (Complexification.extend (periodicTimeAlgebraFibreProjection (hT := hT) (s := s)))
    (fun i => Complexification.extend (periodicTimeAlgebraSourceOperator (hT := hT) (s := s) i))
    (ofReal p) (ofReal v) (ofReal ρ) (ofReal η) (ofReal b)
    (ofReal (periodicPhysicalPriceCoefficient a v p)) (ofReal sqrtc)
    (ofReal a⁻¹ʳ) (ofReal v⁻¹ʳ) (ofReal (periodicPriceFibreAverage p)⁻¹ʳ)
    (ofReal (periodicPriceFibreAverage (v*p))⁻¹ʳ)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Holomorphic continuation of the periodic source with the real reference bound `M_N` on
the entire open ball of the maximum of the six complex increment norms. -/
theorem analyticOnNhd_and_norm_periodicComplexNonlinearSourceOnIncrements
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s)) {R : ℝ} (hR : R ≤ 1)
    (hra : R * ‖a⁻¹ʳ‖ ≤ 1/2) (hrv : R * ‖v⁻¹ʳ‖ ≤ 1/2)
    (hrq : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2) :
    let N := periodicComplexNonlinearSourceOnIncrements a v p ρ η b sqrtc
    AnalyticOnNhd ℂ N (ball 0 R) ∧ ∀ d ∈ ball 0 R,
      ‖N d‖ ≤ periodicNonlinearSourceReferenceBound p ρ η b
        (periodicPhysicalPriceCoefficient a v p) sqrtc := by
  let A := Z (hT := hT) (s := s)
  let _ : Nontrivial (Complexification A) := (ofReal (E := A)).injective.nontrivial
  let P : A →L[ℝ] A := (periodicTimeAlgebraFibreProjection (hT := hT) (s := s))
  let D : Fin 4 → A →L[ℝ] Y T s := (periodicTimeAlgebraSourceOperator (hT := hT) (s := s))
  have hP : ‖Complexification.extend P‖ ≤ 1 := (norm_extend _).trans_le (norm_periodicTimeAlgebraFibreProjection_le (hT := hT) (s := s))
  have hD (i : Fin 4) : ‖Complexification.extend (D i)‖ ≤ 1 :=
    (norm_extend _).trans_le (norm_periodicTimeAlgebraSourceOperator_le (hT := hT) (s := s) i)
  have hone : ‖(1 : Complexification A)‖ = ‖(1 : A)‖ := by
    rw [← map_one (ofRealAlgHom (A := A)), ofRealAlgHom_apply, ofReal.norm_map]
  have h := BanachLSV.analyticOnNhd_and_norm_sourceOnIncrements (Complexification.extend P) hP
    (fun i => Complexification.extend (D i)) hD (ofReal p) (ofReal v) (ofReal ρ) (ofReal η) (ofReal b)
    (ofReal (periodicPhysicalPriceCoefficient a v p)) (ofReal sqrtc)
    (ofReal a⁻¹ʳ) (ofReal v⁻¹ʳ) (ofReal (periodicPriceFibreAverage p)⁻¹ʳ)
    (ofReal (periodicPriceFibreAverage (v*p))⁻¹ʳ) hR
    (by simpa only [ofReal.norm_map] using hra) (by simpa only [ofReal.norm_map] using hrv)
    (by simpa only [ofReal.norm_map] using hrq) (by simpa only [ofReal.norm_map] using hrA)
  simpa only [periodicComplexNonlinearSourceOnIncrements, periodicNonlinearSourceReferenceBound,
    BanachLSV.nonlinearSourceReferenceBound, hone, ofReal.norm_map, P, D] using h

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- On real increments in the radius, the holomorphic extension recovers the real periodic source. -/
theorem periodicComplexNonlinearSourceOnIncrements_ofReal
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s)) {R : ℝ} (hR : R ≤ 1)
    (hra : R * ‖a⁻¹ʳ‖ ≤ 1/2) (hrv : R * ‖v⁻¹ʳ‖ ≤ 1/2)
    (hrq : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2)
    {d : Fin 6 → Z (hT := hT) (s := s)} (hd : ‖d‖ ≤ R) :
    periodicComplexNonlinearSourceOnIncrements a v p ρ η b sqrtc (fun i => ofReal (d i)) =
      ofReal (periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc d) := by
  have bd (i : Fin 6) : ‖d i‖ ≤ R := (norm_le_pi_norm d i).trans hd
  exact BanachLSV.sourceOnIncrements_complex_ofReal
    (periodicTimeAlgebraFibreProjection (hT := hT) (s := s)) (periodicTimeAlgebraSourceOperator (hT := hT) (s := s)) p v ρ η b
    (periodicPhysicalPriceCoefficient a v p) sqrtc a⁻¹ʳ v⁻¹ʳ
    (periodicPriceFibreAverage p)⁻¹ʳ (periodicPriceFibreAverage (v*p))⁻¹ʳ d
    (fun i => (norm_periodicRelativePriceIncrements_le_half p v a⁻¹ʳ v⁻¹ʳ
      (periodicPriceFibreAverage p)⁻¹ʳ (periodicPriceFibreAverage (v*p))⁻¹ʳ (d 0) (d 1) (d 2)
      hR (bd 0) (bd 1) (bd 2) hra hrv hrq hrA i).trans_lt (by norm_num))

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The Section 5 constant `H_j` bounds the operator norm of the complex Fréchet derivative
of order `j` throughout the closed half-ball. -/
theorem norm_iteratedFDeriv_periodicComplexNonlinearSourceOnIncrements_le
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s)) {R : ℝ} (hR₀ : 0 < R) (hR : R ≤ 1)
    (hra : R * ‖a⁻¹ʳ‖ ≤ 1/2) (hrv : R * ‖v⁻¹ʳ‖ ≤ 1/2)
    (hrq : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2)
    {j : ℕ} (hj : 0 < j) {d : Fin 6 → Complexification (Z (hT := hT) (s := s))}
    (hd : ‖d‖ ≤ R/2) :
    ‖iteratedFDeriv ℂ j (periodicComplexNonlinearSourceOnIncrements a v p ρ η b sqrtc) d‖ ≤
      (2*j/R)^j * periodicNonlinearSourceReferenceBound p ρ η b
        (periodicPhysicalPriceCoefficient a v p) sqrtc := by
  obtain ⟨ha, hm⟩ := analyticOnNhd_and_norm_periodicComplexNonlinearSourceOnIncrements
    a v p ρ η b sqrtc hR hra hrv hrq hrA
  exact norm_iteratedFDeriv_le_of_complexBall hR₀ ha hm hj hd

private noncomputable def realIncrementsEmbedding (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] :
    (Fin 6 → A) →ₗᵢ[ℝ] (Fin 6 → Complexification A) where
  toLinearMap := LinearMap.pi fun i => ofReal.toLinearMap.comp (LinearMap.proj i)
  norm_map' d := by
    change ‖fun i => ofReal (d i)‖ = ‖d‖
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (ofReal.norm_map (d i)).trans_le (norm_le_pi_norm d i)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (ofReal.norm_map (d i)).symm.trans_le (norm_le_pi_norm (fun i => ofReal (d i)) i)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The Section 5 constant `H_j` bounds the real periodic source derivative on the
closed half-ball of field increments. -/
theorem norm_iteratedFDeriv_periodicPhysicalNonlinearSourceOnIncrements_le
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s)) {R : ℝ} (hR₀ : 0 < R) (hR : R ≤ 1)
    (hra : R * ‖a⁻¹ʳ‖ ≤ 1/2) (hrv : R * ‖v⁻¹ʳ‖ ≤ 1/2)
    (hrq : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2)
    {j : ℕ} (hj : 0 < j) {d : Fin 6 → Z (hT := hT) (s := s)} (hd : ‖d‖ ≤ R/2) :
    ‖iteratedFDeriv ℝ j (periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc) d‖ ≤
      (2*j/R)^j * periodicNonlinearSourceReferenceBound p ρ η b
        (periodicPhysicalPriceCoefficient a v p) sqrtc := by
  let i := realIncrementsEmbedding (Z (hT := hT) (s := s))
  let f := periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc
  let g := periodicComplexNonlinearSourceOnIncrements a v p ρ η b sqrtc
  have hdR : ‖d‖ < R := hd.trans_lt (by linarith)
  have he : EqOn (g ∘ i) (ofReal ∘ f) (i ⁻¹' ball 0 R) := by
    intro e he
    have hb : ‖i e‖ < R := mem_ball_zero_iff.mp he
    rw [i.norm_map] at hb
    exact periodicComplexNonlinearSourceOnIncrements_ofReal a v p ρ η b sqrtc hR hra hrv hrq hrA hb.le
  have ha := (analyticOnNhd_and_norm_periodicComplexNonlinearSourceOnIncrements
    a v p ρ η b sqrtc hR hra hrv hrq hrA).1
  let _ : CompleteSpace (periodicSobolevHn 1 1 s) := completeSpace_periodicSobolevHn 1 1 s
  have hf : ContDiffAt ℝ j f d :=
    (analyticOnNhd_periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc hR hra hrv hrq hrA
      d (mem_ball_zero_iff.mpr hdR)).contDiffAt
  have hi : ‖i d‖ ≤ R/2 := (i.norm_map d).trans_le hd
  have hx : i d ∈ ball 0 R := mem_ball_zero_iff.mpr ((i.norm_map d).trans_lt hdR)
  exact (norm_iteratedFDeriv_le_of_complex_extension i ofReal isOpen_ball ha he hx j hf).trans
    (norm_iteratedFDeriv_periodicComplexNonlinearSourceOnIncrements_le
      a v p ρ η b sqrtc hR₀ hR hra hrv hrq hrA hj hi)

end DufetelleMath.MathematicalFinance

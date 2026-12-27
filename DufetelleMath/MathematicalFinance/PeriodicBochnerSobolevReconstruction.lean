/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicFourierGraphTruncation
import DufetelleMath.MathematicalFinance.PeriodicBochnerFourierSynthesis
import Foundations.Analysis.BochnerFiniteProduct

/-! Finite-dimensional Fourier approximation in the real Bochner jet. -/

open MeasureTheory Set Filter LSV LSV.CommonMarginal
open scoped InnerProductSpace ENNReal Topology

namespace DufetelleMath.MathematicalFinance
noncomputable section

private abbrev Freq := Fin 2 → ℤ
private abbrev ν (x y : ℝ) := (cellMeasure x).prod (cellMeasure y)
private abbrev R (x y : ℝ) := ↥(PeriodicRectangleL2 x y)
private abbrev H (x y : ℝ) (s : ℕ) := ↥(periodicSobolevHn x y s)
private abbrev Index (s : ℕ) := PeriodicDerivativeIndex s

/-- The real part of the complex torus-to-rectangle chart. -/
def periodicRealRectangleOfTorus {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    TorusState →L[ℝ] R x y :=
  (Complex.reCLM.compLpL 2 (ν x y)).comp ((rectangleIsometry hx hy).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)

/-- The derivative coordinate of a periodic Sobolev jet as a bounded map. -/
def periodicSobolevCoordinate (x y : ℝ) (s : ℕ) (i : Index s) : H x y s →L[ℝ] R x y :=
  (ContinuousLinearMap.proj i).comp (periodicSobolevHn x y s).subtypeL

/-- The Fourier multiplier for a mixed derivative in the rectangle chart. -/
def periodicSobolevFourierMultiplier (x y : ℝ) {s : ℕ} (i : Index s) (n : Freq) : ℂ :=
  rectangleDerivativeMultiplier x (n 0)^(i.val.1 : ℕ) *
    rectangleDerivativeMultiplier y (n 1)^(i.val.2 : ℕ)

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

private abbrev Coeff := ↥(Lp ℂ 2 μ)
private abbrev TorusFields := ↥(Lp TorusState 2 μ)

private def coefficientAt (S : Finset Freq) (n : ↥S) :
    Lp (↥S → ℂ) 2 μ →L[ℝ] Coeff μ := Analysis.bochnerPiCoordinate (fun _ : ↥S => ℂ) μ n

private def coefficientExtend (S : Finset Freq) (a : ↥(Lp (↥S → ℂ) 2 μ)) (n : Freq) : Coeff μ :=
  if hn : n ∈ S then coefficientAt μ S ⟨n,hn⟩ a else 0

private def coefficientValue (S : Finset Freq) (a : ↥S → ℂ) (n : Freq) : ℂ :=
  if hn : n ∈ S then a ⟨n,hn⟩ else 0

set_option maxHeartbeats 1400000 in
/-- A finite Bochner coefficient vector gives a genuine real high-order jet.
Each coordinate is the real part of the same finite mode sum with its
differentiation multiplier. -/
theorem periodicBochnerFourierSynthesis_coordinate {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (s : ℕ) (S : Finset Freq) (a : ↥(Lp (↥S → ℂ) 2 μ)) (i : Index s) :
    let A := periodicSobolevFourierSynthesis hx hy s S
    let Q := periodicSobolevCoordinate x y s i
    Q.compLpL 2 μ (A.compLpL 2 μ a) =
      (periodicRealRectangleOfTorus hx hy).compLpL 2 μ
        (∑ n ∈ S, unitTorusBochnerModeEmbed μ n (periodicSobolevFourierMultiplier x y i n • coefficientExtend μ S a n)) := by
  intro A Q
  let K := periodicRealRectangleOfTorus hx hy
  let B (n : Freq) : TorusFields μ :=
    unitTorusBochnerModeEmbed μ n (periodicSobolevFourierMultiplier x y i n • coefficientExtend μ S a n)
  have hB (n : Freq) (hn : n ∈ S) : B n =ᵐ[μ] fun t =>
      (periodicSobolevFourierMultiplier x y i n * coefficientValue S (a t) n) • UnitAddTorus.mFourierBasis n := by
    refine (unitTorusBochnerModeEmbed_ae μ n _).trans ?_
    filter_upwards [Lp.coeFn_smul (periodicSobolevFourierMultiplier x y i n) (coefficientExtend μ S a n),
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥S => ℂ) ⟨n,hn⟩).coeFn_compLpL (p := 2) a] with t h₁ h₂
    change (coefficientAt μ S ⟨n,hn⟩ a) t = a t ⟨n,hn⟩ at h₂
    change (periodicSobolevFourierMultiplier x y i n • coefficientExtend μ S a n) t •
      (UnitAddTorus.mFourierBasis n : TorusState) = _
    rw [h₁]
    change (periodicSobolevFourierMultiplier x y i n * coefficientExtend μ S a n t) •
      (UnitAddTorus.mFourierBasis n : TorusState) = _
    simp only [coefficientExtend,coefficientValue,dite_eq_left hn,h₂]
  have hsum : (∑ n ∈ S, B n : TorusFields μ) =ᵐ[μ] fun t =>
      ∑ n ∈ S, (periodicSobolevFourierMultiplier x y i n * coefficientValue S (a t) n) • UnitAddTorus.mFourierBasis n := by
    refine (Lp.coeFn_finsetSum S B).trans ?_
    have h (n : ↥S) := hB n.val n.prop
    filter_upwards [ae_all_iff.mpr h] with t ht
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun n hn => ht ⟨n,hn⟩
  apply Lp.ext
  filter_upwards [Q.coeFn_compLpL (A.compLpL 2 μ a), A.coeFn_compLpL a,
    K.coeFn_compLpL (∑ n ∈ S, B n),hsum] with t hQ hA hK hS
  change (Q.compLpL 2 μ (A.compLpL 2 μ a)) t = (K.compLpL 2 μ (∑ n ∈ S, B n)) t
  rw [hQ,hA,hK,hS]
  change (A (a t)).val i = K (∑ n ∈ S, _)
  unfold K periodicRealRectangleOfTorus
  rw [ContinuousLinearMap.comp_apply]
  change _ = Complex.reCLM.compLpL 2 (ν x y) ((rectangleIsometry hx hy) (∑ n ∈ S, _))
  rw [map_sum]
  simp only [map_smul]
  have hb (n : Freq) : rectangleIsometry hx hy (UnitAddTorus.mFourierBasis n) =
      rectangleFourierBasis hx hy n := rfl
  simp only [hb, periodicSobolevFourierMultiplier, mul_assoc]
  apply periodicSobolevFourierSynthesis_coordinate hx hy s S (a t) i

private theorem bochnerPiCoordinate_jet (x y : ℝ) (s : ℕ) (i : Index s) (v : Lp (H x y s) 2 μ) :
    Analysis.bochnerPiCoordinate (fun _ : Index s => R x y) μ i
      (Analysis.bochnerPiSubmoduleInclusion (fun _ : Index s => R x y) μ (periodicSobolevHn x y s) v) =
        (periodicSobolevCoordinate x y s i).compLpL 2 μ v := by
  let V := periodicSobolevHn x y s
  let Q : (Index s → R x y) →L[ℝ] R x y := ContinuousLinearMap.proj i
  let J := V.subtypeL
  change Q.compLpL 2 μ (J.compLpL 2 μ v) = (Q.comp J).compLpL 2 μ v
  apply Lp.ext
  filter_upwards [Q.coeFn_compLpL (J.compLpL 2 μ v),J.coeFn_compLpL v,(Q.comp J).coeFn_compLpL v]
    with t h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  rfl

set_option maxHeartbeats 2100000 in
/-- Compatible complex Fourier derivatives assemble to an actual real
Bochner Sobolev jet. The original real fields are recovered by real-part
projection in the rectangle chart. -/
theorem exists_periodicBochnerSobolev_of_fourierCoordinates
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℕ) (c : Freq → Coeff μ)
    (w : Index s → TorusFields μ)
    (hw : ∀ i n, unitTorusBochnerCoefficient μ n (w i) = periodicSobolevFourierMultiplier x y i n • c n) :
    ∃ v : Lp (H x y s) 2 μ, ∀ i, (periodicSobolevCoordinate x y s i).compLpL 2 μ v =
      (periodicRealRectangleOfTorus hx hy).compLpL 2 μ (w i) := by
  classical
  let E (_ : Index s) := R x y
  let V := periodicSobolevHn x y s
  let _ : CompleteSpace V := completeSpace_periodicSobolevHn x y s
  let K := (periodicRealRectangleOfTorus hx hy).compLpL 2 μ
  have ens (S : Finset Freq) : ∃ a : Lp (↥S → ℂ) 2 μ,
      ∀ n : ↥S, coefficientAt μ S n a = c n :=
    Analysis.exists_bochnerPi_of_coordinates (fun _ : ↥S => ℂ) μ (fun n => c n)
  choose a ha using ens
  let v (S : Finset Freq) : Lp V 2 μ := (periodicSobolevFourierSynthesis hx hy s S).compLpL 2 μ (a S)
  have hsum (S : Finset Freq) (i : Index s) :
      (periodicSobolevCoordinate x y s i).compLpL 2 μ (v S) =
        K (∑ n ∈ S, unitTorusBochnerModeEmbed μ n (unitTorusBochnerCoefficient μ n (w i))) := by
    rw [periodicBochnerFourierSynthesis_coordinate (μ := μ) hx hy s S (a S) i]
    apply congrArg K
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hw,coefficientExtend,dite_eq_left hn,ha]
  have ht (i : Index s) :
      Tendsto (fun S => Analysis.bochnerPiCoordinate E μ i
        (Analysis.bochnerPiSubmoduleInclusion E μ V (v S))) atTop (𝓝 (K (w i))) := by
    have he (S : Finset Freq) : Analysis.bochnerPiCoordinate E μ i
        (Analysis.bochnerPiSubmoduleInclusion E μ V (v S)) =
          K (∑ n ∈ S, unitTorusBochnerModeEmbed μ n (unitTorusBochnerCoefficient μ n (w i))) :=
      (bochnerPiCoordinate_jet μ x y s i (v S)).trans (hsum S i)
    rw [show (fun S : Finset Freq => Analysis.bochnerPiCoordinate E μ i
      (Analysis.bochnerPiSubmoduleInclusion E μ V (v S))) = _ from funext he]
    exact (K.continuous.tendsto (w i)).comp (hasSum_unitTorusBochner_modeEmbed_coefficient μ (w i))
  obtain ⟨z,hz,_⟩ := Analysis.exists_bochnerPiSubmodule_of_tendsto_coordinates E μ V v
    (fun i => K (w i)) ht
  exact ⟨z,fun i => (bochnerPiCoordinate_jet μ x y s i z).symm.trans (hz i)⟩


end
end
end DufetelleMath.MathematicalFinance

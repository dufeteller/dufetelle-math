/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicContinuousDataEmbedding
import DufetelleMath.MathematicalFinance.PeriodicRenormalizedHigherEnergyGraph
import DufetelleMath.MathematicalFinance.PeriodicNonlinearSourceComplex

/-! The periodic source in the Section 5 sum norm on state and data. -/

open Metric Set

namespace DufetelleMath.Analysis

variable {X D A Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Put a distinguished state increment and a family of coefficient increments into one vector. -/
noncomputable def sumNormIncrements {n : ℕ} (state : X →L[ℝ] A) (data : D →L[ℝ] Fin n → A) :
    WithLp 1 (X × D) →L[ℝ] (Fin (n+1) → A) :=
  ContinuousLinearMap.pi (Fin.cases (state.comp (WithLp.fstL 1 ℝ X D))
    (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => A) i).comp
      (data.comp (WithLp.sndL 1 ℝ X D))))

/-- The state and data embeddings are contractive in the sum norm on inputs
and the maximum norm on the assembled vector. -/
theorem norm_sumNormIncrements_le_one {n : ℕ} (state : X →L[ℝ] A) (data : D →L[ℝ] Fin n → A)
    (hs : ∀ x, ‖state x‖ ≤ ‖x‖) (hd : ∀ d, ‖data d‖ ≤ ‖d‖) :
    ‖sumNormIncrements state data‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  induction i using Fin.cases with
  | zero => exact (hs x.fst).trans (WithLp.norm_fst_le X x)
  | succ i => exact (norm_le_pi_norm (data x.snd) i).trans ((hd x.snd).trans (WithLp.norm_snd_le X x))

/-- The state inclusion keeps zero data coordinates at zero. -/
theorem sumNormIncrements_zero_data {n : ℕ} (state : X →L[ℝ] A) (data : D →L[ℝ] Fin n → A)
    (u : X) :
    sumNormIncrements state data (WithLp.toLp 1 (u,(0 : D))) = Fin.cases (state u) (fun _ => 0) := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    change data (0 : D) i = 0
    rw [map_zero]
    rfl

/-- The derivative bounds of a map on a ball apply under any contractive linear change of inputs. -/
theorem norm_iteratedFDeriv_pullback_le (L : X →L[ℝ] A) (hL : ‖L‖ ≤ 1) {f : A → Y}
    {R M : ℝ} (hR : 0 < R) {j : ℕ} (hf : ContDiffOn ℝ j f (ball 0 R))
    (hM : ∀ y, ‖y‖ ≤ R/2 → ‖iteratedFDeriv ℝ j f y‖ ≤ M)
    {x : X} (hx : ‖x‖ ≤ R/2) : ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ M := by
  have hy : ‖L x‖ ≤ R/2 := ((L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hL)).trans hx
  have hu : L x ∈ ball (0 : A) R := mem_ball_zero_iff.mpr (hy.trans_lt (by linarith))
  have hs : IsOpen (L ⁻¹' ball (0 : A) R) := L.continuous.isOpen_preimage _ isOpen_ball
  have he := L.iteratedFDerivWithin_comp_right hf isOpen_ball.uniqueDiffOn hs.uniqueDiffOn hu le_rfl
  rw [iteratedFDerivWithin_of_isOpen j hs hu, iteratedFDerivWithin_of_isOpen j isOpen_ball hu] at he
  rw [he]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => hL))).trans (hM _ hy))

end DufetelleMath.Analysis

open MeasureTheory
open scoped Ring

namespace DufetelleMath.MathematicalFinance

private abbrev Z {T : ℝ} (hT : 0 ≤ T) (s : ℕ) := PeriodicSobolevTimeAlgebra hT s
private noncomputable abbrev X {T : ℝ} (hT : 0 ≤ T) (s : ℕ) := periodicRenormalizedHigherEnergyGraph hT s
private noncomputable abbrev Y (T : ℝ) (s : ℕ) :=
  Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The periodic Cauchy estimate after a contractive linear change of increments. -/
theorem norm_iteratedFDeriv_periodicSource_comp_le
    (L : E →L[ℝ] Fin 6 → Z hT s)
    (hL : ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := Fin 6 → Z hT s) L ≤ 1)
    (a v p ρ η b sqrtc : Z hT s) {R : ℝ} (hR₀ : 0 < R) (hR : R ≤ 1)
    (hra : R * ‖a⁻¹ʳ‖ ≤ 1/2) (hrv : R * ‖v⁻¹ʳ‖ ≤ 1/2)
    (hrq : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2)
    {j : ℕ} (hj : 0 < j) {d : E} (hd : ‖d‖ ≤ R/2) :
    ‖iteratedFDeriv ℝ j (periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc ∘ L) d‖ ≤
      (2*j/R)^j * periodicNonlinearSourceReferenceBound p ρ η b
        (periodicPhysicalPriceCoefficient a v p) sqrtc := by
  let _ : CompleteSpace (periodicSobolevHn 1 1 s) := completeSpace_periodicSobolevHn 1 1 s
  let f : (Fin 6 → Z hT s) → Y T s := periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc
  have ha := analyticOnNhd_periodicPhysicalNonlinearSourceOnIncrements (hT := hT) (s := s)
    a v p ρ η b sqrtc hR hra hrv hrq hrA
  have hf : ContDiffOn ℝ j f (ball 0 R) := fun y hy => (ha y hy).contDiffAt.contDiffWithinAt
  have hm (y : Fin 6 → Z hT s) (hy : ‖y‖ ≤ R/2) :
      ‖iteratedFDeriv ℝ j f y‖ ≤ (2*j/R)^j * periodicNonlinearSourceReferenceBound
        p ρ η b (periodicPhysicalPriceCoefficient a v p) sqrtc :=
    norm_iteratedFDeriv_periodicPhysicalNonlinearSourceOnIncrements_le (hT := hT) (s := s)
      a v p ρ η b sqrtc hR₀ hR hra hrv hrq hrA hj hy
  exact Analysis.norm_iteratedFDeriv_pullback_le (X := E) (A := Fin 6 → Z hT s) (Y := Y T s)
    L hL (f := f) hR₀ hf hm hd


variable {Data : Type*} [NormedAddCommGroup Data] [NormedSpace ℝ Data]

/-- State and coefficient increments equipped with the sum of their norms. -/
abbrev PeriodicStateDataIncrements (hT : 0 ≤ T) (s : ℕ) (D : Type*) := WithLp 1 (X hT s × D)

/-- The coordinate embedding for the periodic source with the state and data sum norm. -/
noncomputable def periodicSumNormIncrements (D : Data →L[ℝ] Fin 5 → Z hT s) :
    PeriodicStateDataIncrements hT s Data →L[ℝ] (Fin 6 → Z hT s) :=
  Analysis.sumNormIncrements (X := X hT s) (D := Data) (A := Z hT s) (periodicRenormalizedState hT s) D

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The state and data coordinates are jointly contractive in the sum norm. -/
theorem norm_periodicSumNormIncrements_le_one
    (D : Data →L[ℝ] Fin 5 → Z hT s) (hD : ∀ d, ‖D d‖ ≤ ‖d‖) :
    ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := PeriodicStateDataIncrements hT s Data) (F := Fin 6 → Z hT s) (periodicSumNormIncrements D) ≤ 1 := by
  have hs (u : X hT s) : ‖periodicRenormalizedState hT s u‖ ≤ ‖u‖ := by
    calc
      _ ≤ ‖periodicRenormalizedState hT s u‖ + ‖periodicRenormalizedRate hT s u‖ :=
        le_add_of_nonneg_right (norm_nonneg (periodicRenormalizedRate hT s u))
      _ = _ := (periodicRenormalizedHigherEnergyGraph_norm_eq hT s u).symm
  exact Analysis.norm_sumNormIncrements_le_one (X := X hT s) (D := Data) (A := Z hT s)
      (periodicRenormalizedState hT s) D hs hD

/-- The periodic source in state and coefficient increments. -/
noncomputable def periodicSourceOnSumIncrements (D : Data →L[ℝ] Fin 5 → Z hT s)
    (a v p ρ η b sqrtc : Z hT s) : PeriodicStateDataIncrements hT s Data → Y T s :=
  periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc ∘ periodicSumNormIncrements D

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The Cauchy constants apply in the sum norm on state and data whenever the coefficient
embedding into the periodic time algebra is contractive. -/
theorem norm_iteratedFDeriv_periodicSourceOnSumIncrements_le
    (D : Data →L[ℝ] Fin 5 → Z hT s) (hD : ∀ d, ‖D d‖ ≤ ‖d‖)
    (a v p ρ η b sqrtc : Z hT s) {R : ℝ} (hR₀ : 0 < R) (hR : R ≤ 1)
    (hra : R * ‖a⁻¹ʳ‖ ≤ 1/2) (hrv : R * ‖v⁻¹ʳ‖ ≤ 1/2)
    (hrq : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2)
    {j : ℕ} (hj : 0 < j) {d : PeriodicStateDataIncrements hT s Data} (hd : ‖d‖ ≤ R/2) :
    ‖iteratedFDeriv ℝ j
      (periodicSourceOnSumIncrements D a v p ρ η b sqrtc) d‖ ≤
      (2*j/R)^j * periodicNonlinearSourceReferenceBound p ρ η b
        (periodicPhysicalPriceCoefficient a v p) sqrtc := by
  let E := PeriodicStateDataIncrements hT s Data
  let W := Fin 6 → Z hT s
  let F := Y T s
  let L : E →L[ℝ] W := periodicSumNormIncrements (hT := hT) (s := s) D
  have hL : ‖L‖ ≤ 1 := norm_periodicSumNormIncrements_le_one (hT := hT) (s := s) D hD
  let f : W → F := periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc
  have bound : ‖iteratedFDeriv ℝ j (f ∘ L) (d : E)‖ ≤
      (2*j/R)^j * periodicNonlinearSourceReferenceBound p ρ η b (periodicPhysicalPriceCoefficient a v p) sqrtc := by
    exact @norm_iteratedFDeriv_periodicSource_comp_le T hT s ‹Fact (4 ≤ s)› E
      (inferInstance : NormedAddCommGroup E) (inferInstance : NormedSpace ℝ E)
      L hL a v p ρ η b sqrtc R hR₀ hR hra hrv hrq hrA j hj d hd
  exact bound


set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Analyticity of the source on the state and data ball with the combined sum norm. -/
theorem analyticOnNhd_periodicSourceOnSumIncrements
    (D : Data →L[ℝ] Fin 5 → Z hT s) (hD : ∀ d, ‖D d‖ ≤ ‖d‖)
    (a v p ρ η b sqrtc : Z hT s) {R : ℝ} (hR : R ≤ 1)
    (hra : R * ‖a⁻¹ʳ‖ ≤ 1/2) (hrv : R * ‖v⁻¹ʳ‖ ≤ 1/2)
    (hrq : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2) :
    AnalyticOnNhd ℝ (periodicSourceOnSumIncrements D a v p ρ η b sqrtc) (ball 0 R) := by
  let _ : CompleteSpace (periodicSobolevHn 1 1 s) := completeSpace_periodicSobolevHn 1 1 s
  let E := PeriodicStateDataIncrements hT s Data
  let W := Fin 6 → Z hT s
  let L : E →L[ℝ] W := periodicSumNormIncrements (hT := hT) (s := s) D
  let f : W → Y T s := periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc
  have hL : ‖L‖ ≤ 1 := norm_periodicSumNormIncrements_le_one (hT := hT) (s := s) D hD
  have hf : AnalyticOnNhd ℝ f (ball 0 R) :=
    analyticOnNhd_periodicPhysicalNonlinearSourceOnIncrements (hT := hT) (s := s)
      a v p ρ η b sqrtc hR hra hrv hrq hrA
  intro x hx
  have hm : ‖L x‖ ≤ ‖x‖ := (L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hL)
  have he := hf (L x) (mem_ball_zero_iff.mpr (hm.trans_lt (mem_ball_zero_iff.mp hx)))
  have hLA : AnalyticAt ℝ L x :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := E) (F := W) L x
  exact he.comp hLA


set_option maxHeartbeats 1200000 in
private theorem periodicPhysicalNonlinearSourceOnIncrements_stateOnly
    (a v p ρ η b sqrtc z : Z hT s) :
    periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc (Fin.cases z (fun _ => 0)) =
      periodicPhysicalNonlinearSource a v p ρ η b sqrtc 0 0 z 0 0 0 := rfl

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem periodicSumNormIncrements_stateOnly
    (D : Data →L[ℝ] Fin 5 → Z hT s) (u : X hT s) :
    periodicSumNormIncrements D (WithLp.toLp 1 (u,(0 : Data))) =
      Fin.cases (periodicRenormalizedState hT s u) (fun _ => 0) :=
  Analysis.sumNormIncrements_zero_data (X := X hT s) (D := Data) (A := Z hT s)
    (periodicRenormalizedState hT s) D u

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 120000 in
/-- When the coefficient increment vanishes, only the state is inserted into the source. -/
theorem periodicSourceOnSumIncrements_zero_data
    (D : Data →L[ℝ] Fin 5 → Z hT s) (a v p ρ η b sqrtc : Z hT s) (u : X hT s) :
    periodicSourceOnSumIncrements D a v p ρ η b sqrtc (WithLp.toLp 1 (u,(0 : Data))) =
      periodicPhysicalNonlinearSource a v p ρ η b sqrtc 0 0 (periodicRenormalizedState hT s u) 0 0 0 := by
  let f : (Fin 6 → Z hT s) → Y T s := periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc
  let L : PeriodicStateDataIncrements hT s Data →L[ℝ] Fin 6 → Z hT s := periodicSumNormIncrements D
  let z := periodicRenormalizedState hT s u
  change f (L (WithLp.toLp 1 (u,(0 : Data)))) = _
  exact (congrArg f (periodicSumNormIncrements_stateOnly D u)).trans
    (periodicPhysicalNonlinearSourceOnIncrements_stateOnly a v p ρ η b sqrtc z)

/-- The periodic source in the Section 5 norm with five continuous coefficient paths. -/
noncomputable def periodicSourceOnContinuousData (a v p ρ η b sqrtc : Z hT s) :
    PeriodicStateDataIncrements hT s (PeriodicContinuousDataIncrements T s) → Y T s :=
  periodicSourceOnSumIncrements (periodicContinuousDataCoordinates (hT := hT) (s := s)) a v p ρ η b sqrtc


set_option maxHeartbeats 5100000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The actual source with continuous coefficient data is analytic and its
derivatives have the Section 5 Cauchy bounds in the combined sum norm. -/
theorem analyticOnNhd_and_cauchy_periodicSourceOnContinuousData
    (a v p ρ η b sqrtc : Z hT s) {R : ℝ} (hR₀ : 0 < R) (hR : R ≤ 1)
    (hra : R * ‖a⁻¹ʳ‖ ≤ 1/2) (hrv : R * ‖v⁻¹ʳ‖ ≤ 1/2)
    (hrq : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2) :
    AnalyticOnNhd ℝ (periodicSourceOnContinuousData a v p ρ η b sqrtc) (ball 0 R) ∧
      ∀ j : ℕ, 0 < j → ∀ d : PeriodicStateDataIncrements hT s (PeriodicContinuousDataIncrements T s), ‖d‖ ≤ R/2 →
        ‖iteratedFDeriv ℝ j (periodicSourceOnContinuousData a v p ρ η b sqrtc) d‖ ≤
          (2*j/R)^j * periodicNonlinearSourceReferenceBound p ρ η b
            (periodicPhysicalPriceCoefficient a v p) sqrtc := by
  let D := PeriodicContinuousDataIncrements T s
  let L : D →L[ℝ] (Fin 5 → Z hT s) := periodicContinuousDataCoordinates (hT := hT) (s := s)
  have hL (d : D) : ‖L d‖ ≤ ‖d‖ := norm_periodicContinuousDataCoordinates_apply_le (hT := hT) (s := s) d
  refine ⟨?_,?_⟩
  · exact @analyticOnNhd_periodicSourceOnSumIncrements T hT s ‹Fact (4 ≤ s)› D
      (inferInstance : NormedAddCommGroup D) (inferInstance : NormedSpace ℝ D)
      L hL a v p ρ η b sqrtc R hR hra hrv hrq hrA
  · intro j hj d hd
    exact @norm_iteratedFDeriv_periodicSourceOnSumIncrements_le T hT s ‹Fact (4 ≤ s)› D
      (inferInstance : NormedAddCommGroup D) (inferInstance : NormedSpace ℝ D)
      L hL a v p ρ η b sqrtc R hR₀ hR hra hrv hrq hrA j hj d hd

end DufetelleMath.MathematicalFinance

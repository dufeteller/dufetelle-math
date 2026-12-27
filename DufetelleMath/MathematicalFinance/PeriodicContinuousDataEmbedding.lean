/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeAlgebra
import Mathlib.Analysis.Normed.Lp.PiLp

/-! Inclusion of continuous coefficient paths into the periodic time algebra. -/

open MeasureTheory Set
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance

private abbrev Time (T : ℝ) := ↥(Icc 0 T)

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)

private noncomputable def dataTimeRestriction : periodicSobolevHn 1 1 (s + 2) →L[ℝ] periodicSobolevHn 1 1 (s + 1) :=
  periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 1))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 130000 in
private theorem norm_dataCoordinates_le
    (g : C(Time T, periodicSobolevHn 1 1 (s + 2))) :
    let C := (4 : ℝ) * (2 : ℝ)^(s+2)
    let tr := (ContinuousLinearMap.compLeftContinuous ℝ (Time T) (dataTimeRestriction s)) g
    let lp := Analysis.clampedContinuousTimeToLp (V := periodicSobolevHn 1 1 (s + 2)) hT g
    C * (‖tr‖ + ‖lp‖) ≤ C * (1 + Real.sqrt T) * ‖g‖ := by
  intro C tr lp
  have ht : ‖tr‖ ≤ ‖g‖ := by
    apply (ContinuousMap.norm_le tr (C := ‖g‖) (norm_nonneg g)).mpr
    intro t
    exact (norm_periodicSobolevHnRestrict_apply_le 1 1 (Nat.le_succ (s + 1)) (g t)).trans
      (g.norm_coe_le_norm t)
  calc
    _ ≤ C * (‖g‖ + Real.sqrt T * ‖g‖) := mul_le_mul_of_nonneg_left
      (add_le_add ht (Analysis.norm_clampedContinuousTimeToLp_le hT g)) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The clamped extension and spatial restriction of continuous data define its element
of the renormalized periodic time algebra. -/
noncomputable def periodicContinuousDataToTimeAlgebra :
    C(Time T, periodicSobolevHn 1 1 (s + 2)) →L[ℝ] PeriodicSobolevTimeAlgebra hT s := by
  let r := dataTimeRestriction s
  let tr := ContinuousLinearMap.compLeftContinuous ℝ (Time T) r
  let lp := Analysis.clampedContinuousTimeToLp (V := periodicSobolevHn 1 1 (s + 2)) hT
  let entry (g : C(Time T, periodicSobolevHn 1 1 (s + 2))) : PeriodicSobolevTimeAlgebra hT s :=
    ⟨⟨(tr g, lp g), (Analysis.mem_timeContinuousImageGraph_iff hT r (tr g) (lp g)).mpr
      (by filter_upwards [Analysis.clampedContinuousTimeToLp_ae hT g] with t ht; exact congrArg r ht.symm)⟩⟩
  let L : C(Time T, periodicSobolevHn 1 1 (s + 2)) →ₗ[ℝ] PeriodicSobolevTimeAlgebra hT s :=
    { toFun := entry
      map_add' := fun u v => congrArg PeriodicSobolevTimeAlgebra.mk
        (Subtype.ext (Prod.ext (map_add tr u v) (map_add lp u v)))
      map_smul' := fun c u => congrArg PeriodicSobolevTimeAlgebra.mk
        (Subtype.ext (Prod.ext (map_smul tr c u) (map_smul lp c u))) }
  let C := (4 : ℝ) * (2 : ℝ) ^ (s+2)
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := C(Time T, periodicSobolevHn 1 1 (s + 2))) (F := PeriodicSobolevTimeAlgebra hT s)
    L (C * (1 + Real.sqrt T)) ?_
  intro g
  exact norm_dataCoordinates_le hT s g

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- On the unit torus the embedding constant is the algebra scaling times `1 + √T`. -/
theorem norm_periodicContinuousDataToTimeAlgebra_le :
    ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := C(Time T, periodicSobolevHn 1 1 (s + 2))) (F := PeriodicSobolevTimeAlgebra hT s)
      (σ₁₂ := RingHom.id ℝ) (periodicContinuousDataToTimeAlgebra hT s) ≤
        (4 * (2 : ℝ)^(s+2)) * (1 + Real.sqrt T) := by
  unfold periodicContinuousDataToTimeAlgebra
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _


set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The uniform coefficient path bound, evaluated before taking operator norms. -/
theorem norm_periodicContinuousDataToTimeAlgebra_apply_le
    (g : C(Time T, periodicSobolevHn 1 1 (s + 2))) :
    ‖periodicContinuousDataToTimeAlgebra hT s g‖ ≤
      ((4 * (2 : ℝ)^(s+2)) * (1 + Real.sqrt T)) * ‖g‖ := by
  rw [PeriodicSobolevTimeAlgebra.norm_eq]
  exact norm_dataCoordinates_le hT s g

end DufetelleMath.MathematicalFinance

namespace DufetelleMath.Analysis

section ScaledData

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Represent uniform coefficient paths in coordinates scaled by their inclusion constant. -/
private noncomputable def scaledPiOne {n : ℕ} (C : ℝ) (u : Fin n → E) : PiLp 1 (fun _ : Fin n => E) :=
  WithLp.toLp 1 (fun i => C • u i)

/-- The scaled coordinate norm is the constant times the sum of the unscaled norms. -/
private theorem norm_scaledPiOne {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (u : Fin n → E) :
    ‖scaledPiOne C u‖ = C * ∑ i, ‖u i‖ := by
  rw [PiLp.norm_eq_of_L1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    change ‖C • u i‖ = C * ‖u i‖
    rw [norm_smul, Real.norm_of_nonneg hC]

/-- Embed the scaled coefficient coordinates with values in the source algebra. -/
private noncomputable def includeScaledPiOne {n : ℕ} (L : E →L[ℝ] A) (C : ℝ) :
    PiLp 1 (fun _ : Fin n => E) →L[ℝ] (Fin n → A) :=
  ContinuousLinearMap.pi (fun i =>
    (C⁻¹ • L).comp (PiLp.proj 1 (𝕜 := ℝ) (fun _ : Fin n => E) i))

end ScaledData

end DufetelleMath.Analysis

namespace DufetelleMath.MathematicalFinance

private abbrev Z {T : ℝ} (hT : 0 ≤ T) (s : ℕ) := PeriodicSobolevTimeAlgebra hT s

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ}

private noncomputable abbrev Path (T : ℝ) (s : ℕ) :=
  C(↥(Icc 0 T), periodicSobolevHn 1 1 (s + 2))

/-- The scale converting the uniform norms of the five coefficient fields to the data norm. -/
noncomputable def periodicContinuousDataScale (T : ℝ) (s : ℕ) : ℝ :=
  (4 * (2 : ℝ)^(s+2)) * (1 + Real.sqrt T)

private theorem periodicContinuousDataScale_pos (T : ℝ) (s : ℕ) :
    0 < periodicContinuousDataScale T s := by unfold periodicContinuousDataScale; positivity

/-- Uniform coefficient paths represented in the scaled data coordinates. -/
noncomputable abbrev PeriodicContinuousDataIncrements (T : ℝ) (s : ℕ) :=
  PiLp 1 (fun _ : Fin 5 => Path T s)

/-- Encode the physical coefficients in the data space. -/
noncomputable def periodicContinuousDataOfFields {T : ℝ} {s : ℕ}
    (d : Fin 5 → Path T s) : PeriodicContinuousDataIncrements T s :=
  Analysis.scaledPiOne (E := Path T s) (periodicContinuousDataScale T s) d

set_option maxHeartbeats 900000 in
/-- The data norm is the sum of the uniform coefficient norms times the inclusion constant. -/
theorem norm_periodicContinuousDataOfFields {T : ℝ} {s : ℕ} (d : Fin 5 → Path T s) :
    ‖periodicContinuousDataOfFields d‖ = periodicContinuousDataScale T s * ∑ i, ‖d i‖ :=
  Analysis.norm_scaledPiOne (E := Path T s) (periodicContinuousDataScale_pos T s).le d

/-- The five scaled paths included in the periodic algebra of Section 5. -/
noncomputable def periodicContinuousDataCoordinates :
    PeriodicContinuousDataIncrements T s →L[ℝ] (Fin 5 → Z hT s) :=
  Analysis.includeScaledPiOne (E := Path T s) (A := Z hT s)
    (periodicContinuousDataToTimeAlgebra hT s) (periodicContinuousDataScale T s)


set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- Each scaled coordinate is decoded by the continuous path inclusion. -/
theorem periodicContinuousDataCoordinates_apply (d : PeriodicContinuousDataIncrements T s)
    (i : Fin 5) : periodicContinuousDataCoordinates (hT := hT) d i =
      (periodicContinuousDataScale T s)⁻¹ • periodicContinuousDataToTimeAlgebra hT s (d i) := rfl

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The inclusion of the scaled continuous data is contractive. -/
theorem norm_periodicContinuousDataCoordinates_apply_le (d : PeriodicContinuousDataIncrements T s) :
    ‖periodicContinuousDataCoordinates (hT := hT) d‖ ≤ ‖d‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg d)).mpr
  intro i
  let C := periodicContinuousDataScale T s
  let L : Path T s →L[ℝ] Z hT s := periodicContinuousDataToTimeAlgebra hT s
  rw [periodicContinuousDataCoordinates_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (periodicContinuousDataScale_pos T s).le)]
  change C⁻¹ * ‖L (d i)‖ ≤ ‖d‖
  calc
    _ ≤ C⁻¹ * (C * ‖d i‖) :=
      mul_le_mul_of_nonneg_left (norm_periodicContinuousDataToTimeAlgebra_apply_le hT s (d i)) (by
        exact inv_nonneg.mpr (periodicContinuousDataScale_pos T s).le)
    _ = ‖d i‖ := by rw [← mul_assoc, inv_mul_cancel₀ (periodicContinuousDataScale_pos T s).ne', one_mul]
    _ ≤ ‖d‖ := PiLp.norm_apply_le d i

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The data inclusion recovers the original coefficient paths as algebra elements. -/
theorem periodicContinuousDataCoordinates_ofFields (d : Fin 5 → Path T s) :
    periodicContinuousDataCoordinates (hT := hT) (periodicContinuousDataOfFields d) =
      fun i => periodicContinuousDataToTimeAlgebra hT s (d i) := by
  funext i
  let C := periodicContinuousDataScale T s
  let L : Path T s →L[ℝ] Z hT s := periodicContinuousDataToTimeAlgebra hT s
  rw [periodicContinuousDataCoordinates_apply]
  change C⁻¹ • L (C • d i) = L (d i)
  rw [map_smul, inv_smul_smul₀ (periodicContinuousDataScale_pos T s).ne']

end DufetelleMath.MathematicalFinance

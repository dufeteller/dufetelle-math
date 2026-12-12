import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeAlgebra

/-! Inclusion of continuous coefficient paths into the periodic time algebra. -/

open MeasureTheory Set
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance

private abbrev Time (T : ℝ) := ↥(Icc 0 T)

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)

private noncomputable def dataTimeRestriction : periodicSobolevHn 1 1 (s + 2) →L[ℝ] periodicSobolevHn 1 1 (s + 1) :=
  periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 1))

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
  change C * (‖tr g‖ + ‖lp g‖) ≤ C * (1 + Real.sqrt T) * ‖g‖
  have ht : ‖tr g‖ ≤ ‖g‖ := by
    apply (ContinuousMap.norm_le (tr g) (C := ‖g‖) (norm_nonneg g)).mpr
    intro t
    exact (norm_periodicSobolevHnRestrict_apply_le 1 1 (Nat.le_succ (s + 1)) (g t)).trans
      (g.norm_coe_le_norm t)
  calc
    _ ≤ C * (‖g‖ + Real.sqrt T * ‖g‖) := mul_le_mul_of_nonneg_left
      (add_le_add ht (Analysis.norm_clampedContinuousTimeToLp_le hT g)) (by positivity)
    _ = _ := by ring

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

end DufetelleMath.MathematicalFinance

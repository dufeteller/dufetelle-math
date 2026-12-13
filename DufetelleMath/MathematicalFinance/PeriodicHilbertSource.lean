import DufetelleMath.MathematicalFinance.PeriodicHigherSobolev
import Foundations.Analysis.LinearLeastSquaresResidual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space

/-! Hilbert norms on spatial jets and on the corresponding Bochner sources. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped InnerProductSpace ENNReal

namespace DufetelleMath.Analysis

variable {α E F : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bounded linear isomorphism of values induces a bounded linear
isomorphism of their Bochner spaces by pointwise composition. -/
noncomputable def bochnerContinuousLinearEquiv (e : E ≃L[ℝ] F)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) : Lp E p μ ≃L[ℝ] Lp F p μ := by
  let L := e.toContinuousLinearMap.compLpL p μ
  let R := e.symm.toContinuousLinearMap.compLpL p μ
  have hL (u : Lp E p μ) : R (L u) = u := by
    apply Lp.ext
    filter_upwards [e.symm.toContinuousLinearMap.coeFn_compLpL (L u),
      e.toContinuousLinearMap.coeFn_compLpL u] with t ht ht'
    change (R (L u)) t = e.symm ((L u) t) at ht
    change (L u) t = e (u t) at ht'
    rw [ht, ht', e.symm_apply_apply]
  have hR (u : Lp F p μ) : L (R u) = u := by
    apply Lp.ext
    filter_upwards [e.toContinuousLinearMap.coeFn_compLpL (R u),
      e.symm.toContinuousLinearMap.coeFn_compLpL u] with t ht ht'
    change (L (R u)) t = e ((R u) t) at ht
    change (R u) t = e.symm (u t) at ht'
    rw [ht, ht', e.apply_symm_apply]
  exact ContinuousLinearEquiv.equivOfInverse L R hL hR

theorem norm_bochnerContinuousLinearEquiv_le (e : E ≃L[ℝ] F)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) :
    ‖(bochnerContinuousLinearEquiv e p μ).toContinuousLinearMap‖ ≤
      ‖e.toContinuousLinearMap‖ :=
  e.toContinuousLinearMap.norm_compLpL_le

theorem norm_bochnerContinuousLinearEquiv_symm_le (e : E ≃L[ℝ] F)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) :
    ‖(bochnerContinuousLinearEquiv e p μ).symm.toContinuousLinearMap‖ ≤
      ‖e.symm.toContinuousLinearMap‖ :=
  e.symm.toContinuousLinearMap.norm_compLpL_le

end DufetelleMath.Analysis

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev Jet (x y : ℝ) (s : ℕ) (_ : PeriodicDerivativeIndex s) : Type :=
  ↥(PeriodicRectangleL2 x y)

private noncomputable def jetNormEquiv (x y : ℝ) (s : ℕ) :
    (∀ i, Jet x y s i) ≃L[ℝ] PiLp 2 (Jet x y s) :=
  (PiLp.continuousLinearEquiv 2 ℝ (Jet x y s)).symm

/-- The same closed spatial jets equipped with the finite Hilbert sum norm. -/
noncomputable def periodicSobolevHilbert (x y : ℝ) (s : ℕ) :
    Submodule ℝ (PiLp 2 (Jet x y s)) :=
  (periodicSobolevHn x y s).map (jetNormEquiv x y s).toLinearEquiv.toLinearMap

/-- The Hilbert sum norm gives the same topology on the periodic spatial jets. -/
noncomputable def periodicSobolevHilbertEquiv (x y : ℝ) (s : ℕ) :
    periodicSobolevHn x y s ≃L[ℝ] periodicSobolevHilbert x y s :=
  (jetNormEquiv x y s).submoduleMap _

theorem completeSpace_periodicSobolevHilbert (x y : ℝ) (s : ℕ) :
    CompleteSpace (periodicSobolevHilbert x y s) := by
  let _ : CompleteSpace (periodicSobolevHn x y s) := completeSpace_periodicSobolevHn x y s
  let e := (periodicSobolevHilbertEquiv x y s).symm
  exact (e.isUniformEmbedding.completeSpace_congr e.surjective).mpr inferInstance

theorem norm_periodicSobolevHilbertEquiv_symm_le (x y : ℝ) (s : ℕ) :
    ‖(periodicSobolevHilbertEquiv x y s).symm.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  change ‖(jetNormEquiv x y s).symm u.val‖ ≤ ‖u.val‖
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact PiLp.norm_apply_le u.val i

theorem periodicSobolevHilbert_norm_sq (x y : ℝ) (s : ℕ)
    (u : periodicSobolevHn x y s) :
    ‖periodicSobolevHilbertEquiv x y s u‖ ^ 2 = ∑ i, ‖u.val i‖ ^ 2 := by
  change ‖(jetNormEquiv x y s) u.val‖ ^ 2 = _
  rw [PiLp.norm_eq_of_L2]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖(jetNormEquiv x y s) u.val i‖)

/-- The spatial inner product adds the real L² inner products of all
derivative coordinates of the same order range. -/
theorem periodicSobolevHilbert_inner_eq_sum (x y : ℝ) (s : ℕ)
    (u v : periodicSobolevHn x y s) :
    ⟪periodicSobolevHilbertEquiv x y s u, periodicSobolevHilbertEquiv x y s v⟫_ℝ =
      ∑ i, ⟪u.val i, v.val i⟫_ℝ :=
  rfl

/-- Bochner L² with the Hilbert norm on the spatial derivative tuple. -/
noncomputable abbrev PeriodicHilbertSource (x y T : ℝ) (s : ℕ) : Type :=
  ↥(Lp (periodicSobolevHilbert x y s) 2 (volume.restrict (Ioc 0 T)))

/-- Identify the periodic Sobolev source space with the Hilbert source
without altering any derivative coordinate. -/
noncomputable def periodicHilbertSourceEquiv (x y T : ℝ) (s : ℕ) :
    Lp (periodicSobolevHn x y s) 2 (volume.restrict (Ioc 0 T)) ≃L[ℝ]
      PeriodicHilbertSource x y T s :=
  Analysis.bochnerContinuousLinearEquiv (periodicSobolevHilbertEquiv x y s) 2 _

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 2500000 in
theorem norm_periodicHilbertSourceEquiv_symm_le (x y T : ℝ) (s : ℕ) :
    ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := PeriodicHilbertSource x y T s)
      (F := ↥(Lp (periodicSobolevHn x y s) 2 (volume.restrict (Ioc 0 T))))
      (periodicHilbertSourceEquiv x y T s).symm.toContinuousLinearMap ≤ 1 :=
  (Analysis.norm_bochnerContinuousLinearEquiv_symm_le (periodicSobolevHilbertEquiv x y s)
    2 (volume.restrict (Ioc 0 T))).trans (norm_periodicSobolevHilbertEquiv_symm_le x y s)

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The source product used to assemble the normal equations is the time
integral of the spatial jet products. -/
theorem periodicHilbertSource_inner_eq_integral (x y T : ℝ) (s : ℕ)
    (u v : Lp (periodicSobolevHn x y s) 2 (volume.restrict (Ioc 0 T))) :
    ⟪periodicHilbertSourceEquiv x y T s u, periodicHilbertSourceEquiv x y T s v⟫_ℝ =
      ∫ t, ∑ i, ⟪(u t).val i, (v t).val i⟫_ℝ ∂volume.restrict (Ioc 0 T) := by
  let e := periodicSobolevHilbertEquiv x y s
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e.toContinuousLinearMap.coeFn_compLpL u,
    e.toContinuousLinearMap.coeFn_compLpL v] with t hu hv
  change (periodicHilbertSourceEquiv x y T s u) t = e (u t) at hu
  change (periodicHilbertSourceEquiv x y T s v) t = e (v t) at hv
  rw [hu, hv]
  exact periodicSobolevHilbert_inner_eq_sum x y s _ _

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- With the Hilbert norm on the periodic sources, the conforming minimizer
is unique and the original inverse bound still certifies its error. -/
theorem existsUnique_periodic_conforming_leastSquares
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x y T : ℝ} {s : ℕ}
    (L : X →L[ℝ] Lp (periodicSobolevHn x y s) 2 (volume.restrict (Ioc 0 T)))
    (hL : L.IsInvertible) (W : Submodule ℝ X) [FiniteDimensional ℝ W]
    {B : ℝ} (hB : ‖L.inverse‖ ≤ B)
    (f : Lp (periodicSobolevHn x y s) 2 (volume.restrict (Ioc 0 T))) :
    let E := periodicHilbertSourceEquiv x y T s
    let A := E.toContinuousLinearMap.comp L
    ∃! w : X, w ∈ W ∧
      (∀ v ∈ W, ‖E (L w - f)‖ ≤ ‖E (L v - f)‖) ∧
      ‖L.inverse f - w‖ ≤ B * ‖E (f - L w)‖ ∧
      ∀ v ∈ W, B * ‖E (f - L w)‖ ≤ B * ‖A‖ * ‖L.inverse f - v‖ := by
  intro E A
  have hE : E.toContinuousLinearMap.IsInvertible :=
    ContinuousLinearMap.isInvertible_equiv
  have hA : A.IsInvertible := hE.comp hL
  have hInv : A.inverse = L.inverse.comp E.symm.toContinuousLinearMap := by
    rw [show A = E.toContinuousLinearMap.comp L from rfl,
      hE.inverse_comp_of_left, ContinuousLinearMap.inverse_equiv]
  have hAnorm : ‖A.inverse‖ ≤ B := by
    rw [hInv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_periodicHilbertSourceEquiv_symm_le x y T s)).trans hB)
  have hAf : A.inverse (E f) = L.inverse f := by rw [hInv, ContinuousLinearMap.comp_apply]; simp
  simpa only [hAf, A, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, map_sub] using
    Analysis.existsUnique_conforming_leastSquares A hA W hAnorm (E f)

end DufetelleMath.MathematicalFinance

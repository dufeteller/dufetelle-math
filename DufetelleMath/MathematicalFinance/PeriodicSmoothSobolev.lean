/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyNegativeSobolev
import LSV.SmoothTestLinearity
import Mathlib.Analysis.Normed.Operator.Extend

/-! A dense linear representation of the periodic H¹ space by smooth jets. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

/-- The submodule of smooth functions with the two prescribed periods. -/
def smoothPeriodicFunctions (Lx Ly : ℝ) : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ PeriodicXY u Lx Ly}
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' hu hv := ⟨hu.1.add hv.1, hu.2.add hv.2⟩
  smul_mem' r _ hu := ⟨contDiff_const.mul hu.1, hu.2.map (fun v => r * v)⟩

/-- A continuous real function on the normalized rectangle is square integrable. -/
theorem continuous_memLp_periodicRectangle (Lx Ly : ℝ) {u : ℝ × ℝ → ℝ} (cu : Continuous u) :
    MemLp u 2 ((cellMeasure Lx).prod (cellMeasure Ly)) := by
  apply (memLp_two_iff_integrable_sq_norm cu.aestronglyMeasurable).mpr
  rw [normalized_rectangle_measure]
  simp only [Real.norm_eq_abs, sq_abs]
  apply Integrable.smul_measure _ (by finiteness)
  exact continuous_rect_integrable Lx Ly (fun x y => u (x,y) ^ 2) (cu.fun_pow 2)

/-- Value and derivative classes define a linear map from smooth periodic
functions to the periodic Sobolev graph. -/
noncomputable def smoothPeriodicSobolevLinearJet (Lx Ly : ℝ) :
    smoothPeriodicFunctions Lx Ly →ₗ[ℝ] periodicSobolevH1 Lx Ly where
  toFun := fun u => smoothPeriodicSobolevTest u.val u.property.1 u.property.2
  map_add' u v := by
    apply Subtype.ext
    change smoothPeriodicSobolevJet Lx Ly (u.val + v.val) (u.property.1.add v.property.1) =
      smoothPeriodicSobolevJet Lx Ly u.val u.property.1 + smoothPeriodicSobolevJet Lx Ly v.val v.property.1
    let J (w : ℝ × ℝ → ℝ) (hw : Continuous w) := (continuous_memLp_periodicRectangle Lx Ly hw).toLp w
    have jc (a b : ℝ × ℝ → ℝ) (ca : Continuous a) (cb : Continuous b) (h : a = b) :
        J a ca = J b cb := by subst b; rfl
    have ja (a b : ℝ × ℝ → ℝ) (ca : Continuous a) (cb : Continuous b) :
        J (a + b) (ca.add cb) = J a ca + J b cb :=
      MemLp.toLp_add (continuous_memLp_periodicRectangle Lx Ly ca) (continuous_memLp_periodicRectangle Lx Ly cb)
    have ex : partialX (u.val + v.val) = partialX u.val + partialX v.val :=
      partialX_test_add _ _ u.property.1 v.property.1
    have ey : partialY (u.val + v.val) = partialY u.val + partialY v.val :=
      partialY_test_add _ _ u.property.1 v.property.1
    apply Prod.ext
    · exact ja _ _ u.property.1.continuous v.property.1.continuous
    · apply Prod.ext
      · have P := ja (partialX u.val) (partialX v.val) (smooth_partialX _ u.property.1).continuous
          (smooth_partialX _ v.property.1).continuous
        exact (jc _ _ (smooth_partialX _ (u.property.1.add v.property.1)).continuous
          ((smooth_partialX _ u.property.1).continuous.add (smooth_partialX _ v.property.1).continuous)
          ex).trans P
      · have P := ja (partialY u.val) (partialY v.val) (smooth_partialY _ u.property.1).continuous
          (smooth_partialY _ v.property.1).continuous
        exact (jc _ _ (smooth_partialY _ (u.property.1.add v.property.1)).continuous
          ((smooth_partialY _ u.property.1).continuous.add (smooth_partialY _ v.property.1).continuous)
          ey).trans P
  map_smul' r u := by
    apply Subtype.ext
    change smoothPeriodicSobolevJet Lx Ly (r • u.val) (contDiff_const.mul u.property.1) =
      r • smoothPeriodicSobolevJet Lx Ly u.val u.property.1
    let J (w : ℝ × ℝ → ℝ) (hw : Continuous w) := (continuous_memLp_periodicRectangle Lx Ly hw).toLp w
    have jc (a b : ℝ × ℝ → ℝ) (ca : Continuous a) (cb : Continuous b) (h : a = b) :
        J a ca = J b cb := by subst b; rfl
    have js (a : ℝ × ℝ → ℝ) (ca : Continuous a) : J (r • a) (continuous_const.mul ca) = r • J a ca :=
      MemLp.toLp_const_smul r (continuous_memLp_periodicRectangle Lx Ly ca)
    have ex : partialX (r • u.val) = r • partialX u.val := partialX_test_const_mul _ _ u.property.1
    have ey : partialY (r • u.val) = r • partialY u.val := partialY_test_const_mul _ _ u.property.1
    apply Prod.ext
    · exact js _ u.property.1.continuous
    · apply Prod.ext
      · have P := js (partialX u.val) (smooth_partialX _ u.property.1).continuous
        exact (jc _ _ (smooth_partialX _ (contDiff_const.mul u.property.1)).continuous
          (continuous_const.mul (smooth_partialX _ u.property.1).continuous) ex).trans P
      · have P := js (partialY u.val) (smooth_partialY _ u.property.1).continuous
        exact (jc _ _ (smooth_partialY _ (contDiff_const.mul u.property.1)).continuous
          (continuous_const.mul (smooth_partialY _ u.property.1).continuous) ey).trans P

/-- Every periodic H¹ test is a limit of smooth periodic jets in the graph norm. -/
theorem denseRange_smoothPeriodicSobolevLinearJet (Lx Ly : ℝ) :
    DenseRange (smoothPeriodicSobolevLinearJet Lx Ly) := by
  let E := PeriodicRectangleL2 Lx Ly
  let H := periodicSobolevH1 Lx Ly
  let j := smoothPeriodicSobolevLinearJet Lx Ly
  let I : H →ₗ[ℝ] E × E × E := H.subtype
  let K := (I.comp j).range
  have eK : (K : Set (E × E × E)) = (fun v : H => v.val) '' Set.range j := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨j u, ⟨u,rfl⟩, rfl⟩
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨u,rfl⟩
  have leK : H ≤ K.topologicalClosure := by
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro w ⟨ψ,hψ,hp,rfl⟩
    exact ⟨⟨ψ,hψ,hp⟩,rfl⟩
  intro v
  change v ∈ closure (Set.range j)
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← eK]
  exact leK v.property

end DufetelleMath.MathematicalFinance

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Coordinate control in a Bochner space with finite product values. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DufetelleMath.Analysis

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  (μ : Measure Ω)

private abbrev Full := ↥(Lp (∀ i, E i) 2 μ)
private abbrev Component (i : ι) := ↥(Lp (E i) 2 μ)

/-- Coordinate projection of a Bochner field valued in a finite product. -/
def bochnerPiCoordinate (i : ι) : Full E μ →L[ℝ] Component E μ i :=
  (ContinuousLinearMap.proj i : (∀ i, E i) →L[ℝ] E i).compLpL 2 μ

private def bochnerPiSingle (i : ι) : Component E μ i →L[ℝ] Full E μ :=
  (ContinuousLinearMap.single ℝ E i).compLpL 2 μ

omit [DecidableEq ι] in
private theorem bochnerPiCoordinate_ae (i : ι) (v : Full E μ) :
    bochnerPiCoordinate E μ i v =ᵐ[μ] fun t => v t i :=
  (ContinuousLinearMap.proj i : (∀ i, E i) →L[ℝ] E i).coeFn_compLpL v

private theorem bochnerPiSingle_ae (i : ι) (v : Component E μ i) :
    bochnerPiSingle E μ i v =ᵐ[μ] fun t => Pi.single i (v t) :=
  (ContinuousLinearMap.single ℝ E i).coeFn_compLpL v

private theorem bochnerPiSingle_norm (i : ι) (v : Component E μ i) : ‖bochnerPiSingle E μ i v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [bochnerPiSingle_ae E μ i v] with t h
  rw [h]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj]

private theorem bochnerPi_sum_single (v : Full E μ) :
    (∑ i : ι, bochnerPiSingle E μ i (bochnerPiCoordinate E μ i v)) = v := by
  let f (i : ι) := bochnerPiSingle E μ i (bochnerPiCoordinate E μ i v)
  have h : ∀ᵐ t ∂μ, ∀ i : ι, f i t = Pi.single i (v t i) :=
    ae_all_iff.mpr fun i => (bochnerPiSingle_ae E μ i (bochnerPiCoordinate E μ i v)).trans
      ((bochnerPiCoordinate_ae E μ i v).mono fun t h => congrArg (Pi.single i) h)
  apply Lp.ext
  filter_upwards [h,Lp.coeFn_finsetSum Finset.univ f] with t ht hs
  change (∑ i : ι, f i) t = v t
  rw [hs]
  funext i
  simp only [Finset.sum_apply, ht]
  exact Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne (Ne.symm hj) _) (by simp)
    |>.trans (Pi.single_eq_same i _)

/-- In the Bochner product norm, the sum of component norms bounds the
norm of the original field. -/
theorem norm_bochnerPi_le_sum_coordinate (v : Full E μ) :
    ‖v‖ ≤ ∑ i : ι, ‖bochnerPiCoordinate E μ i v‖ := by
  nth_rw 1 [← bochnerPi_sum_single E μ v]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    bochnerPiSingle_norm E μ i (bochnerPiCoordinate E μ i v))

/-- Componentwise strong Bochner convergence implies strong convergence
in the finite product's Bochner norm. -/
theorem tendsto_bochnerPi_of_tendsto_coordinates {α : Type*} {l : Filter α}
    (v : α → Full E μ) (w : Full E μ)
    (h : ∀ i, Tendsto (fun a => bochnerPiCoordinate E μ i (v a)) l (𝓝 (bochnerPiCoordinate E μ i w))) :
    Tendsto v l (𝓝 w) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc (i : ι) := tendsto_iff_norm_sub_tendsto_zero.mp (h i)
  have hs := tendsto_finsetSum (f := fun i a => ‖bochnerPiCoordinate E μ i (v a) -
    bochnerPiCoordinate E μ i w‖) Finset.univ (fun i _ => hc i)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) (by simpa only [Finset.sum_const_zero] using hs)
  simpa only [map_sub] using norm_bochnerPi_le_sum_coordinate E μ (v a - w)

/-- A finite family of Bochner coordinates assembles into one product-valued field. -/
theorem exists_bochnerPi_of_coordinates (v : ∀ i, Component E μ i) :
    ∃ w : Full E μ, ∀ i, bochnerPiCoordinate E μ i w = v i := by
  let f (i : ι) := bochnerPiSingle E μ i (v i)
  let w := ∑ i : ι, f i
  have hf : ∀ᵐ t ∂μ, ∀ i, f i t = Pi.single i (v i t) :=
    ae_all_iff.mpr fun i => bochnerPiSingle_ae E μ i (v i)
  have hw : ∀ᵐ t ∂μ, w t = ∑ i : ι, f i t := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ f] with t ht
    change (∑ i, f i) t = (∑ i, (f i : Ω → ∀ j, E j)) t at ht
    simpa only [w,Finset.sum_apply] using ht
  refine ⟨w,fun i => Lp.ext ?_⟩
  filter_upwards [bochnerPiCoordinate_ae E μ i w,hf,hw] with t ht hff hww
  rw [ht,hww,Finset.sum_apply]
  simp only [hff]
  exact Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne (Ne.symm hj) _) (by simp)
    |>.trans (Pi.single_eq_same i _)

/-- The pointwise inclusion of a closed value subspace is also isometric
on the Bochner spaces. -/
def bochnerPiSubmoduleInclusion (V : Submodule ℝ (∀ i, E i)) :
    Lp V 2 μ →ₗᵢ[ℝ] Full E μ where
  toLinearMap := (V.subtypeL.compLpL 2 μ).toLinearMap
  norm_map' v := by
    let w := V.subtypeL.compLpL 2 μ v
    have e : ∀ᵐ t ∂μ, ‖w t‖ = ‖v t‖ := by
      filter_upwards [V.subtypeL.coeFn_compLpL (p := 2) v] with t ht
      change w t = V.subtypeL (v t) at ht
      rw [ht]
      rfl
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (e.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (e.mono fun _ h => h.ge))

/-- If all coordinates of fields in a closed value subspace converge,
their limits belong to a field in that same subspace. -/
theorem exists_bochnerPiSubmodule_of_tendsto_coordinates {α : Type*} {l : Filter α} [l.NeBot]
    (V : Submodule ℝ (∀ i, E i)) [CompleteSpace V]
    (v : α → Lp V 2 μ) (w : ∀ i, Component E μ i)
    (h : ∀ i, Tendsto (fun a => bochnerPiCoordinate E μ i (bochnerPiSubmoduleInclusion E μ V (v a)))
      l (𝓝 (w i))) :
    ∃ z : Lp V 2 μ, (∀ i, bochnerPiCoordinate E μ i (bochnerPiSubmoduleInclusion E μ V z) = w i) ∧
      Tendsto v l (𝓝 z) := by
  obtain ⟨g,hg⟩ := exists_bochnerPi_of_coordinates E μ w
  let I := bochnerPiSubmoduleInclusion E μ V
  have h' (i : ι) : Tendsto (fun a => bochnerPiCoordinate E μ i (I (v a))) l
      (𝓝 (bochnerPiCoordinate E μ i g)) := by rw [hg i]; exact h i
  have hI : Tendsto (fun a => I (v a)) l (𝓝 g) :=
    tendsto_bochnerPi_of_tendsto_coordinates E μ _ g h'
  have hh : IsClosed (range I) := I.isometry.isClosedEmbedding.isClosed_range
  have he : g ∈ range I := hh.mem_of_tendsto hI (Eventually.of_forall fun a => mem_range_self _)
  obtain ⟨z,rfl⟩ := he
  exact ⟨z,hg,I.isometry.isEmbedding.tendsto_nhds_iff.mpr hI⟩

end
end DufetelleMath.Analysis

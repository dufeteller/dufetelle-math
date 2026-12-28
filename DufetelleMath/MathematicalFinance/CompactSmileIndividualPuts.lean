/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CompactSmileQuoteGrid
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Fintype.EquivFin

/-! Individual put strikes in any nonempty bounded strike zones. -/

open Filter Function InnerProductSpace MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

private theorem exists_strikeGrid_cover (K : Set ℝ) (hK : Bornology.IsBounded K) (hn : K.Nonempty)
    {d : ℝ} (hd : 0 < d) :
    ∃ (n : ℕ) (_default : Fin n) (grid : Fin n → ℝ),
      (∀ j, grid j ∈ K) ∧ ∀ x ∈ K, ∃ j, |grid j-x| ≤ d := by
  classical
  have hTotal : TotallyBounded K := hK.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨S,hS,hSfin,hCover⟩ := hTotal.exists_subset (Metric.dist_mem_uniformity hd)
  have hCover' (x : ℝ) (hx : x ∈ K) : ∃ y ∈ S, dist x y < d := by
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hCover hx)
    obtain ⟨hyS,hxy⟩ := mem_iUnion.mp hy
    exact ⟨y,hyS,hxy⟩
  let _ : Fintype S := hSfin.fintype
  let eq := Fintype.equivFin S
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy,_⟩ := hCover' x hx
  refine ⟨Fintype.card S,eq ⟨y,hy⟩,fun i => (eq.symm i).val,fun i => hS (eq.symm i).prop,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hCover' x hx
  refine ⟨eq ⟨y,hy⟩,?_⟩
  change |(eq.symm (eq ⟨y,hy⟩)).val-x| ≤ d
  rw [Equiv.symm_apply_apply,abs_sub_comm,← Real.dist_eq]
  exact hxy.le

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
local notation "H" => EuclideanSpace ℝ ι

/-- A compact scored smile Jacobian of full rank gives one individual
put per bounded zone, without a prescribed quoted grid. -/
theorem exists_individualPuts_in_zones_of_compactSmileJacobian (μ : ι → Measure Ω) [∀ i, SFinite (μ i)]
    (spot : ι → Ω → ℝ) (score : ι → Ω → H) (f : ι → ℝ → ℝ) (zone : ι → Set ℝ)
    (hs : ∀ i, Measurable (spot i)) (hspot : ∀ i, ∀ᵐ ω ∂μ i, 0 ≤ spot i ω)
    (hscore : ∀ i, Integrable (score i) (μ i))
    (hf : ∀ i, Differentiable ℝ (f i)) (hf' : ∀ i, Differentiable ℝ (deriv (f i)))
    (hf'' : ∀ i, Continuous (deriv (deriv (f i)))) (hfC : ∀ i, HasCompactSupport (f i))
    (hfZone : ∀ i, tsupport (f i) ⊆ zone i)
    (hb : ∀ i, Bornology.IsBounded (zone i)) (hn : ∀ i, (zone i).Nonempty)
    (A : H ≃L[ℝ] H) {L : ℝ} (hL : 0 ≤ L) (hScoreBound : ∀ i, (∫ ω, ‖score i ω‖ ∂μ i) ≤ L)
    (hA : ∀ i x, A x i = ⟪(∫ ω, f i (spot i ω) • score i ω ∂μ i),x⟫_ℝ) :
    ∃ k : ι → ℝ, (∀ i, k i ∈ zone i) ∧
      (Matrix.of fun i j => scoredPutStrikeRow (μ := μ i) (spot i) (score i) (k i) j).det ≠ 0 := by
  let M := ‖A.symm.toContinuousLinearMap‖*L*Real.sqrt (∑ i, (∫ k, |deriv (deriv (f i)) k|)^2)
  have hM : 0 ≤ M := by positivity
  let d := (1+M)⁻¹
  have hp : 0 < 1+M := by linarith
  have hd : 0 < d := inv_pos.mpr hp
  have hBound : d*M < 1 := by
    change (1+M)⁻¹*M < 1
    rw [mul_comm,← div_eq_mul_inv]
    exact (div_lt_one hp).mpr (by linarith)
  have hFine : ‖A.symm.toContinuousLinearMap‖ *
      (d*L*Real.sqrt (∑ i, (∫ k, |deriv (deriv (f i)) k|)^2)) < 1 := by
    convert hBound using 1
    dsimp only [M]
    ring
  choose n default grid hg hCover using fun i => exists_strikeGrid_cover (zone i) (hb i) (hn i) hd
  obtain ⟨k,hk,hRank⟩ := exists_individualPuts_of_compactSmileJacobian μ spot score f zone hs hspot hscore
    hf hf' hf'' hfC hfZone default grid hg A hd.le hL hScoreBound hCover hA hFine
  exact ⟨fun i => grid i (k i),hk,hRank⟩

end DufetelleMath.MathematicalFinance

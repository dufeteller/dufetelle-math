/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RelativeFields

/-!
# The disjoint dyadic cover and its total cost
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic hiding kernel
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}

open Fisher (kernel kernel_smooth kernel_compact kernel_support kernel_mass kernel_integrable)

open LSV.Interval (PriceDensity SectionDerivative)
open Fisher (smoothed times plane Section convolution_integrable)
variable {D : V5.Data} (H : V5.Target D) (P : PriceDensity D.T Q) (hQ : PriceEquation D.a D.T Q)

open Flux (radius radius_pos radius_le radius_limit)
open V5 (scoreCost measurable_scoreCost)
variable {n j : ℕ} {τ : ℝ}

variable {J : Field} {A : ℝ≥0∞}

variable {g : Field} {m : ℕ}

open Flux (line cost)
variable {W V : ℕ → Field}


def edge (T : ℝ) (j : ℕ) := T/2 * (1/2:ℝ)^j
def interval (T : ℝ) (j : ℕ) := Ioc (edge T j) (2*edge T j)

theorem edge_pos (ht : 0 < T) (j : ℕ) : 0 < edge T j := by unfold edge; positivity

theorem edge_le (ht : 0 < T) (j : ℕ) : 2*edge T j ≤ T := by
  unfold edge
  rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact mul_le_of_le_one_right ht.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem edge_next (T : ℝ) (j : ℕ) : 2*edge T (j+1) = edge T j := by
  unfold edge
  rw [pow_succ]
  ring

theorem cover (ht : 0 < T) : Ioc 0 T = ⋃ n, interval T n := by
  refine Subset.antisymm ?_ (iUnion_subset fun n => Ioc_subset_Ioc (edge_pos ht n).le (edge_le ht n))
  intro t hx
  have tend : Tendsto (edge T) atTop (𝓝 0) := by
    unfold edge
    simpa only [mul_zero,radius] using radius_limit.const_mul (T/2)
  obtain ⟨n,hn⟩ := (tend.eventually (gt_mem_nhds hx.1)).exists
  induction n with
  | zero => exact mem_iUnion.mpr ⟨0,hn,hx.2.trans_eq (by simp [edge]; ring)⟩
  | succ n ih =>
    rcases lt_or_ge (edge T n) t with hh|hh
    · exact ih hh
    exact mem_iUnion.mpr ⟨n+1,hn,hh.trans_eq (edge_next T n).symm⟩

theorem intervals_disjoint (ht : 0 < T) :
    Pairwise (fun i j => Disjoint (interval T i) (interval T j)) := by
  have hm : Antitone (edge T) := antitone_nat_of_succ_le fun i => by
    linarith [edge_next T i,edge_pos ht i]
  have h {i j : ℕ} (hij : i < j) : Disjoint (interval T i) (interval T j) := by
    refine Set.disjoint_left.mpr fun t hi hj => ?_
    have he := hm (show i+1 ≤ j from hij)
    linarith [edge_next T i,hi.1,hj.2]
  intro i j hij
  rcases hij.lt_or_gt with he|he
  · exact h he
  exact (h he).symm

theorem partition (ht : 0 < T) :
    ∃ r : ℝ → ℝ, ∀ j, ∀ t ∈ interval T j, r t = edge T j := by
  classical
  refine ⟨fun t => if h : ∃ j, t ∈ interval T j then edge T h.choose else 0,?_⟩
  intro j t hj
  have he : ∃ j, t ∈ interval T j := ⟨j,hj⟩
  dsimp only
  rw [dite_eq_left he]
  exact congrArg (edge T) (Classical.byContradiction fun h =>
    Set.disjoint_left.mp (intervals_disjoint ht h) he.choose_spec hj)

theorem paid_sum (ht : 0 < T) {u : ℝ → ℝ}
    (hu : ∀ t ∈ Ioc 0 T, 0 ≤ u t) (h : ∀ j, Paid (edge T j) B u) :
    IntegrableOn u (Ioc 0 T) ∧ (∫ t in Ioc 0 T, u t) ≤ ∑' j, B * edge T j := by
  have hs : Summable (fun j => B * edge T j) :=
    (summable_geometric_two.mul_left (T/2)).mul_left B
  have hh (j : ℕ) : (∫ t in interval T j, ‖u t‖) ≤ B*edge T j := by
    refine le_trans (le_of_eq ?_) (h j).2
    exact setIntegral_congr_fun measurableSet_Ioc fun t hx =>
      Real.norm_of_nonneg (hu t ⟨(edge_pos ht j).trans hx.1,hx.2.trans (edge_le ht j)⟩)
  rw [cover ht]
  have hi := integrableOn_iUnion_of_summable_integral_norm (s := interval T) (fun n => (h n).1)
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hh hs)
  have he := hasSum_integral_iUnion (fun _ => measurableSet_Ioc) (intervals_disjoint ht) hi
  exact ⟨hi,he.tsum_eq ▸ he.summable.tsum_le_tsum (fun n => (h n).2) hs⟩

end Morrey

end
end LSV.Calibration.CIR

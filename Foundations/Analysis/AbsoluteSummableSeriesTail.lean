import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Finite truncation of an absolutely controlled series. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The norm of the omitted series is bounded by the sum of any
summable termwise majorant on the complement of the retained indices. -/
theorem norm_hasSum_sub_finset_le {ι E : Type*} [NormedAddCommGroup E]
    {p : ι → E} {r : E} (hp : HasSum p r) (s : Finset ι)
    {g : ι → ℝ} (hg : Summable g) (hPg : ∀ k, ‖p k‖ ≤ g k) :
    ‖r-∑ k ∈ s, p k‖ ≤ ∑' k : {k // k ∉ s}, g k.val := by
  let C := {k // k ∉ s}
  let q (k : C) := p k.val
  let b (k : C) := g k.val
  have hB : Summable b := hg.comp_injective Subtype.val_injective
  have hQ : Summable (fun k => ‖q k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => hPg k.val) hB
  have hT : (∑ k ∈ s, p k)+(∑' k : C, q k) = r :=
    (hp.summable.sum_add_tsum_compl (s := s)).trans hp.tsum_eq
  have hTail : r-(∑ k ∈ s, p k) = ∑' k : C, q k := (congrArg (fun x => x-(∑ k ∈ s, p k)) hT.symm).trans (add_sub_cancel_left _ _)
  exact (congrArg norm hTail).trans_le ((norm_tsum_le_tsum_norm hQ).trans
    (hQ.tsum_le_tsum (fun k => hPg k.val) hB))

end DufetelleMath.Analysis

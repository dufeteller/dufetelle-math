import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-! A projective quotient has a global continuous representative near a compact pole-free interval. -/

open Set Filter
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- A quotient whose denominator is nonzero on a compact real interval
can be extended continuously and still agree with the quotient on a
neighborhood of every point of the interval. -/
theorem exists_continuous_projectivePath_near_Icc {n d : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hn : Continuous n) (hd : Continuous d) (hdN : ∀ t ∈ Icc 0 T, d t ≠ 0) :
    ∃ z : ℝ → ℂ, Continuous z ∧ ∀ t ∈ Icc 0 T, z =ᶠ[𝓝 t] fun u => n u/d u := by
  let U := d ⁻¹' ({0} : Set ℂ)ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage hd
  have hSub : Icc (0 : ℝ) T ⊆ U := hdN
  obtain ⟨δ,hδ,hClose⟩ := isCompact_Icc.exists_thickening_subset_open hU hSub
  let a := -δ/2
  let b := T+δ/2
  have hab : a ≤ b := by dsimp only [a,b]; linarith
  have hEnlarge : Icc a b ⊆ U := by
    intro x hx
    apply hClose
    rw [Metric.mem_thickening_iff]
    by_cases h₀ : x < 0
    · refine ⟨0,⟨le_rfl,hT⟩,?_⟩
      rw [Real.dist_eq,sub_zero,abs_of_neg h₀]
      have h := hx.1
      dsimp only [a] at h
      linarith
    · by_cases h₁ : x ≤ T
      · exact ⟨x,⟨le_of_not_gt h₀,h₁⟩,by simpa only [dist_self] using hδ⟩
      · refine ⟨T,⟨hT,le_rfl⟩,?_⟩
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h₁))]
        have h := hx.2
        dsimp only [b] at h
        linarith
  let p := projIcc a b hab
  let z (x : ℝ) := n (p x).val/d (p x).val
  have hp : Continuous (fun x : ℝ => (p x).val) := continuous_subtype_val.comp continuous_projIcc
  have hz : Continuous z := (hn.comp hp).div (hd.comp hp) fun x => hEnlarge (p x).prop
  refine ⟨z,hz,fun t ht => ?_⟩
  have htI : t ∈ Ioo a b := by
    constructor
    · exact (show a < 0 by dsimp only [a]; linarith).trans_le ht.1
    · exact ht.2.trans_lt (lt_add_of_pos_right _ (half_pos hδ))
  filter_upwards [Ioo_mem_nhds htI.1 htI.2] with x hx
  have hx' : x ∈ Icc a b := Ioo_subset_Icc_self hx
  simp only [z,p,projIcc_of_mem hab hx']

end DufetelleMath.Analysis

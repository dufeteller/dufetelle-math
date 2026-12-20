import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

/-! Preventing a first zero of a projective denominator by a uniform quotient bound. -/

open Set

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- A projective pair that never vanishes simultaneously cannot develop
a pole if the modulus of its quotient is bounded up to every earlier time. -/
theorem projectivePath_denominator_ne_zero {n d : ℝ → ℂ} {T M : ℝ}
    (hn : Continuous n) (hd : Continuous d) (hd₀ : d 0 ≠ 0)
    (hPair : ∀ t ∈ Icc 0 T, n t ≠ 0 ∨ d t ≠ 0)
    (hBound : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, d s ≠ 0) → ‖n t‖ ≤ M*‖d t‖) :
    ∀ t ∈ Icc 0 T, d t ≠ 0 := by
  intro t ht ht0
  let Z := Icc (0 : ℝ) T ∩ d ⁻¹' ({0} : Set ℂ)
  have hZc : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hd)
  have hZn : Z.Nonempty := ⟨t,ht,ht0⟩
  obtain ⟨r,hr,hMin⟩ := hZc.exists_isMinOn hZn continuous_id.continuousOn
  have hr0 : d r = 0 := hr.2
  have hrP : 0 < r := lt_of_le_of_ne hr.1.1 (fun h => hd₀ (h ▸ hr0))
  have hBefore : Ico (0 : ℝ) r ⊆ {x | ‖n x‖ ≤ M*‖d x‖} := by
    intro x hx
    apply hBound x ⟨hx.1,hx.2.le.trans hr.1.2⟩
    intro s hs hs0
    have hsZ : s ∈ Z := ⟨⟨hs.1,hs.2.trans (hx.2.le.trans hr.1.2)⟩,hs0⟩
    exact (not_le_of_gt (hs.2.trans_lt hx.2)) (hMin hsZ)
  have hClosed : IsClosed {x | ‖n x‖ ≤ M*‖d x‖} := isClosed_le hn.norm (continuous_const.mul hd.norm)
  have hrCl : r ∈ closure (Ico (0 : ℝ) r) := by rw [closure_Ico hrP.ne]; exact ⟨hrP.le,le_rfl⟩
  have hrLe : ‖n r‖ ≤ M*‖d r‖ := (closure_minimal hBefore hClosed) hrCl
  have hn0 : n r = 0 := norm_eq_zero.mp (le_antisymm (by simpa only [hr0,norm_zero,mul_zero] using hrLe) (norm_nonneg _))
  exact (hPair r hr.1).elim (fun h => h hn0) (fun h => h hr0)

end DufetelleMath.Analysis

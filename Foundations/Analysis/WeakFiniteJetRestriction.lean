/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakFiniteJetPackage

/-! Order restriction of the complete finite weak jet graphs. -/

open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (value derivTest : ι → E →L[ℝ] F)

/-- Discard the weak derivatives above `r`, keeping the lower jets and
all of their adjacent weak identities. -/
noncomputable def weakFiniteJetRestrict {r n : ℕ} (h : r ≤ n) :
    weakFiniteJetGraph n value derivTest →L[ℝ] weakFiniteJetGraph r value derivTest := by
  let j (k : Fin (r+1)) : Fin (n+1) := ⟨k, k.isLt.trans_le (Nat.succ_le_succ h)⟩
  let restrict (u : weakFiniteJetGraph n value derivTest) : lp (fun _ : Fin (r+1) => E) ⊤ :=
    ⟨fun k => u.val (j k), memℓp_infty ⟨‖u‖,by
      rintro _ ⟨k,rfl⟩
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero u.val (j k)⟩⟩
  have hWeak (u : weakFiniteJetGraph n value derivTest) :
      restrict u ∈ weakFiniteJetGraph r value derivTest := by
    apply (mem_weakFiniteJetGraph_iff r value derivTest _).mpr
    intro k φ
    let l : Fin n := ⟨k,k.isLt.trans_le h⟩
    exact (mem_weakFiniteJetGraph_iff n value derivTest u.val).mp u.prop l φ
  let L : weakFiniteJetGraph n value derivTest →ₗ[ℝ] weakFiniteJetGraph r value derivTest :=
    { toFun := fun u => ⟨restrict u,hWeak u⟩
      map_add' u v := by apply Subtype.ext; ext k; rfl
      map_smul' c u := by apply Subtype.ext; ext k; rfl }
  exact L.mkContinuous 1 fun u => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg u) (fun k => lp.norm_apply_le_norm ENNReal.top_ne_zero u.val (j k))

@[simp]
theorem weakFiniteJetRestrict_apply {r n : ℕ} (h : r ≤ n)
    (u : weakFiniteJetGraph n value derivTest) (k : Fin (r+1)) :
    (weakFiniteJetRestrict value derivTest h u).val k =
      u.val ⟨k,k.isLt.trans_le (Nat.succ_le_succ h)⟩ := rfl

/-- Order restriction preserves the bound of the original jet. -/
theorem norm_weakFiniteJetRestrict_apply_le {r n : ℕ} (h : r ≤ n)
    (u : weakFiniteJetGraph n value derivTest) : ‖weakFiniteJetRestrict value derivTest h u‖ ≤ ‖u‖ := by
  exact lp.norm_le_of_forall_le (norm_nonneg u) fun k => by
    change ‖u.val ⟨k,k.isLt.trans_le (Nat.succ_le_succ h)⟩‖ ≤ ‖u‖
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero u.val _

end DufetelleMath.Analysis

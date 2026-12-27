/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarIntervalExit

/-! A strictly positive continuous factor eventually avoids both exit barriers. -/

open Filter Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open LSV

/-- Along a positive continuous path, the compact interval stops coincide
with the terminal date for every sufficiently large interval. -/
theorem cirEventually_intervalExit_eq_horizon_of_positive
    {T : ℝ} (hT : 0 ≤ T) (X : C(Icc (0 : ℝ) T,ℝ)) (hX : ∀ t, 0 < X t)
    (ε L : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hL : Tendsto L atTop atTop) :
    ∀ᶠ n in atTop, (scalarIntervalExit hT (ε n) (L n) X).val = T := by
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  obtain ⟨tMin,_,hMin⟩ := isCompact_univ.exists_isMinOn ⟨t₀,mem_univ _⟩ X.continuous.continuousOn
  filter_upwards [hε.eventually (gt_mem_nhds (hX tMin)),tendsto_atTop.1 hL (‖X‖+1)] with n hl hr
  have hInside (t : Icc (0 : ℝ) T) : X t ∈ Ioo (ε n) (L n) := ⟨
    hl.trans_le (hMin (mem_univ t)),((le_abs_self _).trans (X.norm_coe_le_norm t)).trans_lt
      ((lt_add_of_pos_right _ zero_lt_one).trans_le hr)⟩
  exact congrArg Subtype.val (scalarIntervalExit_eq_horizon hT (ε n) (L n) X hInside)

end DufetelleMath.MathematicalFinance

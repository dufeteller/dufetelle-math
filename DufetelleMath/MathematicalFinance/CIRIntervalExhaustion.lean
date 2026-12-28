/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarIntervalExit
import DufetelleMath.MathematicalFinance.CIRStoppedCompactLyapunovExit

/-! Compact stopping intervals exhaust the positive factor domain. -/

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

open LSV

/-- A continuous path with a positive entrance which reaches a nonpositive
value first exits every sufficiently large localization through its lower endpoint. -/
theorem cirEventually_lower_intervalExit_of_hits_nonpositive
    {T : ℝ} (hT : 0 ≤ T) (X : C(Icc (0 : ℝ) T,ℝ))
    (hX : 0 < X ⟨0,le_rfl,hT⟩) (ε L : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (hHit : ∃ t, X t ≤ 0) :
    ∀ᶠ n in atTop, X ⟨0,le_rfl,hT⟩ ∈ Icc (ε n) (L n) ∧
      X (scalarIntervalExit hT (ε n) (L n) X) = ε n := by
  obtain ⟨s,hs⟩ := hHit
  have hLower : ∀ᶠ n in atTop, ε n < X ⟨0,le_rfl,hT⟩ :=
    hε₀.eventually (gt_mem_nhds hX)
  have hUpper : ∀ᶠ n in atTop, ‖X‖+1 ≤ L n := tendsto_atTop.1 hL _
  filter_upwards [hLower,hUpper] with n hl hr
  let τ := scalarIntervalExit hT (ε n) (L n) X
  have hUpperStrict (t : Icc (0 : ℝ) T) : X t < L n :=
    ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm X t)).trans_lt
      ((lt_add_of_pos_right _ zero_lt_one).trans_le hr)
  have hInitial : X ⟨0,le_rfl,hT⟩ ∈ Icc (ε n) (L n) :=
    ⟨hl.le,(hUpperStrict _).le⟩
  obtain ⟨hRange,hExit,_⟩ := scalarIntervalExit_path hT (ε n) (L n) X hInitial
  have hEarly : τ.val < T := by
    refine lt_of_le_of_ne τ.prop.2 ?_
    intro hτ
    have hLe : s ≤ τ := by
      change s.val ≤ τ.val
      rw [hτ]
      exact s.prop.2
    have hMin : min s τ = s := min_eq_left hLe
    have hS : ε n ≤ X (min s τ) := (hRange s).1
    rw [hMin] at hS
    exact (not_le_of_gt (hε n)) (hS.trans hs)
  exact ⟨hInitial,(hExit hEarly).resolve_right (hUpperStrict τ).ne⟩

/-- The order of the exhaustion may depend on the path. Decompose the event into
a countable union of events with a common starting index. -/
theorem cirBoundary_no_lower_exit_of_pathwise_compact_tests
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y F : ℕ → Ω → ℝ) (ε : ℕ → ℝ) {p C : ℝ} (hp : 0 < p)
    (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0))
    (hPos : ∀ n, 0 ≤ᵐ[μ] F n) (hI : ∀ n, Integrable (F n) μ)
    (hC : ∀ n, (∫ x, F n x ∂μ) ≤ C)
    (hYM : ∀ n, Measurable (Y n)) (hFM : ∀ n, Measurable (F n)) (E : Set Ω)
    (hExit : ∀ x ∈ E, ∀ᶠ n in atTop, 0 < Y n x ∧ Y n x ≤ ε n ∧ F n x = (Y n x)^(-p)) :
    μ E = 0 := by
  let G (n : ℕ) : Set Ω := {x | 0 < Y n x ∧ Y n x ≤ ε n ∧ F n x = (Y n x)^(-p)}
  let K (m : ℕ) : Set Ω := ⋂ n : {n : ℕ // m ≤ n}, G n.val
  have hG (n : ℕ) : MeasurableSet (G n) :=
    (measurableSet_lt measurable_const (hYM n)).inter
      ((measurableSet_le (hYM n) measurable_const).inter
        (measurableSet_eq_fun (hFM n) ((hYM n).pow_const _)))
  have hK (m : ℕ) : μ (K m) = 0 := by
    apply cirBoundary_no_lower_exit_of_compact_tests μ Y F ε hp hε hLim hPos hI hC (K m)
    filter_upwards [eventually_ge_atTop m] with n hn
    have hm : MeasurableSet (K m) := MeasurableSet.iInter fun i => hG i.val
    exact (ae_restrict_mem hm).mono fun x hx => (mem_iInter.mp hx) ⟨n,hn⟩
  have hSub : E ⊆ ⋃ m, K m := by
    intro x hx
    obtain ⟨m,hm⟩ := eventually_atTop.1 (hExit x hx)
    exact mem_iUnion.mpr ⟨m,mem_iInter.mpr fun n => hm n.val n.prop⟩
  exact le_antisymm ((measure_mono hSub).trans ((measure_iUnion_le K).trans_eq (by simp [hK]))) bot_le

end DufetelleMath.MathematicalFinance

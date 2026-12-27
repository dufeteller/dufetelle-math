/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.TorusData
import Mathlib.Topology.UnitInterval

/-! A stationary positive torus density provides the conditional weight of the tangent. -/

open Set LSV

namespace DufetelleMath.MathematicalFinance

private abbrev Time (T : ℝ) := ↥(Icc 0 T)

/-- The conditional density of a stationary positive unit-periodic density
has a uniform positive lower bound and time derivative identically zero. -/
theorem exists_periodicStationaryConditionalDensity
    {T : ℝ} (hT : 0 ≤ T) (d : Time T → TorusLSVData)
    (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hstat : ∀ (t : Time T) (z : ℝ × ℝ), (d t).p z = (d ⟨0,left_mem_Icc.mpr hT⟩).p z) :
    ∃ (π : ℝ → ℝ × ℝ → ℝ) (π₀ : ℝ), 0 < π₀ ∧
      (∀ (t : Time T) z, π t.val z = (d t).p z / (d t).q z.1) ∧
      (∀ t z, π₀ ≤ π t z) ∧ (∀ t z, HasDerivAt (fun r => π r z) 0 t) := by
  let t₀ : Time T := ⟨0,left_mem_Icc.mpr hT⟩
  let p₀ := d t₀
  let π (z : ℝ × ℝ) := p₀.p z / p₀.q z.1
  have hpos (z : ℝ × ℝ) : 0 < π z := div_pos (p₀.pp z) (p₀.q_pos z.1)
  have hcont : Continuous π := p₀.sp.continuous.div (p₀.smooth_q.continuous.comp continuous_fst)
    (fun z => (p₀.q_pos z.1).ne')
  have hper : PeriodicXY π 1 1 := by
    have H := p₀.per_p.div (periodic_liftX _ _ _ p₀.per_q)
    simpa only [π, p₀, liftX, hx t₀, hy t₀] using H
  let S : Set (ℝ × ℝ) := Icc (0,0) (1,1)
  obtain ⟨y,_,hymin⟩ := (isCompact_Icc (α := ℝ × ℝ)).exists_isMinOn
    (show S.Nonempty from ⟨(0,0), by simp [S, Set.mem_Icc]⟩) hcont.continuousOn
  refine ⟨fun _ => π, π y, hpos y, ?_, ?_, fun _ _ => hasDerivAt_const _ _⟩
  · intro t z
    have hq : (d t).q = p₀.q := by
      change marginal (d t).Ly (d t).p = marginal p₀.Ly p₀.p
      rw [hy t, show p₀.Ly = 1 from hy t₀, funext (hstat t)]
    exact congrArg₂ (· / ·) (hstat t z).symm (congrFun hq z.1).symm
  · intro _ z
    let w := (Int.fract z.1, Int.fract z.2)
    have hw : w ∈ S := by
      exact ⟨⟨(unitInterval.fract_mem z.1).1, (unitInterval.fract_mem z.2).1⟩,
        ⟨(unitInterval.fract_mem z.1).2, (unitInterval.fract_mem z.2).2⟩⟩
    have h₁ : π (Int.fract z.1, Int.fract z.2) = π (z.1, Int.fract z.2) := by
      simpa only [Int.fract, mul_one] using (hper.1 (Int.fract z.2)).sub_int_mul_eq (x := z.1) ⌊z.1⌋
    have h₂ : π (z.1, Int.fract z.2) = π z := by
      simpa only [Int.fract, mul_one] using (hper.2 z.1).sub_int_mul_eq (x := z.2) ⌊z.2⌋
    exact (hymin hw).trans_eq (h₁.trans h₂)

end DufetelleMath.MathematicalFinance

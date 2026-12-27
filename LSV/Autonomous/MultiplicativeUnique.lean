/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.Multiplicative
import LSV.Autonomous.FactorComparison

/-!
# Pathwise uniqueness for the mean-reverting multiplicative factor
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
open Corollaries Corollaries.Powers
namespace Multiplicative
variable (H : Multiplicative) {m y : ℝ}

theorem unique : FactorUnique H.model := by
  apply factorUnique_of_diagonal_bounds
  intro R hR
  let L := H.κ+2*H.σ
  let A := H.κ*(H.θ+R)+H.σ*R
  have hk := H.hk
  have ht := H.ht
  have hs := H.hs
  refine ⟨A,fun _ => L,fun _ => 0,by unfold A; positivity,memLp_const _,
    integrableOn_const (by simp),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  let r := H.ρ (t,0)
  have hr : |r| ≤ 1 := (H.corr t ⟨ht'.1.le,ht'.2⟩ 0).trans H.gap.le
  have hr' : r^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hc : 0 ≤ 1-r^2 := sub_nonneg.mpr hr'
  have hu : |sqrt (1-r^2)| ≤ 1 := by
    rw [abs_of_nonneg (sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨one_pos.le,by linarith [sq_nonneg r]⟩
  have he (z : ℝ × ℝ) : H.model.factorRho (t,z) = r := by
    unfold Model.factorRho Model.anchored
    split <;> rfl
  have hbd (z : ℝ × ℝ) (hz : ‖z‖ ≤ R) : H.model.factorRow.BoundedAt A t z := by
    have hz' : |z.2| ≤ R := (show |z.2| ≤ ‖z‖ from le_max_right _ _).trans hz
    have hp : |H.σ*z.2| ≤ H.σ*R := by
      rw [abs_mul,abs_of_pos hs]; gcongr
    have hq : |H.κ*(H.θ-z.2)| ≤ H.κ*(H.θ+R) := by
      rw [abs_mul,abs_of_pos hk]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (add_le_add (abs_of_pos ht).le hz')) hk.le
    change |H.κ*(H.θ-z.2)| ≤ A ∧ |H.σ*z.2*H.model.factorRho (t,z)| ≤ A ∧
      |H.σ*z.2*sqrt (1-H.model.factorRho (t,z)^2)| ≤ A
    rw [he,abs_mul (H.σ*z.2),abs_mul (H.σ*z.2)]
    have hh : |H.σ*z.2| ≤ A := hp.trans (le_add_of_nonneg_left (by positivity))
    exact ⟨hq.trans (le_add_of_nonneg_right (by positivity)),
      (mul_le_of_le_one_right (abs_nonneg _) hr).trans hh,
      (mul_le_of_le_one_right (abs_nonneg _) hu).trans hh⟩
  refine ⟨by unfold L; positivity,le_rfl,fun z hz => ⟨hbd z hz,hbd z hz⟩,?_⟩
  intro z w _ _
  have hn : |z.2-w.2| ≤ ‖z-w‖ := le_max_right _ _
  have hd : H.model.factorRow.drift (t,z)-H.model.factorRow.drift (t,w) = -H.κ*(z.2-w.2) := by
    change H.κ*(H.θ-z.2)-H.κ*(H.θ-w.2) = _
    ring
  have hf : H.model.factorRow.diffusion₁ (t,z) - H.model.factorRow.diffusion₁ (t,w) =
      H.σ*(z.2-w.2)*r := by
    change H.σ*z.2*H.model.factorRho (t,z)-H.σ*w.2*H.model.factorRho (t,w) = _
    rw [he,he]; ring
  have hg : H.model.factorRow.diffusion₂ (t,z) - H.model.factorRow.diffusion₂ (t,w) =
      H.σ*(z.2-w.2)*sqrt (1-r^2) := by
    change H.σ*z.2*sqrt (1-H.model.factorRho (t,z)^2)-H.σ*w.2*sqrt (1-H.model.factorRho (t,w)^2) = _
    rw [he,he]; ring
  rw [hd,hf,hg]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul,abs_neg,abs_of_pos hk]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) hn (abs_nonneg _) (by unfold L; positivity)
  · rw [mul_pow (H.σ*(z.2-w.2)) (sqrt _),sq_sqrt hc]
    have hn' := pow_le_pow_left₀ (abs_nonneg _) hn 2
    rw [sq_abs] at hn'
    have hL : 2*H.σ^2 ≤ L^2 := by unfold L; nlinarith
    linarith only [mul_le_mul hL hn' (sq_nonneg _) (sq_nonneg L)]
  · linarith only [mul_nonneg hk.le (sq_nonneg (z.2-w.2))]

theorem autonomous (hr : ∀ t ∈ Icc 0 H.T, ∀ x, H.ρ (t,x) = H.ρ (t,0)) : Autonomous H.model :=
  fun _ ht _ _ _ => ⟨rfl,rfl,hr _ ht _⟩

end Multiplicative

end
end LSV.Interval

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalCost

/-!
# Control a negative moment and the Fisher energies on every positive time strip
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

theorem Slice.moment_nonneg (S : Slice) (p : ℝ) : 0 ≤ S.moment p := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_nonneg (rpow_nonneg (le_of_lt hy) p) (S.u_pos hy).le

theorem Stage.inverse_bound {ι : Type} [Fintype ι] (A : Stage ι) (w : Inputs ι)
    (B : Barrier A.P A.U) (hp : B.Polynomial) (hw : A.U.mode = .plain)
    {α : ℝ} (hα : 0 < α) (ha : α < min A.P.ν (1/2)) :
    (A.P.ν-α)*(A.slice w).moment (-α) ≤ 1+A.M w+A.I w B := by
  have hh := (le_div_iff₀' (sub_pos.mpr (lt_min_iff.mp ha).1)).mp
    (A.fractional_moment w B hp hw hα ha)
  have hi := A.I_nonneg w B
  have hm := A.M_pos w
  refine hh.trans (le_of_sq_le_sq ?_ (by positivity))
  rw [A.scale_sq w B]
  nlinarith [sq_nonneg (1+A.M w-A.I w B)]

variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}
namespace Sequence
variable (F : Sequence D P μ φ)

def strength (τ : ℝ) := min 1 (P.ν-F.α)*min 1 (τ^F.m)

theorem strength_bounds {τ : ℝ} (hτ : 0 < τ) (t : D.Time) (ht : τ ≤ t.val) :
    0 < F.strength τ ∧ F.strength τ ≤ 1 ∧ F.strength τ ≤ t.val^F.m := by
  have hh := sub_pos.mpr F.shape
  have h₁ := lt_min one_pos hh
  have h₂ := lt_min one_pos (pow_pos hτ F.m)
  have hh' := mul_le_of_le_one_left h₂.le (min_le_left (1:ℝ) (P.ν-F.α))
  exact ⟨mul_pos h₁ h₂,hh'.trans (min_le_left _ _),
    hh'.trans ((min_le_right _ _).trans (pow_le_pow_left₀ hτ.le ht _))⟩

def inverse (n : ℕ) (t : D.Time) (x : ℝ) :=
  ((F.A n).slice (F.input n t x)).moment (-F.α)

def fisher (n : ℕ) (t : D.Time) (x : ℝ) :=
  (F.A n).plainFisher F.B (F.input n t x)

theorem inverse_control (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (t : D.Time) (ht : τ ≤ t.val) (x : ℝ) :
    F.strength τ*F.inverse n t x ≤ 1+(F.A n).M (F.input n t x) + F.sectionCost n t x := by
  let A := F.A n
  let w := F.input n t x
  let S := A.slice w
  have hm := A.M_pos w
  have hp := S.moment_nonneg (-F.α)
  cases hw : F.U.mode
  · have hh := mul_le_of_le_one_left hp (F.strength_bounds hτ t ht).2.1
    refine hh.trans (le_add_of_nonneg_of_le (add_nonneg zero_le_one hm.le) ?_)
    have hi := S.radial F.shape (F.weighted hw).2
    have hu : S.moment (-F.α) ≤ S.total F.α F.b := by
      rw [hi.2]
      linarith only [S.moment_nonneg F.b]
    unfold sectionCost
    rw [hw]
    exact hu.trans (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg t.2.1.le F.m) (A.dissipation_nonneg w F.B)))
  · have hx := A.inverse_bound w F.B F.polynomial hw F.positive (lt_min F.shape (F.plain hw))
    let l := min 1 (τ^F.m)
    have hl : 0 < l := lt_min one_pos (pow_pos hτ F.m)
    have h₁ : F.strength τ ≤ l*(A.P.ν-F.α) :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hl.le).trans_eq (mul_comm _ _)
    have h₂ := mul_le_of_le_one_left (add_nonneg zero_le_one hm.le) (min_le_left (1:ℝ) (τ^F.m))
    have h₃ : l*A.I w F.B ≤ F.sectionCost n t x :=
      (mul_le_mul ((min_le_right _ _).trans (pow_le_pow_left₀ hτ.le ht _))
        (le_add_of_nonneg_left (A.X_nonneg w)) (A.I_nonneg w F.B)
        (pow_nonneg t.2.1.le F.m)).trans (F.controls_Fisher n t x)
    change F.strength τ*S.moment (-F.α) ≤ 1+A.M w+F.sectionCost n t x
    change l*(1+A.M w) ≤ _ at h₂
    dsimp only [S] at *
    linarith only [mul_le_mul_of_nonneg_right h₁ hp,mul_le_mul_of_nonneg_left hx hl.le,h₂,h₃]

end Sequence

end
end LSV.Calibration.CIR

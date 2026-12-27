/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Criterion
import LSV.Calibration.CIR.SlopeDecay

/-!
# Bounds for the two price prefactors on compact strips
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}

open Physical
variable {z : ℝ × ℝ}

variable {L} {S : Strip D} {a : ℝ → ℝ} {t x u : ℝ}

variable {c : Convention D} {K : ℝ≥0} {W : ℝ × ℝ → ℝ} {B : ℝ}


def localRho (c : Convention D) : ℝ × ℝ → ℝ := match c with
  | .price _ => fun _ => 0
  | .factor => D.ρ

def auxRow (c : Convention D) (z : ℝ × ℝ) :=
  factorFirstPricePrefactor z.2 (D.a z) 1 (localRho c z)

theorem row_norm (c : Convention D) (z : ℝ × ℝ) :
    ‖prefactor c z‖ = ‖auxRow c z‖ := by
  cases c
  · simp [prefactor,Convention.e,auxRow,localRho,factorFirstPricePrefactor,
      factorFirstCorrelation,Prod.norm_def,max_comm]
  rfl

theorem row_distance (c : Convention D) (z w : ℝ × ℝ) :
    ‖prefactor c z - prefactor c w‖ = ‖auxRow c z - auxRow c w‖ := by
  cases c
  · simp [prefactor,Convention.e,auxRow,localRho,factorFirstPricePrefactor,
      factorFirstCorrelation,Prod.norm_def]
  rfl

theorem sq_bound {v : ℝ × ℝ} (h : ‖v‖ ≤ B) : Strip.sq v ≤ 2*B^2 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at h
  unfold Strip.sq
  have ha := sq_le_sq' (abs_le.mp h.1).1 (abs_le.mp h.1).2
  have hb := sq_le_sq' (abs_le.mp h.2).1 (abs_le.mp h.2).2
  linarith

structure BoundedRow (c : Convention D) (S : Strip D) (B : ℝ) : Prop where
  positive : 0 ≤ B
  range : ∀ z ∈ S.box, Strip.sq (prefactor c z) ≤ B
  lip : ∀ t x u, (t,x) ∈ S.box → (t,u) ∈ S.box →
    Strip.sq (prefactor c (t,x)-prefactor c (t,u)) ≤ B*|x-u|^2

theorem bounded_row (hr : D.Spatial K) (c : Convention D) (S : Strip D) :
    ∃ B, BoundedRow c S B := by
  have hp := (abs_nonneg _).trans (D.bound 0 ⟨le_rfl,D.pos.le⟩ 0)
  obtain ⟨C,A,hc,ha,h⟩ := factorFirstPricePrefactor_bounds (R := S.K)
    (M := D.H.hi) D.H.positive zero_le_one D.H.K.coe_nonneg (le_refl 0) K.coe_nonneg hp D.strict
  have aux (t x u : ℝ) (hx : (t,x) ∈ S.box) (hu : (t,u) ∈ S.box) := by
    have ht : t ∈ Icc 0 D.T := Ioc_subset_Icc_self (S.date hx)
    have h₁ (x : ℝ) : |localRho c (t,x)| ≤ D.cap := by
      cases c
      · simpa [localRho] using hp
      exact D.bound t ht x
    have h₂ : |localRho c (t,x)-localRho c (t,u)| ≤ K * |x-u| := by
      cases c
      · simp only [localRho,sub_self,abs_zero]; positivity
      simpa only [Real.dist_eq,localRho] using (hr t ht).dist_le_mul x u
    exact h hx.2 hu.2 (D.H.bounds t ht x) (D.H.bounds t ht u)
      (u := 1) (v := 1) (by norm_num) (by norm_num) (h₁ x) (h₁ u)
      (by simpa only [Real.dist_eq] using (D.H.lip t ht).dist_le_mul x u) (by simp) h₂
  refine ⟨2*C^2+2*A^2,?_⟩
  constructor
  · positivity
  · rintro ⟨t,x⟩ hx
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact sq_bound ((row_norm _ _).trans_le (aux t x x hx hx).1)
  · intro t x u hx hu
    have hb := sq_bound ((row_distance c (t,x) (t,u)).trans_le
      (aux t x u hx hu).2.2)
    nlinarith only [hb,sq_nonneg (C*|x-u|)]
end Limit

end Sequence

end
end LSV.Calibration.CIR

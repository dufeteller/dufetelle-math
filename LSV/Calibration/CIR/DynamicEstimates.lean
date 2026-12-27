/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicSource

/-!
# Uniform localized estimates for all bin indices and all target regularizations
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
theorem Dynamic.Tuning.gt_one {p w ξ : ℝ} (s : Dynamic.Tuning p w ξ) : 1 < p := by
  have hb : s.b < 1/2 := by linarith [s.room,one_div_pos.mpr s.P_pos]
  by_contra! h
  nlinarith [s.positive,s.small.1,s.moment,s.threshold]

namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

variable (i : ℕ) {j : ℕ}


open Dynamic.Tuning (Localized)
variable (s : Dynamic.Tuning p 1 (decay P)) {B H : ℝ}

theorem larger {A T y : ℝ} {D f u v : Field} {μ : Measure (ℝ × ℝ)}
    (h : Localized p (A*y) T D f u v μ) (ha : A ≤ B) (hy : 0 ≤ y) :
    Localized p (B*y) T D f u v μ := by
  filter_upwards [h] with z hz
  obtain ⟨hl,hu,hd,hv⟩ := hz
  exact ⟨hl,hu,hd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hy)
      (abs_nonneg _)) hu.1),hv⟩

def Expenses (P : Parameters) (T u p K H : ℝ) (m : ℕ) : Finset ℝ :=
  {1, mass T m+2+H, boundaryCost P T m, (3*C P.ν)^p*K, lag P, currentCost P u,
    4*rateCost P u*(mass T m+2+H)}

def Local {w : ℝ} (s : Dynamic.Tuning p w (decay P)) (B : ℝ) :=
  s.Estimates U.law B (Λ n) U.N (radius n) (radius i)⁻¹ (U.jump n i)
    (U.flowDelta n i) (U.sourceDelta n i) U.scale (U.ω n) (U.inverseCost p)

theorem estimates (hm : P.ν ≤ m) (hH : 0 < H) (hw : Budget U.law U.burden (H*U.N^(1/p)))
    (h : U.InverseMoment p K) (hb : ∀ a ∈ Expenses P D.T D.H.hi p K H m, a ≤ B) :
    U.Local n i s B := by
  have hp := s.index rfl
  have hp' := (zero_lt_one.trans hp).le
  have hn := zero_le_one.trans U.one_le
  have hl := zero_le_one.trans (Λ_one n)
  have hr := radius_pos n
  have hi := inv_pos.mpr (radius_pos i)
  have he := U.scale_budget hp hH hw
  have hu := U.boundary_budget n hm
  have hv := U.inverse_budget h
  have ht := U.estimate_thirteen n i (U.total_budget hp hH hw)
  refine ⟨⟨he.integrable,he.upper.trans (mul_le_mul_of_nonneg_right (hb _ (by simp [Expenses])) hn)⟩,
    ⟨hu.integrable,hu.upper.trans (mul_le_mul_of_nonneg_right (hb _ (by simp [Expenses])) (by positivity))⟩,
    ⟨hv.integrable,hv.upper.trans (mul_le_mul_of_nonneg_right (hb _ (by simp [Expenses])) hn)⟩,
    larger (U.estimate_eleven n i hp') (mul_le_mul_of_nonneg_right (hb _ (by simp [Expenses])) hl)
      (sqrt_nonneg _),
    larger (U.estimate_twelve n i hp') (mul_le_mul_of_nonneg_right (hb _ (by simp [Expenses])) hl)
      (by positivity),⟨ht.integrable,ht.upper.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hb _ (by simp [Expenses])) hl) (sqrt_nonneg _)) hn

theorem uniform_estimates (D : Market) (K : ℝ) (hm : P.ν ≤ m) (hs : s.P ≤ m)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) :
    ∃ B > (0:ℝ), ∀ B' ≥ B, ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ U : Construction (D.withTarget A) P μ m, U.InverseMoment p K →
        ∀ n i, U.Local n i s B' := by
  obtain ⟨H,hH,h⟩ := uniform_burden s D P K hs hi
  let E := Expenses P D.T D.H.hi p K H m
  have h₁ : 1 ∈ E := by simp [E,Expenses]
  let B := E.max' ⟨1,h₁⟩
  refine ⟨B,zero_lt_one.trans_le (Finset.le_max' E 1 h₁),?_⟩
  intro B' hb a A ha V hv n i
  apply V.estimates n i s hm hH (h A ha V hv) hv
  intro x hx
  change x ∈ Expenses P D.T A.hi p K H m at hx
  rw [ha.2.1] at hx
  exact (Finset.le_max' E _ hx).trans hb

end Quadratic.Construction
end
end LSV.Calibration.CIR

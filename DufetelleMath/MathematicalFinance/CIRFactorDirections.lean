/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerVerticalCurrent
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Bounded directions for the two factor perturbations in the vertical current. -/

open Filter Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "Jet[" t "]" => lp (fun _ : Fin 3 × Icc (0 : ℝ) t × ℝ => ℝ) ⊤

private theorem factorDirection_differentiableAt {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ f y :=
  ((hf y hy).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)

/-- The three coordinates are the volatility perturbation, the drift
perturbation, and the Euler derivative of the volatility perturbation.
The zero extension fixes the representative outside the physical half-line. -/
noncomputable def cirFactorDirections (T : ℝ) : Submodule ℝ (Jet[T]) where
  carrier := {p |
    (∀ t, ContDiffOn ℝ ∞ (fun y => p (0,t,y)) (Ioi 0)) ∧
    (∀ t, ContDiffOn ℝ ∞ (fun y => p (1,t,y)) (Ioi 0)) ∧
    (∀ i y, Continuous fun t => p (i,t,y)) ∧
    (∀ t y, 0 < y → p (2,t,y) = y * deriv (fun z => p (0,t,z)) y) ∧
    (∀ i t y, y ≤ 0 → p (i,t,y) = 0)}
  zero_mem' := by
    refine ⟨fun _ => contDiffOn_const,fun _ => contDiffOn_const,fun _ _ => continuous_const,
      fun t y _ => ?_,fun _ _ _ _ => rfl⟩
    change (0 : ℝ) = y * deriv (fun _ => (0 : ℝ)) y
    rw [deriv_const,mul_zero]
  add_mem' := by
    intro p q hp hq
    refine ⟨fun t => (hp.1 t).add (hq.1 t),fun t => (hp.2.1 t).add (hq.2.1 t),
      fun i y => (hp.2.2.1 i y).add (hq.2.2.1 i y),?_,fun i t y hy =>
        (congrArg₂ (· + ·) (hp.2.2.2.2 i t y hy) (hq.2.2.2.2 i t y hy)).trans (add_zero _)⟩
    intro t y hy
    change p (2,t,y) + q (2,t,y) = y * deriv (fun z => p (0,t,z) + q (0,t,z)) y
    rw [deriv_fun_add (factorDirection_differentiableAt (hp.1 t) hy)
      (factorDirection_differentiableAt (hq.1 t) hy),mul_add,hp.2.2.2.1 t y hy,hq.2.2.2.1 t y hy]
  smul_mem' := by
    intro a p hp
    refine ⟨fun t => contDiffOn_const.mul (hp.1 t),fun t => contDiffOn_const.mul (hp.2.1 t),
      fun i y => continuous_const.mul (hp.2.2.1 i y),?_,fun i t y hy =>
        (congrArg (a * ·) (hp.2.2.2.2 i t y hy)).trans (mul_zero a)⟩
    intro t y hy
    change a * p (2,t,y) = y * deriv (fun z => a * p (0,t,z)) y
    rw [deriv_const_mul a (factorDirection_differentiableAt (hp.1 t) hy),
      hp.2.2.2.1 t y hy,mul_left_comm]

local notation "V" => cirFactorDirections T

/-- Relative perturbation of factor volatility. -/
noncomputable def cirFactorDirectionE (p : V) (t : Θ) (y : ℝ) := p.val (0,t,y)

/-- Perturbation of factor drift. -/
noncomputable def cirFactorDirectionB (p : V) (t : Θ) (y : ℝ) := p.val (1,t,y)

/-- Euler derivative of the relative volatility perturbation. -/
noncomputable def cirFactorDirectionD (p : V) (t : Θ) (y : ℝ) := p.val (2,t,y)

theorem cirFactorDirectionE_linear (t : Θ) (y : ℝ) :
    IsLinearMap ℝ (fun p : V => cirFactorDirectionE p t y) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem cirFactorDirectionB_linear (t : Θ) (y : ℝ) :
    IsLinearMap ℝ (fun p : V => cirFactorDirectionB p t y) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem cirFactorDirectionD_linear (t : Θ) (y : ℝ) :
    IsLinearMap ℝ (fun p : V => cirFactorDirectionD p t y) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem cirFactorDirectionD_eq (p : V) (t : Θ) (y : ℝ) :
    cirFactorDirectionD p t y = y * deriv (cirFactorDirectionE p t) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have he : cirFactorDirectionE p t =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      exact p.property.2.2.2.2 0 t z (le_of_lt hz)
    rw [he.deriv_eq,deriv_const,mul_zero]
    exact p.property.2.2.2.2 2 t y hy.le
  · rw [zero_mul]
    exact p.property.2.2.2.2 2 t 0 le_rfl
  · exact p.property.2.2.2.1 t y hy

/-- One norm controls both coefficient profiles and the weighted derivative,
with time continuity tested separately at each positive factor level. -/
theorem cirFactorDirections_spec (p : V) :
    IsCIRFactorCoefficient (cirFactorDirectionE p) ‖p‖ ∧
    IsCIRFactorCoefficient (cirFactorDirectionB p) ‖p‖ ∧
    (∀ t y, 0 < y → ‖y*deriv (cirFactorDirectionE p t) y‖ ≤ ‖p‖) ∧
    (∀ y, 0 < y → Continuous (fun t => y*deriv (cirFactorDirectionE p t) y)) ∧
    ∀ t y, cirFactorDirectionD p t y = y*deriv (cirFactorDirectionE p t) y := by
  have hb (i : Fin 3) (t : Θ) (y : ℝ) : ‖p.val (i,t,y)‖ ≤ ‖p‖ :=
    lp.norm_apply_le_norm (by simp) p.val _
  exact ⟨⟨p.property.1,norm_nonneg p,fun t y _ => hb 0 t y,fun y _ => p.property.2.2.1 0 y⟩,
    ⟨p.property.2.1,norm_nonneg p,fun t y _ => hb 1 t y,fun y _ => p.property.2.2.1 1 y⟩,
    fun t y _ => (congrArg norm (cirFactorDirectionD_eq p t y).symm).le.trans (hb 2 t y),
    fun y _ => (p.property.2.2.1 2 y).congr fun t => cirFactorDirectionD_eq p t y,
    cirFactorDirectionD_eq p⟩

/-- Every admissible pair has a representative in the direction space with
the same bound. Values of the original profiles at nonpositive levels are free. -/
theorem exists_cirFactorDirection {e b : Θ → ℝ → ℝ} {ε : ℝ}
    (he : IsCIRFactorCoefficient e ε) (hb : IsCIRFactorCoefficient b ε)
    (hd : ∀ t y, 0 < y → ‖y*deriv (e t) y‖ ≤ ε)
    (hc : ∀ y, 0 < y → Continuous (fun t => y*deriv (e t) y)) :
    ∃ p : cirFactorDirections T, ‖p‖ ≤ ε ∧ ∀ t y, 0 < y →
      cirFactorDirectionE p t y = e t y ∧ cirFactorDirectionB p t y = b t y ∧
      cirFactorDirectionD p t y = y * deriv (e t) y := by
  let w : Fin 3 → Θ → ℝ → ℝ := ![e,b,fun t y => y * deriv (e t) y]
  have hw (i : Fin 3) (t : Θ) (y : ℝ) (hy : 0 < y) : ‖w i t y‖ ≤ ε := by
    fin_cases i
    · exact he.bound t y hy
    · exact hb.bound t y hy
    · exact hd t y hy
  have ht (i : Fin 3) (y : ℝ) (hy : 0 < y) : Continuous fun t => w i t y := by
    fin_cases i
    · exact he.time y hy
    · exact hb.time y hy
    · exact hc y hy
  let f (i : Fin 3 × Θ × ℝ) := (Ioi 0).indicator (w i.1 i.2.1) i.2.2
  have hf (i) : ‖f i‖ ≤ ε := by
    by_cases hy : i.2.2 ∈ Ioi (0 : ℝ)
    · exact (congrArg norm (indicator_of_mem hy _)).le.trans (hw _ _ _ hy)
    · exact (congrArg norm (indicator_of_notMem hy _)).le.trans (norm_zero.le.trans he.nonneg)
  let a : Jet[T] := ⟨f,memℓp_infty ⟨ε,by rintro _ ⟨i,rfl⟩; exact hf i⟩⟩
  have ha (i : Fin 3) (t : Θ) (y : ℝ) (hy : 0 < y) :
      a (i,t,y) = w i t y := indicator_of_mem (show y ∈ Ioi 0 from hy) _
  have hz (i : Fin 3) (t : Θ) (y : ℝ) (hy : y ≤ 0) : a (i,t,y) = 0 :=
    indicator_of_notMem (show y ∉ Ioi 0 from not_lt.mpr hy) _
  have hm : a ∈ cirFactorDirections T := by
    refine ⟨fun t => (he.smooth t).congr (ha 0 t),fun t => (hb.smooth t).congr (ha 1 t),?_,?_,hz⟩
    · intro i y
      rcases lt_or_ge 0 y with hy | hy
      · exact (ht i y hy).congr fun t => (ha i t y hy).symm
      · exact (continuous_const (y := 0)).congr fun t => (hz i t y hy).symm
    · intro t y hy
      have hnear : (fun z => a (0,t,z)) =ᶠ[𝓝 y] e t := by
        filter_upwards [Ioi_mem_nhds hy] with z h
        exact ha 0 t z h
      rw [hnear.deriv_eq]
      exact ha 2 t y hy
  exact ⟨⟨a,hm⟩,lp.norm_le_of_forall_le (f := a) he.nonneg hf,
    fun t y hy => ⟨ha 0 t y hy,ha 1 t y hy,ha 2 t y hy⟩⟩

end DufetelleMath.MathematicalFinance

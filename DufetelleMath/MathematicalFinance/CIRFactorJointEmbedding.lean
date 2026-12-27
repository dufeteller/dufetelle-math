/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointDirectionProduct
import DufetelleMath.MathematicalFinance.CIRFactorDirections

/-! Factor-only volatility profiles and the unit of the joint variance directions. -/

open Set
open scoped ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} {s : ℕ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Pos" => {z : State | 0 < z.2}
local notation "D" => (cirJointVarianceDirections T s : Type)
local notation "V" => (cirFactorDirections T : Type)

private theorem exists_jointFactorProfile (s : ℕ) {e : Θ → ℝ → ℝ} {C : ℝ}
    (he : IsCIRFactorCoefficient (T := T) e C) :
    ∃ b : cirJointVarianceDirections T s, ‖b‖ ≤ C ∧
      ∀ t x y, 0 < y → cirJointVarianceValue b t (x,y) = e t y := by
  let f (t : Θ) (z : State) := e t z.2
  have hs (t) : ContDiffOn ℝ ∞ (f t) Pos :=
    (he.smooth t).comp contDiff_snd.contDiffOn (fun _ hz => hz)
  refine exists_cirJointVarianceDirection s f hs he.nonneg ?_ ?_
  · intro k _ t x y hy
    change ‖iteratedDeriv k (fun _ : ℝ => e t y) x‖ ≤ C
    rw [iteratedDeriv_const]
    split
    · exact he.bound t y hy
    · exact norm_zero.le.trans he.nonneg
  · intro k _ x y hy
    change Continuous (fun t => iteratedDeriv k (fun _ : ℝ => e t y) x)
    by_cases hk : k = 0
    · simp only [iteratedDeriv_const, ite_eq_left hk]
      exact he.time y hy
    · simp only [iteratedDeriv_const, ite_eq_right hk]
      exact continuous_const

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

section

variable (T s)

private theorem exists_factorJointEmbedding :
    ∃ L : V →L[ℝ] D, ‖L‖ ≤ 1 ∧ ∀ p t z,
      cirJointVarianceValue (L p) t z = cirFactorDirectionE p t z.2 := by
  have h := exists_continuousLinearMap_of_observations
    (X := V) (Y := D) (ι := Θ × State) (W := fun _ => ℝ)
    (fun i b => cirJointVarianceValue b i.1 i.2)
    (fun i => cirJointVarianceValue_linear i.1 i.2)
    (fun p q he => cirJointVarianceValue_ext p q (fun t z => he (t,z)))
    (fun i p => cirFactorDirectionE p i.1 i.2.2)
    (fun i => cirFactorDirectionE_linear i.1 i.2.2) zero_le_one
  have h' := h (by
    intro p
    obtain ⟨b,hb,hv⟩ := exists_jointFactorProfile s (cirFactorDirections_spec p).1
    refine ⟨b,hb.trans_eq (one_mul _).symm,?_⟩
    rintro ⟨t,z⟩
    rcases lt_or_ge 0 z.2 with hy | hy
    · exact hv t z.1 z.2 hy
    · exact (b.property.2.2.2 0 t z hy).trans (p.property.2.2.2.2 0 t z.2 hy).symm)
  obtain ⟨L,hL,hv⟩ := h'
  exact ⟨L,hL,fun p t z => hv p (t,z)⟩

/-- View the factor volatility direction as a price-independent joint direction. -/
noncomputable def cirFactorJointEmbedding : V →L[ℝ] D :=
  (exists_factorJointEmbedding T s).choose

theorem norm_cirFactorJointEmbedding_le : ‖cirFactorJointEmbedding T s‖ ≤ 1 :=
  (exists_factorJointEmbedding T s).choose_spec.1

private theorem exists_jointOne :
    ∃ b : D, ‖b‖ ≤ 1 ∧ ∀ t x y, 0 < y → cirJointVarianceValue b t (x,y) = 1 :=
  exists_jointFactorProfile s (e := fun _ _ => 1)
    ⟨fun _ => contDiffOn_const, zero_le_one, fun _ _ _ => norm_one.le,
      fun _ _ => continuous_const⟩

/-- Unit on the positive half-plane, extended by zero at nonpositive factor levels. -/
noncomputable def cirJointOne : D := (exists_jointOne T s).choose

theorem norm_cirJointOne_le : ‖cirJointOne T s‖ ≤ 1 :=
  (exists_jointOne T s).choose_spec.1

end

theorem cirFactorJointEmbedding_value (s : ℕ) (p : V) (t : Θ) (z : State) :
    cirJointVarianceValue (cirFactorJointEmbedding T s p) t z = cirFactorDirectionE p t z.2 :=
  (exists_factorJointEmbedding T s).choose_spec.2 p t z

theorem cirJointOne_value (s : ℕ) (t : Θ) (x y : ℝ) (hy : 0 < y) :
    cirJointVarianceValue (cirJointOne T s) t (x,y) = 1 :=
  (exists_jointOne T s).choose_spec.2 t x y hy

end DufetelleMath.MathematicalFinance

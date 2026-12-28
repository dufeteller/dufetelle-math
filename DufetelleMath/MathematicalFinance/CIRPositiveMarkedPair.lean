/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRQuadraticPerturbationSystem
import DufetelleMath.MathematicalFinance.CIRUniformScalarRoots

/-! Positive scalar profiles of a small marked solution and their uniqueness. -/

open Metric Filter
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {Y Ω X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (D : PointwiseBanachAlgebraData Y Ω)

local notation "A" => PointwiseBanachAlgebra D
local notation "U" => (X × A × A)
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)

variable (p k : X →L[ℝ] (PointwiseBanachAlgebra D)) (L : ((PointwiseBanachAlgebra D) × (PointwiseBanachAlgebra D)) →L[ℝ] X)
  (B : ((PointwiseBanachAlgebra D) × (PointwiseBanachAlgebra D)) →L[ℝ] X →L[ℝ] X)

/-- The mark m is added to the relative factor moment in the denominator. -/
def IsCIRPositiveMarkedPair (h m : A) (x : X) (v : A × A) : Prop :=
  ∀ t : Ω, let q := (1+ev t h)*(1+ev t (p x))/(1+ev t (k x + m))
    0 < q ∧ ev t (1+v.1) = q ∧ ev t (1+v.2) = Real.sqrt q

theorem IsCIRPositiveMarkedPair.unique {h m : A} {x : X} {v u : A × A}
    (hv : IsCIRPositiveMarkedPair D p k h m x v) (hu : IsCIRPositiveMarkedPair D p k h m x u) :
    v = u := by
  apply Prod.ext
  · apply add_left_cancel (a := (1 : A))
    exact PointwiseBanachAlgebra.ext_eval (fun t => (hv t).2.1.trans (hu t).2.1.symm)
  · apply add_left_cancel (a := (1 : A))
    exact PointwiseBanachAlgebra.ext_eval (fun t => (hv t).2.2.trans (hu t).2.2.symm)

theorem IsCIRPositiveMarkedPair.system {f : X} {h m : A} {x : X} {v : A × A}
    (hv : IsCIRPositiveMarkedPair D p k h m x v)
    (hx : x = f + L (v - cirPriceVariation (p x - k x)) + B v x) :
    IsCIRPerturbedSystem p k L B f h m (x,v) := by
  refine ⟨hx,PointwiseBanachAlgebra.ext_eval ?_,PointwiseBanachAlgebra.ext_eval ?_⟩
  · intro t
    have hh := hv t
    have ht : 1 + ev t (k x + m) ≠ 0 := by
      intro he
      have hq := hh.1
      rw [he,div_zero] at hq
      exact lt_irrefl _ hq
    change ev t ((1+v.1)*(1+k x+m)) = _
    rw [add_assoc (1 : A),map_mul,hh.2.1,map_add _ 1 (k x + m),map_one,map_mul,map_add _ 1 h,map_one,
      map_add _ 1 (p x),map_one]
    exact div_mul_cancel₀ _ ht
  · intro t
    have hh := hv t
    change ev t ((1+v.2)^2) = ev t (1+v.1)
    rw [map_pow,hh.2.2,hh.2.1,Real.sq_sqrt hh.1.le]

variable [CompleteSpace Y]

private theorem pos_eval {a : A} (h : ‖a‖ < 1) (t : Ω) : 0 < 1 + ev t a := by
  have he : |ev t a| < 1 := (norm_algHom_apply_le (ev t) a).trans_lt h
  linarith only [(abs_lt.mp he).1]

/-- The order bounds control the denominator and select the positive
scalar square root. -/
theorem IsCIRPerturbedSystem.positiveMarkedPair {f : X} {h m : A} {u : U}
    (he : IsCIRPerturbedSystem p k L B f h m u)
    (hk : ‖k u.1 + m‖ < 1) (hz : ‖u.2.1‖ < 1) (hw : ‖u.2.2‖ < 1) :
    IsCIRPositiveMarkedPair D p k h m u.1 u.2 := by
  intro t
  have hq := pos_eval D hk t
  have hv := congrArg (ev t) he.2.1
  rw [add_assoc (1 : A),map_mul,map_add _ 1 (k u.1 + m),map_one,map_mul,map_add _ 1 h,
    map_add _ 1 (p u.1),map_one] at hv
  have ha := (eq_div_iff hq.ne').mpr hv
  have hp : 0 < ev t (1+u.2.1) := by rw [map_add,map_one]; exact pos_eval D hz t
  have hr : 0 < ev t (1+u.2.2) := by rw [map_add,map_one]; exact pos_eval D hw t
  refine ⟨hp.trans_eq ha,ha,?_⟩
  rw [← ha,← he.2.2,map_pow,Real.sqrt_sq hr.le]

end DufetelleMath.MathematicalFinance.BanachLSV

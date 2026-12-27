/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarSlice

/-! Bounded linear evaluation of a scalar jet and its price derivative in a spatial field. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

private theorem exists_boundedPriceFieldMap {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (μ : Measure (ℝ × ℝ)) (F : X → ℝ → ℝ) (K : ℝ)
    (hc : ∀ z, Continuous (F z)) (ha : ∀ z w x, F (z+w) x = F z x + F w x)
    (hb : ∀ z x, ‖F z x‖ ≤ K * ‖z‖) :
    ∃ A : X →L[ℝ] Lp ℝ ⊤ μ, ∀ z, ∀ᵐ p ∂μ, A z p = F z p.1 := by
  let f (z : X) (p : ℝ × ℝ) := F z p.1
  have hbound (z : X) : ∀ᵐ p ∂μ, ‖f z p‖ ≤ K * ‖z‖ := ae_of_all _ fun p => hb z p.1
  have hm (z : X) : MemLp (f z) ⊤ μ := by
    have h : AEStronglyMeasurable (f z) μ := ((hc z).comp continuous_fst).aestronglyMeasurable
    rw [memLp_iff, eLpNorm_exponent_top h]
    exact eLpNormEssSup_lt_top_of_ae_bound (hbound z)
  let g (z : X) := (hm z).toLp (f z)
  have add (z w : X) : g (z+w) = g z + g w := by
    apply Lp.ext
    filter_upwards [(hm (z+w)).coeFn_toLp, (hm z).coeFn_toLp, (hm w).coeFn_toLp,
      Lp.coeFn_add (g z) (g w)] with p hp hz hw hsum
    rw [hsum, Pi.add_apply]
    exact hp.trans ((ha z w p.1).trans (congrArg₂ (· + ·) hz.symm hw.symm))
  have zero : g 0 = 0 := by
    have h := add 0 0
    rw [zero_add] at h
    exact add_left_cancel ((add_zero _).trans h).symm
  let L : X →+ Lp ℝ ⊤ μ := { toFun := g, map_add' := add, map_zero' := zero }
  have hL (z : X) : ‖L z‖ ≤ K * ‖z‖ := by
    change ‖(hm z).toLp (f z)‖ ≤ _
    rw [Lp.norm_toLp, eLpNorm_exponent_top (hm z).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal ((norm_nonneg _).trans (hb z 0))
      (eLpNormEssSup_le_of_ae_bound (hbound z))
  exact ⟨L.toRealLinearMap (AddMonoidHomClass.continuous_of_bound L K hL),
    fun z => (hm z).coeFn_toLp⟩

private theorem exists_priceFieldMaps_of_eval {X I : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (μ : Measure (ℝ × ℝ)) (t : I) (K : ℝ) (E : X →ₗ[ℝ] (I × ℝ → ℝ))
    (hc : ∀ z, ContDiff ℝ 1 (fun x => E z (t,x)))
    (hb : ∀ z x, ‖E z (t,x)‖ ≤ K * ‖z‖ ∧ ‖deriv (fun y => E z (t,y)) x‖ ≤ K * ‖z‖) :
    ∃ A D : X →L[ℝ] Lp ℝ ⊤ μ, ∀ z, ∀ᵐ p ∂μ,
      A z p = E z (t,p.1) ∧ D z p = deriv (fun y => E z (t,y)) p.1 := by
  let F (z : X) (x : ℝ) := E z (t,x)
  have add (z w : X) (x : ℝ) : F (z+w) x = F z x + F w x :=
    congrFun (E.map_add z w) (t,x)
  have dadd (z w : X) (x : ℝ) : deriv (F (z+w)) x = deriv (F z) x + deriv (F w) x := by
    rw [show F (z+w) = fun y => F z y + F w y from funext (add z w)]
    exact deriv_fun_add ((hc z).differentiable (by simp) x) ((hc w).differentiable (by simp) x)
  obtain ⟨A, hA⟩ := exists_boundedPriceFieldMap μ F K (fun z => (hc z).continuous) add
    (fun z x => (hb z x).1)
  obtain ⟨D, hD⟩ := exists_boundedPriceFieldMap μ (fun z => deriv (F z)) K
    (fun z => (contDiff_one_iff_deriv.mp (hc z)).2) dadd (fun z x => (hb z x).2)
  exact ⟨A, D, fun z => (hA z).and (hD z)⟩

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
local notation "Θ" => Icc (0 : ℝ) T
local notation "U" => (cirUniformScalarPriceTimeSpace hT s : Type)
local notation "XG" => scalarUniformGroup hT (s := s)
local notation "XN" => scalarUniformNormedSpace hT (s := s)
local notation "F[" z "," t "]" => scalarPriceRepresentative hT hs z t
local notation "K" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)

private abbrev scalarFieldMapSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure (ℝ × ℝ)) := X →L[ℝ] Lp ℝ ⊤ μ

/-- At each date the trace and its price derivative give bounded linear
fields on the joint price and factor space for any spatial measure. -/
theorem exists_cirScalarFieldMaps (μ : Measure (ℝ × ℝ)) (t : Θ) :
    ∃ A D : @scalarFieldMapSpace U XG XN μ, ∀ z, ∀ᵐ p ∂μ,
      A z p = F[z,t] p.1 ∧ D z p = deriv (F[z,t]) p.1 := by
  have lift := @exists_priceFieldMaps_of_eval U Θ XG XN μ t K
  let E := scalarPriceEval hT hs
  have hc := fun z : U => contDiff_scalarPriceRepresentative hT hs z t
  have hb := fun z : U => scalarPriceRepresentative_value_deriv_le hT hs z t
  -- Kernel conversion identifies pointwise linear evaluation with the scalar
  -- representative and the inherited norm with the uniform scalar jet norm.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let args ← #[`E,`hc,`hb].mapM (fun n => Lean.Meta.getFVarFromUserName n)
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `lift) args
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let actual ← match Lean.Kernel.check env ctx proof with
      | .ok ty => pure ty
      | .error (.appTypeMismatch _ _ app _ _) => throwError "Incompatible input at argument {app.getAppNumArgs}"
      | .error _ => throwError "The field map application is ill-typed"
    unless Lean.Kernel.isDefEqGuarded env ctx actual (← Lean.instantiateMVars goal) do
      throwError "The field maps do not have the requested type"
    return proof

end DufetelleMath.MathematicalFinance

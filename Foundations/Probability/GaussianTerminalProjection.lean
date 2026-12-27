/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.BrownianMotion.Basic

/-! The standard Gaussian terminal reserve and its independent Gaussian residual. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Probability

/-- A centered Gaussian terminal value, normalized by its standard
deviation, is independent of the residual Gaussian process obtained by
subtracting its covariance projection. -/
theorem gaussian_terminal_projection_independent
    {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : I → Ω → ℝ) (hX : IsGaussianProcess X μ) (hm : ∀ i, Measurable (X i))
    (t : I) (hMean : ∫ ω,X t ω ∂μ = 0) (hA : 0 < Var[X t;μ]) :
    let A := Var[X t;μ]
    let Z := fun ω => X t ω/Real.sqrt A
    let R := fun ω s => X s ω-(cov[X s,X t;μ]/A)*X t ω
    μ.map Z = gaussianReal 0 1 ∧ IndepFun Z R μ ∧
      ∀ ω s, X s ω = R ω s+(cov[X s,X t;μ]/Real.sqrt A)*Z ω := by
  classical
  intro A Z R
  let Y := fun (_ : Unit) => X t
  let Γ := Sum.elim (fun s ω => R ω s) Y
  have hΓ : IsGaussianProcess Γ μ := by
    apply hX.of_isGaussianProcess
    intro i
    cases i with
    | inl s =>
      let I₀ : Finset I := {s,t}
      let i₁ : I₀ := ⟨s,by simp [I₀]⟩
      let i₂ : I₀ := ⟨t,by simp [I₀]⟩
      let L₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I₀ => ℝ) i₁-
        (cov[X s,X t;μ]/A) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I₀ => ℝ) i₂
      refine ⟨I₀,L₀,fun ω => ?_⟩
      rfl
    | inr s =>
      let I₀ : Finset I := {t}
      let i₀ : I₀ := ⟨t,by simp [I₀]⟩
      exact ⟨I₀,ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I₀ => ℝ) i₀,fun _ => rfl⟩
  have hT (s : I) : MemLp (X s) 2 μ := (hX.hasGaussianLaw_eval s).memLp_two
  have hRM (s : I) : Measurable (fun ω => R ω s) := (hm s).sub (measurable_const.mul (hm t))
  have hInd := hΓ.indepFun_of_covariance_eq_zero (mX := fun s => (hRM s).aemeasurable)
    (mY := fun _ : Unit => (hm t).aemeasurable) (fun s _ => by
      change cov[fun ω => X s ω-(cov[X s,X t;μ]/A)*X t ω,X t;μ] = 0
      rw [covariance_fun_sub_left (hT s) ((hT t).const_mul _) (hT t),covariance_const_mul_left,
        covariance_self (hm t).aemeasurable]
      change cov[X s,X t;μ]-cov[X s,X t;μ]/A*A = 0
      rw [div_mul_cancel₀ _ hA.ne',sub_self])
  have hEval : Measurable (fun x : Unit → ℝ => x ()/Real.sqrt A) :=
    (measurable_pi_apply ()).div_const _
  have hInd' : IndepFun Z R μ := ((hInd.comp measurable_id hEval).symm : _)
  have hMap : μ.map Z = gaussianReal 0 1 := by
    change μ.map ((fun x : ℝ => x/Real.sqrt A) ∘ X t) = _
    have hgM : Measurable (fun x : ℝ => x/Real.sqrt A) := by fun_prop
    rw [← Measure.map_map hgM (hm t),
      (hX.hasGaussianLaw_eval t).map_eq_gaussianReal,hMean,gaussianReal_map_div_const,zero_div]
    congr 1
    apply NNReal.eq
    change (Real.toNNReal A : ℝ)/(Real.sqrt A)^2 = 1
    rw [Real.coe_toNNReal _ hA.le,Real.sq_sqrt hA.le,div_self hA.ne']
  refine ⟨hMap,hInd',fun ω s => ?_⟩
  have hSq : Real.sqrt A*Real.sqrt A = A := Real.mul_self_sqrt hA.le
  dsimp only [R,Z]
  rw [div_mul_div_comm,hSq,div_mul_eq_mul_div]
  ring


/-- On a deterministic clock the Brownian terminal reserve is standard
Gaussian and independent of the path with its terminal projection removed. -/
theorem brownian_terminal_reserve_independent
    {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) (hWm : ∀ s, Measurable (W s))
    (clock : I → ℝ≥0) (t : I) (hClock : ∀ s, clock s ≤ clock t) (ht : 0 < clock t) :
    let A : ℝ := clock t
    let Z := fun ω => W (clock t) ω/Real.sqrt A
    let R := fun ω s => W (clock s) ω-(clock s : ℝ)/A*W (clock t) ω
    μ.map Z = gaussianReal 0 1 ∧ IndepFun Z R μ ∧
      ∀ ω s, W (clock s) ω = R ω s+(clock s : ℝ)/Real.sqrt A*Z ω := by
  intro A Z R
  let X := W ∘ clock
  have hMean : ∫ ω,X t ω ∂μ = 0 := hW.integral_eval (clock t)
  have hCov (s : I) : cov[X s,X t;μ] = clock s := by
    change cov[W (clock s), W (clock t);μ] = _
    rw [hW.covariance_eval,min_eq_left (hClock s)]
  have hXm (s : I) : Measurable (X s) := hWm (clock s)
  have hA : Var[X t;μ] = A := by
    rw [← covariance_self (hXm t).aemeasurable,hCov]
  have hAP : 0 < Var[X t;μ] := hA.symm ▸ ht
  have hA' : Var[W (clock t);μ] = A := hA
  have hCov' (s : I) : cov[W (clock s),W (clock t);μ] = clock s := hCov s
  simpa only [hA',hCov',X,Function.comp_apply,Z,R] using gaussian_terminal_projection_independent μ X
    (hW.isGaussianProcess.comp_right clock) hXm t hMean hAP


end DufetelleMath.Probability

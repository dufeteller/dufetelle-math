/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.GaussianTerminalProjection

/-! Independent standard reserves from orthogonal Gaussian coordinates. -/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.Probability

/-- Mutually orthogonal Gaussian coordinates give independent standard
reserves. The entire residual family is independent of the vector of reserves. -/
theorem gaussian_orthogonal_reserves_independent
    {Ω I J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → ℝ)
    (hX : IsGaussianProcess X μ) (hm : ∀ i, Measurable (X i))
    (r : J → I) (hMean : ∀ j, ∫ ω,X (r j) ω ∂μ = 0)
    (hA : ∀ j, 0 < Var[X (r j);μ])
    (hOrth : ∀ j k, j ≠ k → cov[X (r j),X (r k);μ] = 0) :
    let A := fun j => Var[X (r j);μ]
    let Z := fun ω j => X (r j) ω/Real.sqrt (A j)
    let R := fun ω i => X i ω-∑ j,(cov[X i,X (r j);μ]/A j)*X (r j) ω
    μ.map Z = Measure.pi (fun _ => gaussianReal 0 1) ∧ IndepFun Z R μ ∧
      ∀ ω i, X i ω = R ω i+∑ j,(cov[X i,X (r j);μ]/Real.sqrt (A j))*Z ω j := by
  classical
  intro A Z R
  let c := fun i j => cov[X i,X (r j);μ]/A j
  let Γ := Sum.elim (fun i ω => R ω i) (fun j ω => Z ω j)
  have hG : IsGaussianProcess Γ μ := by
    apply hX.of_isGaussianProcess
    intro s
    cases s with
    | inl i =>
      let C : Finset I := insert i (univ.image r)
      let i₀ : C := ⟨i,mem_insert_self _ _⟩
      let q (j : J) : C := ⟨r j,mem_insert_of_mem (mem_image_of_mem r (mem_univ j))⟩
      let pr := fun j : C => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C => ℝ) j
      refine ⟨C, pr i₀-∑ j,c i j • pr (q j),fun ω => ?_⟩
      simp only [Γ,Sum.elim_inl,sub_apply,_root_.sum_apply,smul_apply,ContinuousLinearMap.proj_apply,
        i₀,q,pr,Finset.restrict_def,smul_eq_mul,R,c]
    | inr j =>
      let C : Finset I := {r j}
      let q : C := ⟨r j,by simp [C]⟩
      let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C => ℝ) q
      refine ⟨C,(Real.sqrt (A j))⁻¹ • pr,fun ω => ?_⟩
      simp only [Γ,Sum.elim_inr,Z,smul_apply,ContinuousLinearMap.proj_apply,pr,q,
        Finset.restrict_def,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hZm (j : J) : Measurable (fun ω => Z ω j) := (hm (r j)).div_const _
  have hRm (i : I) : Measurable (fun ω => R ω i) :=
    (hm i).sub (Finset.measurable_sum _ (fun j _ => measurable_const.mul (hm (r j))))
  have hV (i : I) : MemLp (X i) 2 μ := (hX.hasGaussianLaw_eval i).memLp_two
  have hOff (i : I) (k : J) : cov[(fun ω => R ω i), X (r k);μ] = 0 := by
    let V := fun (j : J) ω => c i j * X (r j) ω
    have hv (j : J) : MemLp (V j) 2 μ := (hV (r j)).const_mul _
    change cov[(fun ω => X i ω-∑ j,V j ω),X (r k);μ] = 0
    rw [covariance_fun_sub_left (hV i) (memLp_finsetSum univ (fun j _ => hv j)) (hV (r k)),
      covariance_fun_sum_left hv (hV (r k)),Finset.sum_eq_single k]
    · change cov[X i,X (r k);μ]-cov[(fun ω => c i k * X (r k) ω),X (r k);μ] = 0
      rw [covariance_const_mul_left,covariance_self (hm _).aemeasurable]
      change cov[X i,X (r k);μ]-cov[X i,X (r k);μ]/A k*A k = 0
      rw [div_mul_cancel₀ _ (hA k).ne',sub_self]
    · intro j _ hj
      exact (covariance_const_mul_left ..).trans (by rw [hOrth j k hj,mul_zero])
    · exact fun h => (h (mem_univ _)).elim
  have hInd : IndepFun Z R μ := (hG.indepFun_of_covariance_eq_zero
    (mX := fun i => (hRm i).aemeasurable) (mY := fun j => (hZm j).aemeasurable) (fun i j => by
      change cov[(fun ω => R ω i),(fun ω => X (r j) ω/Real.sqrt (A j));μ] = 0
      simp_rw [div_eq_mul_inv,mul_comm _ ((Real.sqrt (A j))⁻¹)]
      rw [covariance_const_mul_right,hOff,mul_zero])).symm
  let P : (↥(univ : Finset J) → ℝ) →L[ℝ] J → ℝ :=
    { toFun := fun u j => u ⟨j,mem_univ j⟩
      map_add' := by intro u v; rfl
      map_smul' := by intro a u; rfl }
  have hZj := (hG.comp_right Sum.inr).hasGaussianLaw (univ : Finset J)
  have hJoint : HasGaussianLaw Z μ := hZj.map P
  have hZi : iIndepFun (fun j ω => Z ω j) μ := hJoint.iIndepFun_of_covariance_eq_zero (fun j k hj => by
    simp only [div_eq_mul_inv,covariance_mul_const_left,covariance_mul_const_right,hOrth j k hj,zero_mul])
  have hMarg (j : J) : μ.map (fun ω => Z ω j) = gaussianReal 0 1 :=
    (gaussian_terminal_projection_independent μ X hX hm (r j) (hMean j) (hA j)).1
  refine ⟨?_,hInd,?_⟩
  · rw [hZi.map_fun_eq_pi_map (fun j => (hZm j).aemeasurable)]
    congr 1
    funext j
    exact hMarg j
  · intro ω i
    change X i ω = X i ω-∑ j,(c i j * X (r j) ω)+
      ∑ j,(cov[X i,X (r j);μ]/Real.sqrt (A j))*Z ω j
    have hEq (j : J) :
        (cov[X i,X (r j);μ]/Real.sqrt (A j))*Z ω j = c i j*X (r j) ω := by
      dsimp only [Z,c]
      rw [div_mul_div_comm,Real.mul_self_sqrt (hA j).le,div_mul_eq_mul_div]
    simp only [hEq, sub_add_cancel]

end DufetelleMath.Probability

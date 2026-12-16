import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Relative score identities for products of cell densities. -/

open Filter Finset
open scoped BigOperators Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The scores of fixed-coordinate cell densities add. The second
relative score includes the cross-products of distinct cell scores. -/
theorem hasDerivAt_product_relative_scores {ι : Type*} [Fintype ι]
    (p S T : ι → ℝ → ℝ) (θ : ℝ) (hp : ∀ i, p i θ ≠ 0)
    (hFirst : ∀ i, HasDerivAt (p i) (p i θ*S i θ) θ)
    (hSecond : ∀ i, HasDerivAt (fun t => p i t*S i t) (p i θ*T i θ) θ) :
    let P := fun t => ∏ i,p i t
    let Ssum := fun t => ∑ i,S i t
    HasDerivAt P (P θ*Ssum θ) θ ∧
      HasDerivAt (fun t => P t*Ssum t)
        (P θ*((Ssum θ)^2+∑ i,(T i θ-(S i θ)^2))) θ := by
  classical
  intro P Ssum
  have hprod (I : Finset ι) :
      HasDerivAt (fun t => ∏ i ∈ I,p i t) ((∏ i ∈ I,p i θ)*(∑ i ∈ I,S i θ)) θ := by
    induction I using Finset.induction with
    | empty =>
      simpa only [prod_empty,sum_empty,mul_zero] using hasDerivAt_const θ (1 : ℝ)
    | insert i s hi prev =>
      have h := (hFirst i).mul prev
      simp only [prod_insert hi,sum_insert hi]
      convert h using 1
      · ring
  have hS (i : ι) : HasDerivAt (S i) (T i θ-(S i θ)^2) θ := by
    have hE : ∀ᶠ t in 𝓝 θ, p i t ≠ 0 :=
      (hFirst i).continuousAt.eventually_ne (hp i)
    have hEq : S i =ᶠ[𝓝 θ] fun t => (p i t*S i t)/p i t := by
      filter_upwards [hE] with t ht
      field_simp [ht]
    have hd := (hSecond i).div (hFirst i) (hp i)
    have he : (p i θ*T i θ*p i θ-(p i θ*S i θ)*(p i θ*S i θ))/(p i θ)^2 =
        T i θ-(S i θ)^2 := by
      field_simp [hp i]
    have hd' : HasDerivAt (fun t => (p i t*S i t)/p i t)
        (T i θ-(S i θ)^2) θ := by
      convert hd using 1
      exact he.symm
    exact hd'.congr_of_eventuallyEq hEq
  have hP : HasDerivAt P (P θ*Ssum θ) θ := hprod univ
  have hSum : HasDerivAt Ssum (∑ i,(T i θ-(S i θ)^2)) θ :=
    HasDerivAt.fun_sum (fun i _ => hS i)
  refine ⟨hP,?_⟩
  convert hP.mul hSum using 1
  · ring

end DufetelleMath.MathematicalFinance

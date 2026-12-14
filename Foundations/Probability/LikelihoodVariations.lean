import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Normalized derivatives of likelihoods built from a linear
integral and a quadratic energy. -/

open Real
open scoped InnerProductSpace BigOperators

set_option autoImplicit false

namespace DufetelleMath.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The likelihood determined by a log integral and its quadratic
energy. In the diffusion application the energy space is L² in
time and m is the stochastic integral in the exponent. -/
noncomputable def energyLikelihood (m : ℝ) (u : E) : ℝ :=
  Real.exp (m-⟪u,u⟫_ℝ/2)

/-- The normalized score is the derivative of the log integral minus
the energy pairing. -/
noncomputable def energyLikelihoodScore (dm : ℝ) (u du : E) : ℝ :=
  dm-⟪u,du⟫_ℝ

/-- Actual first and second variations of the likelihood along
a parameter line, when the two derivatives of the integral and
of its time integrand are given. -/
theorem energyLikelihood_variations
    {m dm : ℝ → ℝ} {u du : ℝ → E} {ddm : ℝ} {ddu : E} {θ : ℝ}
    (hm : HasDerivAt m (dm θ) θ) (hu : HasDerivAt u (du θ) θ)
    (hm' : HasDerivAt dm ddm θ) (hu' : HasDerivAt du ddu θ) :
    HasDerivAt (fun a => energyLikelihood (m a) (u a))
      (energyLikelihood (m θ) (u θ)*energyLikelihoodScore (dm θ) (u θ) (du θ)) θ ∧
    HasDerivAt (fun a => energyLikelihood (m a) (u a)*
      energyLikelihoodScore (dm a) (u a) (du a))
      (energyLikelihood (m θ) (u θ)*
        ((energyLikelihoodScore (dm θ) (u θ) (du θ))^2+
          (ddm-⟪u θ,ddu⟫_ℝ-⟪du θ,du θ⟫_ℝ))) θ := by
  have hl := (hm.sub ((HasDerivAt.inner ℝ hu hu).div_const 2)).exp
  have hFirst : HasDerivAt (fun a => energyLikelihood (m a) (u a))
      (energyLikelihood (m θ) (u θ)*energyLikelihoodScore (dm θ) (u θ) (du θ)) θ := by
    convert hl using 1
    · rfl
    · simp only [energyLikelihoodScore,energyLikelihood,Pi.sub_apply,real_inner_comm (du θ) (u θ)]
      ring
  have hScore := hm'.sub (HasDerivAt.inner ℝ hu hu')
  refine ⟨hFirst,?_⟩
  convert hFirst.mul hScore using 1
  · rfl
  · simp only [energyLikelihoodScore,Pi.sub_apply]
    ring

/-- For a finite product of likelihood factors, the normalized
first score is the sum of the individual scores. -/
theorem hasDerivAt_likelihood_product_score {ι : Type*}
    (I : Finset ι) {L : ι → ℝ → ℝ} {score : ι → ℝ} {θ : ℝ}
    (hL : ∀ i ∈ I, HasDerivAt (L i) (L i θ*score i) θ) :
    HasDerivAt (fun a => ∏ i ∈ I, L i a)
      ((∏ i ∈ I, L i θ)*(∑ i ∈ I, score i)) θ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hasDerivAt_const θ (1:ℝ)
  | @insert i I hi ih =>
    have hiD := hL i (Finset.mem_insert_self i I)
    have hID := ih fun j hj => hL j (Finset.mem_insert_of_mem hj)
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    convert hiD.mul hID using 1
    ring

/-- The second normalized derivative of a product is the square of
the total first score plus the sum of the score derivatives. -/
theorem hasDerivAt_likelihood_product_score_variation {ι : Type*}
    (I : Finset ι) {L score : ι → ℝ → ℝ} {dscore : ι → ℝ} {θ : ℝ}
    (hL : ∀ i ∈ I, HasDerivAt (L i) (L i θ*score i θ) θ)
    (hScore : ∀ i ∈ I, HasDerivAt (score i) (dscore i) θ) :
    HasDerivAt (fun a => (∏ i ∈ I, L i a)*(∑ i ∈ I, score i a))
      ((∏ i ∈ I, L i θ)*((∑ i ∈ I, score i θ)^2+∑ i ∈ I, dscore i)) θ := by
  have h₁ := hasDerivAt_likelihood_product_score I hL
  have h₂ := HasDerivAt.fun_sum hScore
  convert h₁.mul h₂ using 1
  ring

end DufetelleMath.Probability

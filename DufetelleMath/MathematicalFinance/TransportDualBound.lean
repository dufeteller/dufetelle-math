import Foundations.Optimization.LinearCertificate
import Mathlib.Data.Fintype.BigOperators

/-!
# The mass budget in the transport dual certificate

The columns of V13, §56.4 split into aggregate blocks and model blocks.
Each aggregate has unit initial mass, unit initial first moment and
terminal coefficients of total mass at most two. Each model table adds
at most two. The resulting bound is the coefficient of the residual in
equation (17).
-/

open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Optimization

/-- Coordinates of the aggregate and model tables of the two-fixing LP. -/
abbrev TransportColumns (B H G T C : Type*) :=
  (B × (G ⊕ (G ⊕ T))) ⊕ (H × C)

variable {B H G T C I R : Type*}
  [Fintype B] [Fintype H] [Fintype G] [Fintype T] [Fintype C]
  [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Every vector with the prescribed aggregate and model budgets has the
mass bound used in the dual residual correction. -/
theorem transport_total_mass_le (v : TransportColumns B H G T C → R)
    (hm : ∀ b, (∑ g, v (.inl (b, .inl g))) = 1)
    (he : ∀ b, (∑ g, v (.inl (b, .inr (.inl g)))) = 1)
    (ht : ∀ b, (∑ t, v (.inl (b, .inr (.inr t)))) ≤ 2)
    (hc : ∀ h, (∑ c, v (.inr (h, c))) ≤ 2) :
    (∑ j, v j) ≤ 4 * (Fintype.card B : R) + 2 * (Fintype.card H : R) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, hm, he]
  calc
    _ ≤ (∑ _ : B, (4 : R)) + ∑ _ : H, (2 : R) := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro b _
        calc
          _ ≤ 1 + (1 + (2 : R)) := add_le_add_right (add_le_add_right (ht b) 1) 1
          _ = 4 := by norm_num
      · exact Finset.sum_le_sum fun h _ => hc h
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

variable [Fintype I]

/-- Equation (17) of V13, §56.4, for the finite transport LP with signed row multipliers. -/
theorem transport_objective_le_dual
    (problem : LinearProblem I (TransportColumns B H G T C) R)
    (v : TransportColumns B H G T C → R)
    (hbudget : problem.massBudget = 4 * (Fintype.card B : R) + 2 * (Fintype.card H : R))
    (hv : ∀ j, 0 ≤ v j)
    (hrows : ∀ i, (problem.rows i).Contains (multiply problem.matrix v i))
    (hm : ∀ b, (∑ g, v (.inl (b, .inl g))) = 1)
    (he : ∀ b, (∑ g, v (.inl (b, .inr (.inl g)))) = 1)
    (ht : ∀ b, (∑ t, v (.inl (b, .inr (.inr t)))) ≤ 2)
    (hc : ∀ h, (∑ c, v (.inr (h, c))) ≤ 2)
    {y cap : I → R} (hcap : ∀ i, (problem.rows i).support (y i) = some (cap i))
    {d : R} (hd : 0 ≤ d)
    (hresidual : ∀ j, problem.objective j - transposeMultiply problem.matrix y j ≤ d) :
    dot problem.objective v ≤ (∑ i, cap i) +
      (4 * (Fintype.card B : R) + 2 * (Fintype.card H : R)) * d := by
  have hf : problem.Feasible v := ⟨hv, hrows, hbudget ▸ transport_total_mass_le v hm he ht hc⟩
  simpa only [hbudget] using problem.objective_le_of_dualResidual hf hcap hd hresidual

end DufetelleMath.MathematicalFinance

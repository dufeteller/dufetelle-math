/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarFactorPathwiseLocal
import LSV.StrongExistence.PositiveWeakFactorFirst
import LSV.StrongExistence.PositiveFactorLocalDiffusion

/-! Pathwise uniqueness for the scalar factor of the selected positive-profile law. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV.PositiveFactor

open Scaffold LSV.Heston LSV.HestonPreparation

variable {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {I : PositiveInitialData P μ}

/-- The factor of the selected positive-profile law is pathwise unique
on the positive domain, with the original drift and diffusion. -/
theorem PositiveFactorWeakSolution.positive_factor_pathwiseUnique
    (S : PositiveFactorWeakSolution A P F μ I) :
    (F.coefficients 0).PositiveScalarFactorPathwiseUnique A.T_pos.le S.factorFirstCoefficients := by
  let l := fun n : ℕ => ((n : ℝ)+1)⁻¹
  let r := fun n : ℕ => (n : ℝ)+1
  have hr (n : ℕ) : 1 ≤ r n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hl (n : ℕ) : 0 < l n := inv_pos.mpr (zero_lt_one.trans_le (hr n))
  have hlr (n : ℕ) : l n ≤ r n :=
    ((inv_le_one₀ (zero_lt_one.trans_le (hr n))).mpr (hr n)).trans (hr n)
  apply (F.coefficients 0).scalarFactorPathwiseUniqueIn_of_compact_bounds A.T_pos
    S.factorFirstCoefficients (Ioi 0) l r hlr
  · intro K hK hsub
    by_cases hne : K.Nonempty
    · obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
      obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
      have hx₀ : 0 < x := hsub hx
      obtain ⟨n,hn⟩ := exists_nat_gt (max x⁻¹ B)
      have hrB : max x⁻¹ B < r n := hn.trans (lt_add_one _)
      refine ⟨n,fun y hy => ⟨?_,?_⟩⟩
      · have hinv := (inv_lt_inv₀ (zero_lt_one.trans_le (hr n)) (inv_pos.mpr hx₀)).mpr
          ((le_max_left _ _).trans_lt hrB)
        exact (by simpa only [l,inv_inv] using hinv : l n < x).trans_le (hmin hy)
      · exact ((le_abs_self y).trans (by simpa only [Real.norm_eq_abs] using hB y hy)).trans_lt
          ((le_max_right _ _).trans_lt hrB)
    · exact ⟨0,fun _ hy => False.elim (hne ⟨_,hy⟩)⟩
  · intro n
    obtain ⟨B,δ,C,L,hB,hδ,hC,hL,he⟩ := F.local_scalar_factor_bounds (l n) (r n) (hl n) (hlr n)
    refine ⟨max C δ,B,δ,L,hδ,le_max_right _ _,hB,hL,?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self he,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht htT
    have hOrig (y : ℝ) (hy : y ∈ Icc (l n) (r n)) :
        S.factorFirstCoefficients.factorDiffusion (t,y) = F.s (t,y)*Real.sqrt y ∧
        S.factorFirstCoefficients.factorDrift (t,y) = F.mu (t,y) :=
      ⟨(F.primitive_original_fields μ I S.common t (Ioc_subset_Icc_self htT) 0 y ((hl n).trans_le hy.1)).2.1,
        (F.primitive_original_fields μ I S.common t (Ioc_subset_Icc_self htT) 0 y ((hl n).trans_le hy.1)).2.2.1⟩
    refine ⟨fun y hy => ?_,fun x hx y hy => ?_⟩
    · obtain ⟨h₁,h₂,h₃⟩ := ht.1 y hy
      rw [(hOrig y hy).1,(hOrig y hy).2]
      exact ⟨h₂,h₃.trans (le_max_left _ _),h₁⟩
    · rw [(hOrig x hx).1,(hOrig y hy).1]
      exact ht.2 x hx y hy

end LSV.PositiveFactor

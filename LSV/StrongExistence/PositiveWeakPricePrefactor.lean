/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PositiveWeakFactorFirst
import LSV.StrongExistence.OpenFactorPriceCoefficients
import LSV.OriginalScalarLipschitz

/-! The positive profile uses the normalized conditional moment in the
price comparison. Deterministic time normalization cancels in the
actual stochastic coefficient. -/

open MeasureTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.PositiveFactor

open Scaffold LSV.Heston LSV.HestonPreparation

variable {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {I : PositiveInitialData P μ}

/-- The normalized price prefactor on the physical domain, with the
same completion as the actual weak price amplitude. -/
noncomputable def PositiveFactorWeakSolution.normalizedPricePrefactor
    (_S : PositiveFactorWeakSolution A P F μ I) (w : PositiveSpaceTime) : ℝ × ℝ :=
  let d := F.coefficients 0
  factorFirstPricePrefactor w.2.1 (safeLocalVariance d (w.1,w.2.1))
    (Real.sqrt (Real.exp (d.ell (w.1,(w.2.1,Real.log (repairFactor w.2.2))))))
    (F.correlationField w)

/-- The literal stochastic coefficient factors through the normalized
conditional inverse root of the same selected density. -/
theorem PositiveFactorWeakSolution.factor_first_price_split
    (S : PositiveFactorWeakSolution A P F μ I) (t : ℝ) (z : ℝ × ℝ) :
    (S.factorFirstCoefficients.priceB (t,z),S.factorFirstCoefficients.priceU (t,z)) =
      (Real.sqrt (positiveModelMoment (F.coefficients 0) S.common.density (t,z.1)))⁻¹ •
        S.normalizedPricePrefactor (t,z) := by
  let d := F.coefficients 0
  let a := safeLocalVariance d (t,z.1)
  let v := Real.exp (d.ell (t,(z.1,Real.log (repairFactor z.2))))
  let M := positiveModelMoment d S.common.density (t,z.1)
  let ρ := F.correlationField (t,z)
  have ha : 0 ≤ a := (safeLocalVariance_pos d _).le
  have hv : 0 ≤ v := (Real.exp_pos _).le
  change
    (Real.exp z.1 * Real.sqrt (a*v/M) * ρ,
      Real.exp z.1 * Real.sqrt (a*v/M) * Real.sqrt (1-ρ^2)) =
      (Real.sqrt M)⁻¹ • ((Real.exp z.1 * Real.sqrt a * Real.sqrt v) • factorFirstCorrelation ρ)
  rw [Real.sqrt_div (mul_nonneg ha hv),Real.sqrt_mul ha,div_eq_mul_inv]
  apply Prod.ext
  · change _ = (Real.sqrt M)⁻¹ * ((Real.exp z.1 * Real.sqrt a * Real.sqrt v) * ρ)
    ring
  · change _ = (Real.sqrt M)⁻¹ * ((Real.exp z.1 * Real.sqrt a * Real.sqrt v) * Real.sqrt (1-ρ^2))
    ring

/-- Under the book's extra spatial condition on correlation, the
positive-profile price prefactor satisfies the local comparison
bounds. No regularity of the conditional moment is a premise here. -/
theorem PositiveFactorWeakSolution.normalized_price_prefactor_local_bounds
    (S : PositiveFactorWeakSolution A P F μ I)
    (hρ : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ univ ×ˢ Ioi (0 : ℝ) →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 A.T, ∀ x y z, (x,z) ∈ K → (y,z) ∈ K →
        |F.rho (t,(x,z)) - F.rho (t,(y,z))| ≤ L * |x-y|) :
    ∀ R : ℝ, 0 < R →
      ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 A.T),
          ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ factorDomainCompact (Ioi 0) R,
            ‖S.normalizedPricePrefactor (t,(x,z))‖ ≤ C ∧
            ‖S.normalizedPricePrefactor (t,(y,z))‖ ≤ C ∧
            ‖S.normalizedPricePrefactor (t,(x,z)) - S.normalizedPricePrefactor (t,(y,z))‖ ≤ L * |x-y| := by
  intro R hR
  let d := F.coefficients 0
  let K := Icc (-R) R ×ˢ factorDomainCompact (Ioi 0) R
  let V := Real.sqrt (P.Cv * (1 + R ^ P.mv + R⁻¹ ^ (-P.omega)))
  obtain ⟨La,_,haLip⟩ := original_scalar_spatial_lipschitz A.T A.amin A.amax A.K
    A.amin_pos A.amin_le_amax A.K_nonneg A.a A.D A.DD A.measurable_a A.measurable_D A.measurable_DD
    A.bounds A.derivative_bounds A.weak A.continuous_a
  obtain ⟨Lr,hLr,hr⟩ := hρ K (isCompact_Icc.prod (factorDomainCompact_isCompact _ _))
    (fun w hw => ⟨mem_univ w.1,factorDomainCompact_subset isOpen_Ioi hR hw.2⟩)
  obtain ⟨C,L,hC,hL,hCompare⟩ := factorFirstPricePrefactor_bounds (R := R) (M := A.amax)
    A.amin_pos (Real.sqrt_nonneg _) La.coe_nonneg (le_refl (0 : ℝ)) hLr P.rhoStar_nonneg P.rhoStar_lt_one
  refine ⟨C,L,hC,hL,?_⟩
  filter_upwards [haLip,ae_restrict_mem measurableSet_Icc] with t ht htI
  intro x hx y hy z hz
  have hz0 := factorDomainCompact_subset isOpen_Ioi hR hz
  have hzR := factorDomainCompact_positive_subset hR hz
  have hnorm (w : ℝ) : S.normalizedPricePrefactor (t,(w,z)) =
      factorFirstPricePrefactor w (A.a (t,w)) (Real.sqrt (F.normalizedV t z)) (F.rho (t,(w,z))) := by
    change factorFirstPricePrefactor w (safeLocalVariance d (t,w))
      (Real.sqrt (Real.exp (d.ell (t,(w,Real.log (repairFactor z)))))) (F.correlationField (t,(w,z))) = _
    have ht' : t ∈ Icc 0 d.T := htI
    rw [show safeLocalVariance d (t,w) = A.a (t,w) by simp [safeLocalVariance,ht']; rfl]
    rw [(F.primitive_original_fields μ I S.common t htI w z hz0).2.2.2]
    rw [repairFactor_eq z hz0]
    change factorFirstPricePrefactor w (A.a (t,w))
      (Real.sqrt (Real.exp (Real.log (F.normalizedV t (Real.exp (Real.log z)))))) _ = _
    rw [Real.exp_log hz0, Real.exp_log (F.normalizedV_pos t htI z hz0)]
  have hposPow : z ^ P.mv ≤ R ^ P.mv := Real.rpow_le_rpow hz0.le hzR.2 P.mv_nonneg
  have hinvPow : z ^ (-P.omega) ≤ R⁻¹ ^ (-P.omega) := by
    by_cases hw : P.omega = 0
    · simp [hw]
    · exact (Real.rpow_le_rpow_iff_of_neg hz0 (inv_pos.mpr hR) (neg_neg_of_pos (lt_of_le_of_ne P.omega_nonneg (Ne.symm hw)))).2 hzR.1
  have hV : |Real.sqrt (F.normalizedV t z)| ≤ V := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    exact ((F.P3_values t htI z hz0).2).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl _) hposPow) hinvPow) P.Cv_pos.le)
  rw [hnorm x,hnorm y]
  exact hCompare hx hy (A.bounds t htI x) (A.bounds t htI y) hV hV
    (F.P4_values t htI x z hz0) (F.P4_values t htI y z hz0)
    (by simpa only [Real.dist_eq] using ht.1.dist_le_mul x y) (by simp) (hr t htI x y z ⟨hx,hz⟩ ⟨hy,hz⟩)

end LSV.PositiveFactor

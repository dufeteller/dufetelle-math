/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixClosedSourceTest

/-! The quantitative weighted energy rate on the closed spatial graph. -/

open MeasureTheory Set LSV LSV.CommonMarginal

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev H (k : ℕ) := periodicSobolevHn 1 1 k
private noncomputable abbrev μ := (cellMeasure 1).prod (cellMeasure 1)

/-- The time-weight term needs only an upper bound on the time derivative
of the weight. -/
theorem tangentAppendixClosedEnergy_le_of_weight_le (k : ℕ) (u : H k)
    (dw : BoundedContinuousFunction (ℝ × ℝ) ℝ) (τ : ℝ)
    (hdw : ∀ᵐ z ∂rectangleMeasure 1 1, dw z ≤ τ) :
    tangentAppendixClosedEnergy k dw u ≤ τ * tangentAppendixClosedStateNorm k u ^ 2 := by
  let E := tangentAppendixClosedEnergy k dw
  let A := tangentAppendixClosedStateNorm k
  have closed : IsClosed {v | E v ≤ τ * A v ^ 2} :=
    isClosed_le (continuous_tangentAppendixClosedEnergy k dw)
      (continuous_const.mul ((continuous_tangentAppendixClosedStateNorm k).pow 2))
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 k).induction_on u closed fun v => ?_
  have h := tangentAppendixClosedEnergy_on_smooth k v dw (dw : ℝ × ℝ → ℝ) (Filter.EventuallyEq.rfl :
    (dw : ℝ × ℝ → ℝ) =ᵐ[μ] dw)
  simp only [h, tangentAppendixClosedStateNorm_on_smooth]
  exact tangentAppendixWeightTimeSum_le k v.val dw v.prop.1 dw.continuous τ hdw

/-- The spatial expression for the energy rate on closed jets, with the
source of order `s` and the state of order `s+2`. -/
noncomputable def tangentAppendixClosedEnergyRate (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (s : ℕ) (dw : BoundedContinuousFunction (ℝ × ℝ) ℝ) (u : H (s+2)) (f : H s) : ℝ :=
  2 * tangentAppendixClosedSourceTest d s u f -
    2 * tangentAppendixClosedFullFluxTest d s (tangentHigherPhysicalMultipliers (s+2) d hx hy) u +
    tangentAppendixClosedEnergy (s+1) dw (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1)) u)

set_option maxHeartbeats 1300000 in
/-- The closed spatial expression for the weighted energy rate has the
Appendix A budget with the same explicit `g₀` and `K`. -/
theorem tangent_appendix_closed_energyRate_le (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (ρmax a₀ m₀ η₀ P J₀ M₀ M : ℝ) (hρmax : ρmax < 1)
    (hρ : ∀ z, |d.rho z| ≤ ρmax)
    (ha₀ : 0 < a₀) (hm₀ : 0 < m₀) (hη₀ : 0 < η₀) (hP : 0 < P) (hJ₀ : 0 < J₀)
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ d.a x)
    (hη : ∀ y ∈ Icc (0 : ℝ) 1, η₀ ≤ d.eta y)
    (hm : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, m₀ ≤ d.w z)
    (hπ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, d.p z / d.q z.1 ≤ P)
    (hJ : ∀ x ∈ Icc (0 : ℝ) 1, (∫ y in (0 : ℝ)..1, (d.p (x,y) / d.q x) * (d.w (x,y))⁻¹) ≤ J₀)
    (hM₀ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |d.w z| ≤ M₀)
    (hM : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |partialY (tangentMixedMultiplier d) z| ≤ M)
    (s : ℕ) (u : H (s+2)) (f : H s) (hzero : periodicHigherFibreProjection (s+2) u = 0)
    (B : Fin 9 → ℕ → ℕ → ℝ)
    (hB : ∀ l i j, i + j ≤ s+1 → ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |mixedPartial (i,j) (fun w => tangentCurrentCoefficientVector d w l) z| ≤ B l i j)
    (W τ : ℝ) (hW : 0 ≤ W) (hτ : 0 ≤ τ)
    (hw : ∀ᵐ z ∂rectangleMeasure 1 1, |tangentInverseFibreDensity d z| ≤ W)
    (hwx : ∀ᵐ z ∂rectangleMeasure 1 1, |partialX (tangentInverseFibreDensity d) z| ≤ W)
    (hwy : ∀ᵐ z ∂rectangleMeasure 1 1, |partialY (tangentInverseFibreDensity d) z| ≤ W)
    (dw : BoundedContinuousFunction (ℝ × ℝ) ℝ) (hdw : ∀ᵐ z ∂rectangleMeasure 1 1, dw z ≤ τ) :
    let k := s+1
    let A := tangentAppendixClosedStateNorm k (periodicSobolevHnRestrict 1 1 (Nat.le_succ k) u)
    let D := tangentAppendixClosedGradientNorm k u
    let g₀ := tangentAppendixGradientCoefficient (1 - ρmax) P a₀ m₀ J₀ η₀
    let K := tangentAppendixEnergyCoefficient W (periodicPhysicalPrincipalFluxBound d)
      (tangentPhysicalFluxRemainderBudget k B) (tangentAppendixSourceFactor k) (M₀ * M) τ
    0 < g₀ ∧ tangentAppendixClosedEnergyRate d hx hy s dw u f / 2 + g₀ * D^2 ≤
      K * (A^2 + A * D + (A + D) * ‖f‖) := by
  intro k A D g₀ K
  let v := periodicSobolevHnRestrict 1 1 (Nat.le_succ k) u
  let F := tangentAppendixClosedFullFluxTest d s (tangentHigherPhysicalMultipliers (s+2) d hx hy) u
  let Q := tangentAppendixClosedPrincipalTest d k u
  let H := tangentAppendixClosedSourceTest d s u f
  let P₀ := periodicPhysicalPrincipalFluxBound d
  let R := tangentPhysicalFluxRemainderBudget k B
  let c := tangentAppendixSourceFactor k
  have hp := tangent_appendix_closed_principal_coercivity d hy ρmax a₀ m₀ η₀ P J₀ M₀ M hρmax hρ
    ha₀ hm₀ hη₀ hP hJ₀ ha hη hm hπ hJ hM₀ hM k u hzero
  have hPrincipal : g₀ * D^2 ≤ Q + M₀ * M * (A * D) := hp.2
  have hErr : |F - Q| ≤ W * A * (2 * P₀ * D + R * A) + W * R * A * D :=
    tangent_appendix_closed_flux_error_le d hx hy s u hzero W hW hw hwx hwy B hB
  have hSource : H ≤ 2 * c * W * ‖f‖ * (A+D) := (le_abs_self _).trans
    (abs_tangentAppendixClosedSourceTest_le d hx hy s u f W hW hw hwx hwy)
  have hTime : tangentAppendixClosedEnergy k dw v ≤ τ * A^2 :=
    tangentAppendixClosedEnergy_le_of_weight_le k v dw τ hdw
  have hMprod : 0 ≤ M₀ * M := by
    have h : (0,0) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩
    exact mul_nonneg ((abs_nonneg _).trans (hM₀ _ h)) ((abs_nonneg _).trans (hM _ h))
  have hR : 0 ≤ R := tangentPhysicalFluxRemainderBudget_nonneg_of_jet_bound d hx hy k B hB
  have hP₀ : 0 ≤ P₀ := (norm_nonneg _).trans (norm_periodicPhysicalPrincipalFlux_le d)
  have hRem : -(W * A * (2 * P₀ * D + R * A) + W * R * A * D) ≤ F - Q :=
    (neg_le_neg hErr).trans (neg_abs_le _)
  have rate : tangentAppendixClosedEnergyRate d hx hy s dw u f / 2 + g₀ * D^2 ≤
      (M₀ * M) * A * D + W * A * (2 * P₀ * D + R * A) + W * R * A * D +
        2 * c * W * ‖f‖ * (A + D) + τ * A^2 := by
    change (2 * H - 2 * F + tangentAppendixClosedEnergy k dw v) / 2 + g₀ * D^2 ≤ _
    nlinarith only [hPrincipal, hRem, hSource, hTime, mul_nonneg hτ (sq_nonneg A)]
  exact ⟨hp.1, tangent_appendix_energy_budget_of_terms hW hP₀ hR (Real.sqrt_nonneg _) hMprod hτ
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg _) rate⟩

end DufetelleMath.MathematicalFinance

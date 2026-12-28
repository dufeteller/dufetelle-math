/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicTangentBochner
import DufetelleMath.MathematicalFinance.PeriodicRecalibrationBranch

/-! Fibre projection of the nonlinear price flux and the centered equation. -/

open MeasureTheory Set
open scoped Ring

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private abbrev Z := PeriodicSobolevTimeAlgebra hT s
private abbrev FibrePoint (T : ℝ) := ↥(Icc 0 T) × PeriodicUnitCell

set_option maxHeartbeats 2700000 in
/-- The nonlinear price flux has fibre average exactly `a * P p`
whenever the local variance is constant along each fibre. -/
theorem periodicPriceFibreAverage_physicalPriceFlux
    (a v p : Z (hT := hT) (s := s)) (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (ha : ∀ (tx : FibrePoint T) (y : ℝ),
      PeriodicSobolevTimeAlgebra.evalAlgHom (tx.1, periodicPriceFibreSlice tx.2 y) a =
        PeriodicSobolevTimeAlgebra.evalAlgHom tx a) :
    periodicPriceFibreAverage ((periodicPhysicalPriceCoefficient a v p)*p) =
      a * periodicPriceFibreAverage p := by
  let q := periodicPriceFibreAverage p
  let A := periodicPriceFibreAverage (v*p)
  let c := a * q * A⁻¹ʳ
  have hflux : periodicPhysicalPriceCoefficient a v p * p = c*(v*p) := by
    change (a*v*q*A⁻¹ʳ)*p = (a*q*A⁻¹ʳ)*(v*p)
    ring
  have havg (w : Z (hT := hT) (s := s)) (tx : FibrePoint T) (y : ℝ) :
      PeriodicSobolevTimeAlgebra.evalAlgHom (tx.1, periodicPriceFibreSlice tx.2 y)
        (periodicPriceFibreAverage w) =
      PeriodicSobolevTimeAlgebra.evalAlgHom tx (periodicPriceFibreAverage w) := by
    rw [eval_periodicPriceFibreAverage, eval_periodicPriceFibreAverage]
    rfl
  have hc (tx : FibrePoint T) (y : ℝ) :
      PeriodicSobolevTimeAlgebra.evalAlgHom (tx.1, periodicPriceFibreSlice tx.2 y) c =
        PeriodicSobolevTimeAlgebra.evalAlgHom tx c := by
    simp only [c, map_mul, PeriodicSobolevTimeAlgebra.eval_inverse_of_isUnit _ _ hA,
      ha tx y, q, A, havg]
  rw [hflux, periodicPriceFibreAverage_mul_of_constant_on_fibres c (v*p) hc]
  change a*q*A⁻¹ʳ*A = a*q
  rw [mul_assoc, Ring.inverse_mul_cancel _ hA, mul_one]

private noncomputable abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private noncomputable abbrev μ (T : ℝ) := volume.restrict (Ioc 0 T)

set_option maxHeartbeats 2300000 in
/-- Fibre averaging commutes with the price source map and kills each
spatial term containing a factor derivative. -/
theorem periodicSobolevTimeSourceOperators_fibre (s : ℕ) (i : Fin 4) (u : H (s+2)) :
    periodicHigherFibreProjection s (periodicSobolevTimeSourceOperators s i u) =
      if i = 0 then periodicSobolevTimeSourceOperators s 0 (periodicHigherFibreProjection (s+2) u)
      else 0 := by
  let P := periodicHigherFibreProjection (s+2)
  let Q := periodicHigherFibreProjection (s+1)
  let R := periodicHigherFibreProjection s
  let Dx := periodicSobolevHnDx 1 1 s
  let DX := periodicSobolevHnDx 1 1 (s+1)
  let Dy := periodicSobolevHnDy 1 1 s
  let DY := periodicSobolevHnDy 1 1 (s+1)
  let J := periodicSobolevHnRestrict 1 1 (Nat.le_succ s)
  have hx (v : H (s+1)) : R (Dx v) = Dx (Q v) :=
    DFunLike.congr_fun (periodicHigherFibreProjection_commutes_dx s).symm v
  have hX (v : H (s+2)) : Q (DX v) = DX (P v) :=
    DFunLike.congr_fun (periodicHigherFibreProjection_commutes_dx (s+1)).symm v
  have hy (v : H (s+1)) : R (Dy v) = 0 :=
    DFunLike.congr_fun (periodicHigherFibreProjection_comp_dy_eq_zero s) v
  have hY (v : H (s+2)) : Q (DY v) = 0 :=
    DFunLike.congr_fun (periodicHigherFibreProjection_comp_dy_eq_zero (s+1)) v
  have hj (v : H (s+1)) : R (J v) = J (Q v) :=
    DFunLike.congr_fun (periodicHigherFibreProjection_commutes_restrict (Nat.le_succ s)).symm v
  fin_cases i
  · change R ((1/2 : ℝ) • (Dx (DX u) + J (DX u))) = _
    change R ((1/2 : ℝ) • (Dx (DX u) + J (DX u))) =
      (if (0 : Fin 4) = 0 then periodicSobolevTimeSourceOperators s 0 (P u) else 0)
    rw [ite_eq_left rfl]
    change R ((1/2 : ℝ) • (Dx (DX u) + J (DX u))) =
      (1/2 : ℝ) • (Dx (DX (P u)) + J (DX (P u)))
    rw [map_smul, map_add, hx, hj, hX]
  · rw [ite_eq_right (by decide)]
    change R (Dx (DY u)) = 0
    rw [hx, hY, map_zero]
  · rw [ite_eq_right (by decide)]
    change R ((1/2 : ℝ) • Dy (DY u)) = 0
    rw [map_smul, hy, smul_zero]
  · rw [ite_eq_right (by decide)]
    change R (J (DY u)) = 0
    rw [hj, hY, map_zero]

set_option maxHeartbeats 3400000 in
set_option synthInstance.maxHeartbeats 145000 in
omit [Fact (4 ≤ s)] in
/-- In the Bochner source, the factor average applies only to the price flux. -/
theorem periodicTimeAlgebraSourceOperator_fibre (w : Z (hT := hT) (s := s)) (i : Fin 4) :
    (periodicHigherFibreProjection s).compLpL 2 (μ T) (periodicTimeAlgebraSourceOperator i w) =
      if i = 0 then periodicTimeAlgebraSourceOperator 0 (periodicPriceFibreAverage w) else 0 := by
  let R := periodicHigherFibreProjection s
  let Q := R.compLpL 2 (μ T)
  let D := periodicTimeAlgebraSourceOperator (hT := hT) (s := s)
  let P := periodicHigherFibreProjection (s+2)
  have he := R.coeFn_compLpL (D i w)
  have hv := periodicTimeAlgebraSourceOperator_ae_value w i
  by_cases hi : i = 0
  · subst i
    rw [ite_eq_left rfl]
    apply Lp.ext
    filter_upwards [he, hv, periodicTimeAlgebraSourceOperator_ae_value (periodicPriceFibreAverage w) 0,
      periodicPriceFibreAverage_ae_value w] with t h₁ h₂ h₃ h₄
    change Q (D 0 w) t = D 0 (periodicPriceFibreAverage w) t
    rw [h₁, h₂, h₃, h₄, periodicSobolevTimeSourceOperators_fibre, ite_eq_left rfl]
  · rw [ite_eq_right hi]
    apply Lp.ext
    filter_upwards [he, hv, Lp.coeFn_zero (E := H s) (p := 2) (μ := μ T)] with t h₁ h₂ h₃
    change Q (D i w) t = (0 : Lp (H s) 2 (μ T)) t
    rw [h₁, h₂, h₃]
    exact (periodicSobolevTimeSourceOperators_fibre s i (w.toGraph.val.2 t)).trans (ite_eq_right hi)

set_option maxHeartbeats 3800000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The factor average of the fully nonlinear periodic source is the
scalar price operator applied to `(a + da) * P (p + dp)`. -/
theorem periodicPhysicalNonlinearSource_fibre
    (a v p ρ η b sqrtc da dv dp dρ dη db : Z (hT := hT) (s := s))
    (ha : IsUnit a) (hv : IsUnit v) (hq : IsUnit (periodicPriceFibreAverage p))
    (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (hx : ‖periodicPhysicalRelativePriceIncrements a v p da dv dp 3‖ ≤ 1/2)
    (hconst : ∀ (tx : FibrePoint T) (y : ℝ),
      PeriodicSobolevTimeAlgebra.evalAlgHom (tx.1, periodicPriceFibreSlice tx.2 y) (a+da) =
        PeriodicSobolevTimeAlgebra.evalAlgHom tx (a+da)) :
    (periodicHigherFibreProjection s).compLpL 2 (μ T)
        (periodicPhysicalNonlinearSource a v p ρ η b sqrtc da dv dp dρ dη db) =
      periodicTimeAlgebraSourceOperator 0 ((a+da) * periodicPriceFibreAverage (p+dp)) := by
  let Q := (periodicHigherFibreProjection s).compLpL 2 (μ T)
  let D := periodicTimeAlgebraSourceOperator (hT := hT) (s := s)
  let x := periodicPhysicalRelativePriceIncrements a v p da dv dp
  let C := periodicNormalizedPriceCoefficients (periodicPhysicalPriceCoefficient a v p) sqrtc x
  obtain ⟨hu, hc⟩ := periodicNormalizedPriceCoefficients_fst_eq_physical a v p da dv dp sqrtc ha hv hq hA hx
  change Q (D 0 (C.1 * (p+dp)) + D 1 ((ρ+dρ) * (η+dη) * C.2 * (p+dp)) +
    D 2 ((η+dη)^2 * (p+dp)) - D 3 ((b+db)*(p+dp))) = D 0 ((a+da) * periodicPriceFibreAverage (p+dp))
  simp only [map_sub, map_add, Q, D, periodicTimeAlgebraSourceOperator_fibre]
  simp only [ite_true, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide, ite_false, add_zero, sub_zero]
  rw [show C.1 = periodicPhysicalPriceCoefficient (a+da) (v+dv) (p+dp) from hc,
    periodicPriceFibreAverage_physicalPriceFlux _ _ _ hu hconst]

set_option maxHeartbeats 5500000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The factor average of the centered recalibration equation is the
centered scalar price equation. -/
theorem periodicRecalibration_project
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (K : D →L[ℝ] Fin 5 → Z (hT := hT) (s := s))
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s))
    (u : periodicRenormalizedHigherEnergyGraph hT s) (d : D)
    (ha : IsUnit a) (hv : IsUnit v) (hq : IsUnit (periodicPriceFibreAverage p))
    (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (hzero : Analysis.centeredSourceResidual (periodicRenormalizedRate hT s)
      (periodicSourceOnSumIncrements K a v p ρ η b sqrtc) u d = 0) :
    let δ := periodicSumNormIncrements K (WithLp.toLp 1 (u,d))
    ‖periodicPhysicalRelativePriceIncrements a v p (δ 1) (δ 2) (δ 0) 3‖ ≤ 1/2 →
    (∀ (tx : FibrePoint T) (y : ℝ),
      PeriodicSobolevTimeAlgebra.evalAlgHom (tx.1, periodicPriceFibreSlice tx.2 y) a =
        PeriodicSobolevTimeAlgebra.evalAlgHom tx a) →
    (∀ (tx : FibrePoint T) (y : ℝ),
      PeriodicSobolevTimeAlgebra.evalAlgHom (tx.1, periodicPriceFibreSlice tx.2 y) (a+δ 1) =
        PeriodicSobolevTimeAlgebra.evalAlgHom tx (a+δ 1)) →
    (periodicHigherFibreProjection s).compLpL 2 (μ T) (periodicRenormalizedRate hT s u) =
      periodicTimeAlgebraSourceOperator 0 ((a+δ 1) * periodicPriceFibreAverage (p+δ 0)) -
        periodicTimeAlgebraSourceOperator 0 (a * periodicPriceFibreAverage p) := by
  intro δ hx hconst hconst'
  let N := periodicSourceOnSumIncrements K a v p ρ η b sqrtc
  let Q := (periodicHigherFibreProjection s).compLpL 2 (μ T)
  let S := periodicTimeAlgebraSourceOperator (hT := hT) (s := s)
  let rate := periodicRenormalizedRate hT s
  let z : PeriodicStateDataIncrements hT s D := WithLp.toLp 1 (u,d)
  have hNz : Q (N z) = S 0 ((a+δ 1) * periodicPriceFibreAverage (p+δ 0)) :=
    periodicPhysicalNonlinearSource_fibre a v p ρ η b sqrtc (δ 1) (δ 2) (δ 0) (δ 3) (δ 4) (δ 5)
      ha hv hq hA hx hconst'
  have hN0 : Q (N 0) = S 0 (a * periodicPriceFibreAverage p) := by
    have hb : ‖periodicPhysicalRelativePriceIncrements a v p 0 0 0 3‖ ≤ 1/2 := by
      change ‖periodicRelativePriceIncrements p v a⁻¹ʳ v⁻¹ʳ (periodicPriceFibreAverage p)⁻¹ʳ
        (periodicPriceFibreAverage (v*p))⁻¹ʳ 0 0 0 3‖ ≤ 1/2
      exact norm_periodicRelativePriceIncrements_le_half p v _ _ _ _ 0 0 0 (R := 0)
        (by norm_num) (by simp) (by simp) (by simp) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) 3
    have e : N 0 = periodicPhysicalNonlinearSource a v p ρ η b sqrtc 0 0 0 0 0 0 := by
      change periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc
        (periodicSumNormIncrements K 0) = _
      rw [map_zero]
      rfl
    rw [e]
    simpa only [add_zero] using periodicPhysicalNonlinearSource_fibre a v p ρ η b sqrtc
      0 0 0 0 0 0 ha hv hq hA hb (by simpa only [add_zero] using hconst)
  have e : rate u + N 0 - N z = 0 := hzero
  have he := congrArg Q e
  rw [map_sub, map_add, hNz, hN0, map_zero] at he
  exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp he)

end DufetelleMath.MathematicalFinance

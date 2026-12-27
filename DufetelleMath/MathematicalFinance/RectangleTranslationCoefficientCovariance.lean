/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentFibreTranslation
import DufetelleMath.MathematicalFinance.PeriodicCoefficientLipschitz
import DufetelleMath.MathematicalFinance.PeriodicFibreProjection
import DufetelleMath.MathematicalFinance.PeriodicRectangleTorusTranslation
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import LSV.ContinuousTestTimeTransfer

/-! Covariance of rectangle multiplication and fibre averaging on L². -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped BoundedContinuousFunction ENNReal

namespace DufetelleMath.MathematicalFinance
noncomputable section

private abbrev Torus := UnitAddTorus (Fin 2)
private abbrev ν := (cellMeasure 1).prod (cellMeasure 1)
private abbrev E := ↥(PeriodicRectangleL2 1 1)
private abbrev P (c : ℝ × ℝ) := periodicRectangleRealTranslate zero_lt_one zero_lt_one (normalizedTorusPoint 1 1 c)
private abbrev N := normalizedTorusPoint 1 1

local instance : IsProbabilityMeasure (cellMeasure 1) := ⟨by simp [cellMeasure]⟩

private def continuousCore (f : C(Torus, ℝ)) : E :=
  periodicRectangleRealIsometry zero_lt_one zero_lt_one (ContinuousMap.toLp 2 unitTorusVolume ℝ f)

private theorem dense_continuousCore : DenseRange continuousCore := by
  let I := periodicRectangleRealIsometry zero_lt_one zero_lt_one
  have h : DenseRange (ContinuousMap.toLp 2 unitTorusVolume ℝ : C(Torus, ℝ) →L[ℝ] _) :=
    ContinuousMap.toLp_denseRange ℝ unitTorusVolume ℝ (by norm_num)
  exact I.surjective.denseRange.comp h I.continuous

private theorem continuousCore_ae (f : C(Torus, ℝ)) :
    continuousCore f =ᵐ[ν] fun z => f (N z) := by
  let F := ContinuousMap.toLp 2 unitTorusVolume ℝ f
  let h := normalize_rectangle (Lx := 1) (Ly := 1) zero_lt_one zero_lt_one
  exact (Lp.coeFn_compMeasurePreserving F h).trans
    (h.quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) unitTorusVolume f))

private theorem periodic_continuousCore (f : C(Torus, ℝ)) :
    PeriodicXY (fun z => f (N z)) 1 1 := by
  have ex (x y : ℝ) : N (x + 1,y) = N (x,y) := by
    funext i
    fin_cases i <;> simp [normalizedTorusPoint]
  have ey (x y : ℝ) : N (x,y + 1) = N (x,y) := by
    funext i
    fin_cases i <;> simp [normalizedTorusPoint]
  exact ⟨fun y x => congrArg f (ex x y),fun x y => congrArg f (ey x y)⟩

/-- Coefficient multiplication is transported to the translated coefficient. -/
theorem periodicUnitRectangleTranslate_mul (a : (ℝ × ℝ) →ᵇ ℝ)
    (ha : PeriodicXY a 1 1) (c : ℝ × ℝ) (u : E) :
    P c (Analysis.lpBoundedMultiplier a u) =
      Analysis.lpBoundedMultiplier (periodicCoefficientTranslate c a) (P c u) := by
  let A : E →L[ℝ] E := Analysis.lpBoundedMultiplier a
  let B : E →L[ℝ] E := Analysis.lpBoundedMultiplier (periodicCoefficientTranslate c a)
  have eq := dense_continuousCore.equalizer
    ((P c).continuous.comp A.continuous) (B.continuous.comp (P c).continuous) (g := fun u => P c (A u))
      (h := fun u => B (P c u))
  apply congrFun (eq ?_) u
  funext f
  let g := fun z => f (N z)
  let w := continuousCore f
  have hg : Continuous g := f.continuous.comp (normalizedTorusPoint_continuous 1 1)
  have hp : PeriodicXY g 1 1 := periodic_continuousCore f
  have hw : w =ᵐ[ν] g := continuousCore_ae f
  have hA : A w =ᵐ[ν] fun z => a z * g z :=
    (Analysis.lpBoundedMultiplier_coe a w).trans ((ae_eq_refl a).mul hw)
  have hPA := periodicRectangleRealTranslate_coeFn_of_periodic zero_lt_one zero_lt_one
    (A w) (fun z => a z * g z) (a.continuous.mul hg) (ha.mul hp) hA c
  have hPw := periodicRectangleRealTranslate_coeFn_of_periodic zero_lt_one zero_lt_one
    w g hg hp hw c
  have hBP : B (P c w) =ᵐ[ν] fun z => a (z+c) * g (z+c) :=
    (Analysis.lpBoundedMultiplier_coe (periodicCoefficientTranslate c a) (P c w)).trans
      ((ae_eq_refl _).mul hPw)
  exact Lp.ext (hPA.trans hBP.symm)

/-- Projection onto the fibre-constant fields commutes with rectangle translation. -/
theorem periodicUnitRectangleTranslate_fibreProjection (c : ℝ × ℝ) (u : E) :
    P c (Analysis.l2FibreProjection u) = Analysis.l2FibreProjection (P c u) := by
  let A : E →L[ℝ] E := Analysis.l2FibreProjection
  have eq := dense_continuousCore.equalizer
    ((P c).continuous.comp A.continuous) (A.continuous.comp (P c).continuous)
      (g := fun u => P c (A u)) (h := fun u => A (P c u))
  apply congrFun (eq ?_) u
  funext f
  let g := fun z => f (N z)
  let w := continuousCore f
  let m := liftX (marginal 1 g)
  have hg : Continuous g := f.continuous.comp (normalizedTorusPoint_continuous 1 1)
  have hp : PeriodicXY g 1 1 := periodic_continuousCore f
  have hm : Continuous m := (continuous_parametric_integral_of_continuous
    (μ := volume) (f := fun x y => g (x,y)) hg isCompact_Icc).comp continuous_fst
  have hmp : PeriodicXY m 1 1 := periodic_liftX _ _ _ (periodic_marginal _ _ _ hp.1)
  have hw : w =ᵐ[ν] g := continuousCore_ae f
  have hAw : A w =ᵐ[ν] m := periodicRectangleFibreProjection_coe_of_ae hw
  have hPA := periodicRectangleRealTranslate_coeFn_of_periodic zero_lt_one zero_lt_one
    (A w) m hm hmp hAw c
  have hPw := periodicRectangleRealTranslate_coeFn_of_periodic zero_lt_one zero_lt_one
    w g hg hp hw c
  have hAP := periodicRectangleFibreProjection_coe_of_ae hPw
  have hAP' : A (P c w) =ᵐ[ν] fun z => m (z+c) :=
    hAP.mono fun z hz => hz.trans (marginal_add_shift zero_le_one g hp.2 c z.1)
  exact Lp.ext (hPA.trans hAP'.symm)

end
end DufetelleMath.MathematicalFinance

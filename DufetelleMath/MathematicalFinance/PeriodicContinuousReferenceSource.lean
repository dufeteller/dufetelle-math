/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicPhysicalReference
import DufetelleMath.MathematicalFinance.PeriodicSourceSumNorm

/-! A continuous strong representative of the spatial source at the reference. -/

open MeasureTheory Set LSV
open scoped Ring

namespace DufetelleMath.MathematicalFinance

private abbrev Time (T : ℝ) := ↥(Icc 0 T)
private noncomputable abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private noncomputable abbrev μ (T : ℝ) := volume.restrict (Ioc 0 T)
private abbrev Plane := ℝ × ℝ

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private abbrev Z := PeriodicSobolevTimeAlgebra hT s

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Smooth periodic evaluation with jointly continuous jets determines a
continuous representative of the strong Bochner value. -/
theorem exists_periodicTimeAlgebra_continuous_value_of_smoothEvaluation
    (u : Z (hT := hT) (s := s)) (f : Time T → Plane → ℝ)
    (hf : HigherSpatialJetContinuity (s+2) f) (hp : ∀ t, PeriodicXY (f t) 1 1)
    (he : ∀ tx : Time T × PeriodicUnitCell, PeriodicSobolevTimeAlgebra.evalAlgHom tx u = f tx.1 tx.2.val) :
    ∃ c : C(Time T, H (s+2)), u.toGraph.val.2 =ᵐ[μ T] fun t => c (Analysis.clampTimeInterval hT t) := by
  let smooth (t : Time T) : smoothPeriodicFunctions 1 1 := ⟨f t, hf.smooth t, hp t⟩
  let gt : C(Time T, H (s+2)) := ⟨fun t => smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) (smooth t),
    continuous_smoothPeriodicJet_of_joint_derivatives (s+2) smooth (fun i =>
      (hf.continuous_mixed i.val.1.val i.val.2.val i.prop).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))⟩
  have heq : u = periodicTimeAlgebraOfSmoothFamily (hT := hT) f hf hp := by
    apply PeriodicSobolevTimeAlgebra.ext_eval
    intro tx
    exact (he tx).trans (eval_periodicTimeAlgebraOfSmoothFamily f hf hp tx).symm
  refine ⟨gt, ?_⟩
  rw [heq]
  exact Analysis.clampedContinuousTimeToLp_ae hT gt

private theorem periodic_banachalgebraBinomial_zero (c : ℝ) :
    (Analysis.banachBinomialSeries ℝ (Z (hT := hT) (s := s)) c).sum 0 = 1 := by
  rw [Analysis.banachBinomialSeries_eq_binomialSeries, Algebra.algebraMap_self_apply]
  unfold binomialSeries
  change FormalMultilinearSeries.ofScalarsSum (fun n => Ring.choose c n) 0 = 1
  simp

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 145000 in
private theorem periodicPhysicalSource_zero_eq_referenceFluxes
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s)) :
    let D := periodicTimeAlgebraSourceOperator (hT := hT) (s := s)
    let c := periodicPhysicalPriceCoefficient a v p
    periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc 0 =
      D 0 (c*p) + D 1 ((ρ*η*sqrtc)*p) + D 2 ((η^2)*p) - D 3 (b*p) := by
  intro D c
  have hz : periodicPhysicalRelativePriceIncrements a v p 0 0 0 = 0 := by
    ext i
    fin_cases i <;> simp [periodicPhysicalRelativePriceIncrements, periodicRelativePriceIncrements,
      BanachLSV.relativePriceIncrements]
  have sq : BanachLSV.sqrtOneAdd (𝕂 := ℝ) (0 : Z (hT := hT) (s := s)) = 1 :=
    periodic_banachalgebraBinomial_zero _
  have iq : BanachLSV.invSqrtOneAdd (𝕂 := ℝ) (0 : Z (hT := hT) (s := s)) = 1 :=
    periodic_banachalgebraBinomial_zero _
  change periodicPhysicalNonlinearSource a v p ρ η b sqrtc 0 0 0 0 0 0 = _
  simp [periodicPhysicalNonlinearSource, periodicNormalizedNonlinearSource, BanachLSV.normalizedNonlinearSource,
    BanachLSV.normalizedPriceCoefficients, hz, sq, iq, c, D]

set_option maxHeartbeats 5200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The spatial source at a smooth unit-periodic reference has a
continuous representative in the strong Sobolev source space. -/
theorem exists_periodicPhysicalSource_continuous_reference
    (d : Time T → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+2) d)
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s))
    (hcoeff : ∀ i (tx : Time T × PeriodicUnitCell),
      let w := (![periodicPhysicalPriceCoefficient a v p, p,
        v * (periodicPriceFibreAverage (v*p))⁻¹ʳ - (periodicPriceFibreAverage p)⁻¹ʳ,
        ρ * η * sqrtc, η^2, b] : Fin 6 → Z (hT := hT) (s := s)) i
      PeriodicSobolevTimeAlgebra.evalAlgHom tx w =
        (tangentHigherSmoothCoefficients (d tx.1) (hx tx.1) (hy tx.1) i).val tx.2.val) :
    ∃ g : C(Time T, H s), periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc 0 =ᵐ[μ T]
      fun t => g (Analysis.clampTimeInterval hT t) := by
  let c := periodicPhysicalPriceCoefficient a v p
  let w : Fin 6 → Z (hT := hT) (s := s) := ![c,p,
    v * (periodicPriceFibreAverage (v*p))⁻¹ʳ - (periodicPriceFibreAverage p)⁻¹ʳ, ρ*η*sqrtc, η^2, b]
  let j : Fin 4 → Fin 6 := ![0,3,4,5]
  let f (i : Fin 6) (t : Time T) := (tangentHigherSmoothCoefficients (d t) (hx t) (hy t) i).val
  have hjet (i : Fin 6) : HigherSpatialJetContinuity (s+2) (f i) :=
    ⟨fun t => (tangentHigherSmoothCoefficients (d t) (hx t) (hy t) i).prop.1,
      fun m n hmn => continuous_tangentHigherSmoothCoefficients (s+2) d hx hy hd i m n hmn⟩
  have hper (i : Fin 6) (t : Time T) : PeriodicXY (f i t) 1 1 :=
    (tangentHigherSmoothCoefficients (d t) (hx t) (hy t) i).prop.2
  have repr (i : Fin 4) : ∃ q : C(Time T, H (s+2)), (w (j i) * p).toGraph.val.2 =ᵐ[μ T]
      fun t => q (Analysis.clampTimeInterval hT t) := by
    apply exists_periodicTimeAlgebra_continuous_value_of_smoothEvaluation _
      (fun t z => f (j i) t z * f 1 t z) ((hjet (j i)).mul (hjet 1))
      (fun t => (hper (j i) t).mul (hper 1 t))
    intro tx
    have h₁ : PeriodicSobolevTimeAlgebra.evalAlgHom tx (w (j i)) = f (j i) tx.1 tx.2.val := hcoeff (j i) tx
    have h₂ : PeriodicSobolevTimeAlgebra.evalAlgHom tx p = f 1 tx.1 tx.2.val := hcoeff 1 tx
    rw [map_mul,h₁,h₂]
  choose q hq using repr
  let D := periodicTimeAlgebraSourceOperator (hT := hT) (s := s)
  let S := periodicSobolevTimeSourceOperators s
  let g (i : Fin 4) := ContinuousLinearMap.compLeftContinuous ℝ (Time T) (S i) (q i)
  refine ⟨g 0 + g 1 + g 2 - g 3, ?_⟩
  rw [periodicPhysicalSource_zero_eq_referenceFluxes]
  have eq (i : Fin 4) : D i (w (j i)*p) =ᵐ[μ T] fun t => g i (Analysis.clampTimeInterval hT t) := by
    filter_upwards [periodicTimeAlgebraSourceOperator_ae_value (w (j i)*p) i, hq i]
      with t ht ht'
    exact ht.trans (congrArg (S i) ht')
  let A := D 0 (w (j 0)*p)
  let B := D 1 (w (j 1)*p)
  let C := D 2 (w (j 2)*p)
  let F := D 3 (w (j 3)*p)
  have hA : ⇑(A+B+C-F) =ᵐ[μ T] (((A : ℝ → H s)+B)+C)-F :=
    (Lp.coeFn_sub _ _).trans (((Lp.coeFn_add _ _).trans
      ((Lp.coeFn_add A B).add Filter.EventuallyEq.rfl)).sub Filter.EventuallyEq.rfl)
  exact hA.trans ((((eq 0).add (eq 1)).add (eq 2)).sub (eq 3))

end DufetelleMath.MathematicalFinance

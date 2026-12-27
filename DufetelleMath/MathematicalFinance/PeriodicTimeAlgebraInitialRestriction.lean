/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicTangentBochner
import Foundations.Analysis.InitialIntervalGraphRestriction

/-! Locality of the periodic coefficients and spatial source under restriction in time. -/

open MeasureTheory Set
open scoped Ring

namespace DufetelleMath.MathematicalFinance

private abbrev Time (T : ℝ) := ↥(Icc 0 T)
private noncomputable abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private noncomputable abbrev μ (T : ℝ) := volume.restrict (Ioc 0 T)

variable {τ T : ℝ} {hτ : 0 ≤ τ} {hT : 0 ≤ T} {s : ℕ}

/-- The canonical inclusion of the shorter closed time interval. -/
def periodicShortTimeInclusion (hτT : τ ≤ T) : C(Time τ, Time T) :=
  ⟨fun t => ⟨t.val, ⟨t.prop.1,t.prop.2.trans hτT⟩⟩, continuous_subtype_val.subtype_mk _⟩

set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- The continuous trace and strong Bochner value of the algebra element
both restrict to the same initial time interval. -/
noncomputable def periodicTimeAlgebraInitialRestrictionValue (hτT : τ ≤ T)
    (w : PeriodicSobolevTimeAlgebra hT s) : PeriodicSobolevTimeAlgebra hτ s := by
  let j := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  let i := periodicShortTimeInclusion hτT
  let tr := w.toGraph.val.1.comp i
  let wτ := Analysis.initialIntervalLpRestriction (H (s+2)) hτT w.toGraph.val.2
  refine ⟨⟨(tr,wτ),(Analysis.mem_timeContinuousImageGraph_iff hτ j tr wτ).mpr ?_⟩⟩
  have he := (Analysis.mem_timeContinuousImageGraph_iff hT j _ _).mp w.toGraph.prop
  have hwτ := Analysis.initialIntervalLpRestriction_ae hτT w.toGraph.val.2
  have hμ : μ τ ≤ μ T := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hτT)
  filter_upwards [ae_mono hμ he,hwτ,ae_restrict_mem (μ := volume) (s := Ioc 0 τ) measurableSet_Ioc]
    with t ht htτ htI
  have hi : i (Analysis.clampTimeInterval hτ t) = Analysis.clampTimeInterval hT t := by
    rw [Analysis.clampTimeInterval_apply_of_mem hτ (Ioc_subset_Icc_self htI),
      Analysis.clampTimeInterval_apply_of_mem hT ⟨htI.1.le,htI.2.trans hτT⟩]
    rfl
  change w.toGraph.val.1 (i (Analysis.clampTimeInterval hτ t)) = j (wτ t)
  rw [hi,ht,htτ]

variable [Fact (4 ≤ s)]

/-- Evaluation after restriction is evaluation on the original cylinder at
the unchanged time and spatial point. -/
theorem eval_periodicTimeAlgebraInitialRestrictionValue (hτT : τ ≤ T)
    (w : PeriodicSobolevTimeAlgebra hT s) (t : Time τ) (z : PeriodicUnitCell) :
    PeriodicSobolevTimeAlgebra.evalAlgHom (t,z)
      (periodicTimeAlgebraInitialRestrictionValue (hτ := hτ) hτT w) =
        PeriodicSobolevTimeAlgebra.evalAlgHom (periodicShortTimeInclusion hτT t,z) w := rfl

set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Initial restriction preserves the algebra operations on coefficient paths. -/
noncomputable def periodicTimeAlgebraInitialRestriction (hτT : τ ≤ T) :
    PeriodicSobolevTimeAlgebra hT s →ₐ[ℝ] PeriodicSobolevTimeAlgebra hτ s where
  toFun := periodicTimeAlgebraInitialRestrictionValue hτT
  map_one' := by
    apply PeriodicSobolevTimeAlgebra.ext_eval
    intro ⟨t,z⟩
    rw [eval_periodicTimeAlgebraInitialRestrictionValue,map_one,map_one]
  map_zero' := by
    apply PeriodicSobolevTimeAlgebra.ext_eval
    intro ⟨t,z⟩
    rw [eval_periodicTimeAlgebraInitialRestrictionValue,map_zero,map_zero]
  map_add' u v := by
    apply PeriodicSobolevTimeAlgebra.ext_eval
    intro ⟨t,z⟩
    rw [map_add,eval_periodicTimeAlgebraInitialRestrictionValue, map_add,
      eval_periodicTimeAlgebraInitialRestrictionValue,eval_periodicTimeAlgebraInitialRestrictionValue]
  map_mul' u v := by
    apply PeriodicSobolevTimeAlgebra.ext_eval
    intro ⟨t,z⟩
    rw [map_mul,eval_periodicTimeAlgebraInitialRestrictionValue,map_mul,
      eval_periodicTimeAlgebraInitialRestrictionValue,eval_periodicTimeAlgebraInitialRestrictionValue]
  commutes' c := by
    apply PeriodicSobolevTimeAlgebra.ext_eval
    intro ⟨t,z⟩
    rw [eval_periodicTimeAlgebraInitialRestrictionValue,AlgHom.commutes,AlgHom.commutes]

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The spatial source operator commutes with the time restriction. -/
theorem periodicTimeAlgebraSourceOperator_initialRestriction
    (hτT : τ ≤ T) (w : PeriodicSobolevTimeAlgebra hT s) (i : Fin 4) :
    periodicTimeAlgebraSourceOperator (hT := hτ) i (periodicTimeAlgebraInitialRestriction hτT w) =
      Analysis.initialIntervalLpRestriction (H s) hτT (periodicTimeAlgebraSourceOperator i w) := by
  let wτ := periodicTimeAlgebraInitialRestriction (hτ := hτ) hτT w
  let f := periodicTimeAlgebraSourceOperator i w
  have hμ : μ τ ≤ μ T := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hτT)
  have h := Analysis.initialIntervalLpRestriction_ae hτT w.toGraph.val.2
  apply Lp.ext
  filter_upwards [periodicTimeAlgebraSourceOperator_ae_value wτ i,
    ae_mono hμ (periodicTimeAlgebraSourceOperator_ae_value w i),
    Analysis.initialIntervalLpRestriction_ae hτT f,h] with t ht hTt hft hwt
  have hw : wτ.toGraph.val.2 t = w.toGraph.val.2 t := hwt
  exact ht.trans ((congrArg (periodicSobolevTimeSourceOperators s i) hw).trans (hTt.symm.trans hft.symm))


/-- The shorter time algebra inherits the same normalization of the two
Sobolev coordinates, so the restriction is contractive. -/
theorem norm_periodicTimeAlgebraInitialRestriction_apply_le (hτT : τ ≤ T)
    (w : PeriodicSobolevTimeAlgebra hT s) :
    ‖periodicTimeAlgebraInitialRestriction (hτ := hτ) hτT w‖ ≤ ‖w‖ := by
  let C := (4 : ℝ) * (2 : ℝ)^(s+2)
  let tr := w.toGraph.val.1
  let u := w.toGraph.val.2
  let i := periodicShortTimeInclusion hτT
  let Ru := Analysis.initialIntervalLpRestriction (H (s+2)) hτT u
  have htr : ‖tr.comp i‖ ≤ ‖tr‖ := (ContinuousMap.norm_le _ (norm_nonneg tr)).mpr
    (fun t => tr.norm_coe_le_norm (i t))
  have hu : ‖Ru‖ ≤ ‖u‖ := Analysis.norm_initialIntervalLpRestriction_apply_le hτT u
  change C * (‖tr.comp i‖ + ‖Ru‖) ≤ C * (‖tr‖ + ‖u‖)
  exact mul_le_mul_of_nonneg_left (add_le_add htr hu) (by positivity)

/-- Restricting time commutes with the physical factor average. -/
theorem periodicTimeAlgebraInitialRestriction_fibreAverage (hτT : τ ≤ T)
    (w : PeriodicSobolevTimeAlgebra hT s) :
    periodicTimeAlgebraInitialRestriction (hτ := hτ) hτT (periodicPriceFibreAverage w) =
      periodicPriceFibreAverage (periodicTimeAlgebraInitialRestriction hτT w) := by
  let R : PeriodicSobolevTimeAlgebra hT s →ₐ[ℝ] PeriodicSobolevTimeAlgebra hτ s :=
    periodicTimeAlgebraInitialRestriction hτT
  apply PeriodicSobolevTimeAlgebra.ext_eval
  intro ⟨t,z⟩
  have he (f : PeriodicSobolevTimeAlgebra hT s) (q : PeriodicUnitCell) :
      PeriodicSobolevTimeAlgebra.evalAlgHom (t,q) (R f) =
        PeriodicSobolevTimeAlgebra.evalAlgHom (periodicShortTimeInclusion hτT t,q) f :=
    eval_periodicTimeAlgebraInitialRestrictionValue hτT f t q
  change PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) (R (periodicPriceFibreAverage w)) =
    PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) (periodicPriceFibreAverage (R w))
  simp only [he,eval_periodicPriceFibreAverage]

/-- Inverting a unit and restricting the coefficient in time commute. -/
theorem periodicTimeAlgebraInitialRestriction_inverse (hτT : τ ≤ T)
    (w : PeriodicSobolevTimeAlgebra hT s) (hw : IsUnit w) :
    periodicTimeAlgebraInitialRestriction (hτ := hτ) hτT w⁻¹ʳ =
      (periodicTimeAlgebraInitialRestriction hτT w)⁻¹ʳ := by
  let R : PeriodicSobolevTimeAlgebra hT s →ₐ[ℝ] PeriodicSobolevTimeAlgebra hτ s :=
    periodicTimeAlgebraInitialRestriction hτT
  have hw' : IsUnit (R w) := hw.map R.toMonoidHom
  have he : R w * R w⁻¹ʳ = 1 := by rw [← map_mul,Ring.mul_inverse_cancel _ hw,map_one]
  change R w⁻¹ʳ = (R w)⁻¹ʳ
  calc
    _ = (R w)⁻¹ʳ * (R w * R w⁻¹ʳ) := by rw [← mul_assoc,Ring.inverse_mul_cancel _ hw',one_mul]
    _ = _ := by rw [he,mul_one]

/-- Restriction commutes with the chosen positive square root and its
inverse for the normalized perturbations in the unit ball. -/
theorem periodicTimeAlgebraInitialRestriction_fractionalPowers (hτT : τ ≤ T)
    (w : PeriodicSobolevTimeAlgebra hT s) (hw : ‖w‖ < 1) :
    let R : PeriodicSobolevTimeAlgebra hT s →ₐ[ℝ] PeriodicSobolevTimeAlgebra hτ s :=
    periodicTimeAlgebraInitialRestriction hτT
    R (PeriodicSobolevTimeAlgebra.sqrtOneAdd w) = PeriodicSobolevTimeAlgebra.sqrtOneAdd (R w) ∧
      R (PeriodicSobolevTimeAlgebra.invSqrtOneAdd w) = PeriodicSobolevTimeAlgebra.invSqrtOneAdd (R w) := by
  intro R
  have hR : ‖R w‖ < 1 := (norm_periodicTimeAlgebraInitialRestriction_apply_le hτT w).trans_lt hw
  have he (t : Time τ) (z : PeriodicUnitCell) (f : PeriodicSobolevTimeAlgebra hT s) :
      PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) (R f) =
        PeriodicSobolevTimeAlgebra.evalAlgHom (periodicShortTimeInclusion hτT t,z) f :=
    eval_periodicTimeAlgebraInitialRestrictionValue hτT f t z
  constructor
  · apply PeriodicSobolevTimeAlgebra.ext_eval
    intro ⟨t,z⟩
    rw [he, (PeriodicSobolevTimeAlgebra.eval_fractionalPowers (periodicShortTimeInclusion hτT t,z) w hw).1,
      (PeriodicSobolevTimeAlgebra.eval_fractionalPowers (t,z) (R w) hR).1, he]
  · apply PeriodicSobolevTimeAlgebra.ext_eval
    intro ⟨t,z⟩
    rw [he, (PeriodicSobolevTimeAlgebra.eval_fractionalPowers (periodicShortTimeInclusion hτT t,z) w hw).2,
      (PeriodicSobolevTimeAlgebra.eval_fractionalPowers (t,z) (R w) hR).2, he]


set_option maxHeartbeats 2600000 in
/-- The diagonal coefficient and the normalized square root restrict as
algebra elements on the half ball of relative increments. -/
theorem periodicNormalizedPriceCoefficients_initialRestriction (hτT : τ ≤ T)
    (c sqrtc : PeriodicSobolevTimeAlgebra hT s) (x : Fin 4 → PeriodicSobolevTimeAlgebra hT s)
    (hx : ∀ i, ‖x i‖ ≤ 1/2) :
    let R : PeriodicSobolevTimeAlgebra hT s →ₐ[ℝ] PeriodicSobolevTimeAlgebra hτ s :=
      periodicTimeAlgebraInitialRestriction hτT
    let C := periodicNormalizedPriceCoefficients c sqrtc x
    let Cτ := periodicNormalizedPriceCoefficients (R c) (R sqrtc) (fun i => R (x i))
    R C.1 = Cτ.1 ∧ R C.2 = Cτ.2 := by
  intro R C Cτ
  have hu := (PeriodicSobolevTimeAlgebra.isUnit_one_add_and_norm_inverse_le (x 3) (hx 3)).1
  have hi : R ((1 + x 3)⁻¹ʳ) = (R (1 + x 3))⁻¹ʳ := periodicTimeAlgebraInitialRestriction_inverse hτT _ hu
  have hr (i : Fin 4) :
      R (BanachLSV.sqrtOneAdd (𝕂 := ℝ) (x i)) = BanachLSV.sqrtOneAdd (𝕂 := ℝ) (R (x i)) :=
    (periodicTimeAlgebraInitialRestriction_fractionalPowers (hτ := hτ) hτT (x i) ((hx i).trans_lt (by norm_num))).1
  have hri : R (BanachLSV.invSqrtOneAdd (𝕂 := ℝ) (x 3)) = BanachLSV.invSqrtOneAdd (𝕂 := ℝ) (R (x 3)) :=
    (periodicTimeAlgebraInitialRestriction_fractionalPowers (hτ := hτ) hτT (x 3) ((hx 3).trans_lt (by norm_num))).2
  constructor
  · simp only [C,Cτ,periodicNormalizedPriceCoefficients,BanachLSV.normalizedPriceCoefficients,
      map_mul,hi,map_add,map_one]
  · simp only [C,Cτ,periodicNormalizedPriceCoefficients,BanachLSV.normalizedPriceCoefficients,map_mul,hr,hri]

set_option maxHeartbeats 2700000 in
/-- The normalized source on the shorter interval agrees with the
restriction of the full Bochner source. -/
theorem periodicNormalizedNonlinearSource_initialRestriction (hτT : τ ≤ T)
    (p ρ η b c sqrtc : PeriodicSobolevTimeAlgebra hT s) (x : Fin 4 → PeriodicSobolevTimeAlgebra hT s)
    (hx : ∀ i, ‖x i‖ ≤ 1/2) :
    let R : PeriodicSobolevTimeAlgebra hT s →ₐ[ℝ] PeriodicSobolevTimeAlgebra hτ s :=
      periodicTimeAlgebraInitialRestriction hτT
    Analysis.initialIntervalLpRestriction (H s) hτT (periodicNormalizedNonlinearSource p ρ η b c sqrtc x) =
      periodicNormalizedNonlinearSource (R p) (R ρ) (R η) (R b) (R c) (R sqrtc) (fun i => R (x i)) := by
  intro R
  let C := periodicNormalizedPriceCoefficients c sqrtc x
  let Cτ := periodicNormalizedPriceCoefficients (R c) (R sqrtc) (fun i => R (x i))
  let D := periodicTimeAlgebraSourceOperator (hT := hT) (s := s)
  let Dτ := periodicTimeAlgebraSourceOperator (hT := hτ) (s := s)
  let Rlp := Analysis.initialIntervalLpRestriction (H s) hτT
  have hc : R C.1 = Cτ.1 ∧ R C.2 = Cτ.2 := periodicNormalizedPriceCoefficients_initialRestriction hτT c sqrtc x hx
  have hd (i : Fin 4) (f : PeriodicSobolevTimeAlgebra hT s) : Rlp (D i f) = Dτ i (R f) :=
    (periodicTimeAlgebraSourceOperator_initialRestriction hτT f i).symm
  change Rlp (D 0 (C.1*p) + D 1 (ρ*η*C.2*p) + D 2 (η^2*p) - D 3 (b*p)) =
    Dτ 0 (Cτ.1 * R p) + Dτ 1 (R ρ * R η * Cτ.2 * R p) + Dτ 2 ((R η)^2 * R p) - Dτ 3 (R b * R p)
  simp only [map_add,map_sub,hd,map_mul,map_pow,hc.1,hc.2]

set_option maxHeartbeats 3000000 in
/-- The physical quotient and the four relative increments commute with
time restriction when the reference denominators are algebra units. -/
theorem periodicPhysicalNonlinearSource_initialRestriction (hτT : τ ≤ T)
    (a v p ρ η b sqrtc da dv dp dρ dη db : PeriodicSobolevTimeAlgebra hT s)
    (ha : IsUnit a) (hv : IsUnit v) (hq : IsUnit (periodicPriceFibreAverage p))
    (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (hx : ∀ i, ‖periodicPhysicalRelativePriceIncrements a v p da dv dp i‖ ≤ 1/2) :
    let R : PeriodicSobolevTimeAlgebra hT s →ₐ[ℝ] PeriodicSobolevTimeAlgebra hτ s :=
      periodicTimeAlgebraInitialRestriction hτT
    Analysis.initialIntervalLpRestriction (H s) hτT
      (periodicPhysicalNonlinearSource a v p ρ η b sqrtc da dv dp dρ dη db) =
      periodicPhysicalNonlinearSource (R a) (R v) (R p) (R ρ) (R η) (R b) (R sqrtc)
        (R da) (R dv) (R dp) (R dρ) (R dη) (R db) := by
  intro R
  let P := periodicPriceFibreAverage (hT := hT) (s := s)
  let Pτ := periodicPriceFibreAverage (hT := hτ) (s := s)
  have hp (f : PeriodicSobolevTimeAlgebra hT s) : R (P f) = Pτ (R f) :=
    periodicTimeAlgebraInitialRestriction_fibreAverage hτT f
  have hi (f : PeriodicSobolevTimeAlgebra hT s) (hf : IsUnit f) : R f⁻¹ʳ = (R f)⁻¹ʳ :=
    periodicTimeAlgebraInitialRestriction_inverse hτT f hf
  have hiq : R (P p)⁻¹ʳ = (Pτ (R p))⁻¹ʳ := by rw [hi _ hq,hp]
  have hiA : R (P (v*p))⁻¹ʳ = (Pτ (R v*R p))⁻¹ʳ := by rw [hi _ hA,hp,map_mul]
  have hc : R (periodicPhysicalPriceCoefficient a v p) = periodicPhysicalPriceCoefficient (R a) (R v) (R p) := by
    change R (a*v*P p*(P (v*p))⁻¹ʳ) = R a*R v*Pτ (R p)*(Pτ (R v*R p))⁻¹ʳ
    simp only [map_mul,hp,hiA]
  let x := periodicPhysicalRelativePriceIncrements a v p da dv dp
  let xτ := periodicPhysicalRelativePriceIncrements (R a) (R v) (R p) (R da) (R dv) (R dp)
  have hxτ : (fun i => R (x i)) = xτ := by
    funext i
    fin_cases i
    · change R (da * a⁻¹ʳ) = R da * (R a)⁻¹ʳ
      rw [map_mul,hi _ ha]
    · change R (dv * v⁻¹ʳ) = R dv * (R v)⁻¹ʳ
      rw [map_mul,hi _ hv]
    · change R (P dp * (P p)⁻¹ʳ) = Pτ (R dp) * (Pτ (R p))⁻¹ʳ
      rw [map_mul,hp,hiq]
    · change R ((P ((v+dv)*(p+dp)) - P (v*p)) * (P (v*p))⁻¹ʳ) =
        (Pτ ((R v+R dv)*(R p+R dp)) - Pτ (R v*R p)) * (Pτ (R v*R p))⁻¹ʳ
      simp only [map_mul,map_add,map_sub,hp,hiA]

  have he := periodicNormalizedNonlinearSource_initialRestriction (hτ := hτ) hτT
    (p+dp) (ρ+dρ) (η+dη) (b+db) (periodicPhysicalPriceCoefficient a v p) sqrtc x hx
  change Analysis.initialIntervalLpRestriction (H s) hτT
      (periodicNormalizedNonlinearSource (p+dp) (ρ+dρ) (η+dη) (b+db) (periodicPhysicalPriceCoefficient a v p) sqrtc x) = _
  simpa only [R,periodicPhysicalNonlinearSource,map_add,hc,hxτ] using he

end DufetelleMath.MathematicalFinance

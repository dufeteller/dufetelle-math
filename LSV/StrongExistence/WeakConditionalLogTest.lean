/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalConditionalLogJets
import LSV.StrongExistence.PeriodicWeakClassicalTests

/-! The weak equation tested by the logarithm of the classical
conditional density, including the initial pairing. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly)

/-- The weak solution can be tested by (β log(p₂/q)) using the exact
classical regularity of the comparator. There is no boundedness or
strict positivity requirement on the weak density. -/
theorem weak_conditionalLog_test (hT : 0 ≤ T) (hx : 0 < Lx) (hy : 0 < Ly)
    (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    (hD : ∀ t ∈ Icc 0 T, Continuous (fun z => p₂.temporalDerivative (t,z)) ∧
      PeriodicXY (fun z => p₂.temporalDerivative (t,z)) Lx Ly)
    {p₁ : ℝ × (ℝ × ℝ) → ℝ} {p₀ : ℝ × ℝ → ℝ} {W : Fin 6 → ℝ × (ℝ × ℝ) → ℝ}
    (hw : TestsPeriodicForward T Lx Ly p₁ p₀ W)
    (hp₁ : Integrable p₁ (activeRectMeasure T Lx Ly))
    (hp₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (hW : ∀ j, Integrable (W j) (activeRectMeasure T Lx Ly))
    (β : scalarCompactTests) (hβT : β T=0) :
    periodicForwardPairing T Lx Ly p₁ p₀ W
      (fun w => deriv (β : ℝ → ℝ) w.1*p₂.conditionalLog w+β w.1*p₂.conditionalLogTimeDerivative w)
      (fun j w => β w.1*spatialTestJet (fun z => p₂.conditionalLog (w.1,z)) j w.2)
      (fun z => β 0*p₂.conditionalLog (0,z))=0 := by
  let F := fun w : ℝ × (ℝ × ℝ) => β w.1*p₂.conditionalLog w
  let D := fun w : ℝ × (ℝ × ℝ) =>
    deriv (β : ℝ → ℝ) w.1*p₂.conditionalLog w+β w.1*p₂.conditionalLogTimeDerivative w
  have cβ : Continuous (β : ℝ → ℝ) := β.property.1.continuous
  have cβ' : Continuous (deriv (β : ℝ → ℝ)) := β.property.1.continuous_deriv (by simp)
  have hc : ContinuousOn D (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) :=
    ((cβ'.comp continuous_fst).continuousOn.mul (p₂.continuousOn_conditionalLog hT hx.le hy)).add
      ((cβ.comp continuous_fst).continuousOn.mul (p₂.continuousOn_conditionalLogTimeDerivative hT hx.le hy))
  have hs t (ht : t ∈ Icc 0 T) := p₂.conditionalLog_regular hy t ht
  have hD₁ t (ht : t ∈ Icc 0 T) :=
    p₂.conditionalLogTimeDerivative_regular hy t ht (hD t ht).1 (hD t ht).2
  have hper t (ht : t ∈ Icc 0 T) : PeriodicXY (fun z => F (t,z)) Lx Ly := by
    constructor
    · intro y x
      exact congrArg (fun v => β t*v) ((hs t ht).2.1 y x)
    · intro x y
      exact congrArg (fun v => β t*v) ((hs t ht).2.2 x y)
  have hDs t (ht : t ∈ Icc 0 T) : Continuous (fun z => D (t,z)) ∧
      PeriodicXY (fun z => D (t,z)) Lx Ly := by
    refine ⟨((continuous_const (y := deriv (β : ℝ → ℝ) t)).mul (hs t ht).1.continuous).add
      ((continuous_const (y := β t)).mul (hD₁ t ht).1),?_⟩
    constructor
    · intro y x
      exact congrArg₂ (fun u v => deriv (β : ℝ → ℝ) t*u+β t*v)
        ((hs t ht).2.1 y x) ((hD₁ t ht).2.1 y x)
    · intro x y
      exact congrArg₂ (fun u v => deriv (β : ℝ → ℝ) t*u+β t*v)
        ((hs t ht).2.2 x y) ((hD₁ t ht).2.2 x y)
  have hJet (j : Fin 6) :
      ContinuousOn (fun w : ℝ × (ℝ × ℝ) => spatialTestJet (fun z => F (w.1,z)) j w.2)
        (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := by
    apply ((cβ.comp continuous_fst).continuousOn.mul (p₂.continuousOn_conditionalLog_jets hT hx.le hy hj j)).congr
    intro w hw
    exact spatialTestJet_c2_const_mul (β w.1) _ (hs w.1 hw.1).1 j w.2
  have hd t (ht : t ∈ Ioo 0 T) z (hz : z ∈ Icc 0 Lx ×ˢ Icc 0 Ly) :
      HasDerivAt (fun s => F (s,z)) (D (t,z)) t :=
    (((β.property.1.differentiable (by simp)) t).hasDerivAt.mul
      (p₂.conditionalLog_hasDerivAt hy ht hz))
  have hh := hw.classical_test hT hx hy hp₁ hp₀ hW F D hc
    (fun t ht => (contDiff_const (c := β t)).mul (hs t ht).1) hper hDs hJet hd
    (fun z _ => by change β T*p₂.conditionalLog (T,z)=0; rw [hβT,zero_mul])
  have he (j : Fin 6) : (fun w : ℝ × (ℝ × ℝ) => spatialTestJet (fun z => F (w.1,z)) j w.2) =ᵐ[
      activeRectMeasure T Lx Ly] fun w => β w.1*spatialTestJet (fun z => p₂.conditionalLog (w.1,z)) j w.2 :=
    (active_rect_ae_cylinder T Lx Ly).mono (fun w hw => spatialTestJet_c2_const_mul (β w.1) _ (hs w.1 hw.1).1 j w.2)
  have hhJ : (∑ j, ∫ w, spatialTestJet (fun z => F (w.1,z)) j w.2*W j w ∂activeRectMeasure T Lx Ly) =
      ∑ j, ∫ w, (β w.1*spatialTestJet (fun z => p₂.conditionalLog (w.1,z)) j w.2)*W j w
        ∂activeRectMeasure T Lx Ly := by
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    exact (he j).mono (fun w hw => congrArg (fun v => v*W j w) hw)
  unfold periodicForwardPairing at hh ⊢
  rw [← hhJ]
  exact hh

/-- With the common price marginal, the time derivative of the logarithmic
test only pairs the classical forward equation divided by its own density.
The scalar correction has zero integral, including when the weak density
vanishes on part of the cylinder. -/
theorem weak_conditionalLog_test_common_price (hT : 0 ≤ T) (hx : 0 < Lx) (hy : 0 < Ly)
    (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    (hD : ∀ t ∈ Icc 0 T, Continuous (fun z => p₂.temporalDerivative (t,z)) ∧
      PeriodicXY (fun z => p₂.temporalDerivative (t,z)) Lx Ly)
    {p₁ : ℝ × (ℝ × ℝ) → ℝ} {p₀ : ℝ × ℝ → ℝ} {W : Fin 6 → ℝ × (ℝ × ℝ) → ℝ}
    (hw : TestsPeriodicForward T Lx Ly p₁ p₀ W)
    (hp₁ : Integrable p₁ (activeRectMeasure T Lx Ly))
    (hp₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (hW : ∀ j, Integrable (W j) (activeRectMeasure T Lx Ly))
    (hq : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ x ∂volume.restrict (Icc 0 Lx),
      marginal Ly (fun z => p₁ (t,z)) x=p₂.price (t,x))
    (β : scalarCompactTests) (hβT : β T=0) :
    periodicForwardPairing T Lx Ly p₁ p₀ W
      (fun w => deriv (β : ℝ → ℝ) w.1*p₂.conditionalLog w+
        β w.1*(p₂.temporalDerivative w/p₂.density w))
      (fun j w => β w.1*spatialTestJet (fun z => p₂.conditionalLog (w.1,z)) j w.2)
      (fun z => β 0*p₂.conditionalLog (0,z))=0 := by
  let Q := fun w : ℝ × (ℝ × ℝ) => p₂.priceTimeDerivative (w.1,w.2.1)/p₂.price (w.1,w.2.1)
  let D := fun w : ℝ × (ℝ × ℝ) => p₂.temporalDerivative w/p₂.density w
  let U := fun w : ℝ × (ℝ × ℝ) => deriv (β : ℝ → ℝ) w.1*p₂.conditionalLog w+β w.1*D w
  let Z := fun w : ℝ × (ℝ × ℝ) => β w.1*Q w
  let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  have cβ : Continuous (β : ℝ → ℝ) := β.property.1.continuous
  have cβ' : Continuous (deriv (β : ℝ → ℝ)) := β.property.1.continuous_deriv (by simp)
  have cq : ContinuousOn p₂.price (Icc 0 T ×ˢ Icc 0 Lx) :=
    continuousOn_marginal_cylinder hT hx.le hy.le _ p₂.continuous_density
  have cqD : ContinuousOn p₂.priceTimeDerivative (Icc 0 T ×ˢ Icc 0 Lx) :=
    continuousOn_marginal_cylinder hT hx.le hy.le _ p₂.continuous_temporalDerivative
  have cQ : ContinuousOn Q S :=
    (cqD.div cq (fun w hw' => (p₂.price_pos hy w.1 hw'.1 w.2).ne')).comp
      (continuous_fst.prodMk continuous_snd.fst).continuousOn (fun _ hw' => ⟨hw'.1,hw'.2.1⟩)
  have cD : ContinuousOn D S := p₂.continuous_temporalDerivative.div p₂.continuous_density
    (fun w hw' => (p₂.positive w.1 hw'.1 w.2).ne')
  have cU : ContinuousOn U S :=
    ((cβ'.comp continuous_fst).continuousOn.mul (p₂.continuousOn_conditionalLog hT hx.le hy)).add
      ((cβ.comp continuous_fst).continuousOn.mul cD)
  have cZ : ContinuousOn Z S := (cβ.comp continuous_fst).continuousOn.mul cQ
  have iU := integrable_cylinder_continuousOn_mul cU hp₁
  have iZ := integrable_cylinder_continuousOn_mul cZ hp₁
  have ht : ∀ᵐ t ∂activeTimeMeasure T, t ∈ Ioo 0 T := by
    rw [activeTimeMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hzero : (∫ w, Z w*p₁ w ∂activeRectMeasure T Lx Ly)=0 := by
    rw [activeRectMeasure,integral_prod _ iZ]
    apply integral_eq_zero_of_ae
    filter_upwards [hq,ht,hp₁.prod_right_ae] with t hqt htt hpt
    change (∫ z, (β t*Q (t,z))*p₁ (t,z) ∂rectangleMeasure Lx Ly)=0
    simp_rw [mul_assoc]
    rw [integral_const_mul,p₂.conditionalLog_scalar_pairing_zero hx.le hy htt _ hpt hqt,mul_zero]
  have htest := p₂.weak_conditionalLog_test hT hx hy hj hD hw hp₁ hp₀ hW β hβT
  have hdiff : (fun w : ℝ × (ℝ × ℝ) => (deriv (β : ℝ → ℝ) w.1*p₂.conditionalLog w+
      β w.1*p₂.conditionalLogTimeDerivative w)*p₁ w) = fun w => U w*p₁ w-Z w*p₁ w := by
    funext w
    dsimp only [U,D,Z,Q,conditionalLogTimeDerivative]
    ring
  unfold periodicForwardPairing at htest ⊢
  rw [hdiff,integral_sub iU iZ,hzero,sub_zero] at htest
  exact htest

end LSV.ClassicalCalibratedPeriodicSolution

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakCalibratedFluxDerivatives
import LSV.StrongExistence.PeriodicWeakClassicalTests

/-! Pairing the original weak periodic generator with a classical test
is exactly pairing its divergence currents with the test gradient. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV

/-- The nondivergence generator weights of the original forward equation.
P, C, H and D are respectively the price, mixed, factor and drift fluxes. -/
def periodicGeneratorJetFluxes (P C H D : ℝ × (ℝ × ℝ) → ℝ) :
    Fin 6 → ℝ × (ℝ × ℝ) → ℝ :=
  ![fun _ => 0,fun w => -(P w/2),D,fun w => P w/2,C,fun w => H w/2]

/-- Price integration by parts on the closed periodic cylinder. -/
theorem periodic_price_weak_pair_c1 {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (u D J : ℝ × (ℝ × ℝ) → ℝ) (β : ℝ → ℝ)
    (hu : HasPeriodicSpaceTimeWeakDerivative T Lx Ly u D (1,0))
    (cJ : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun z => J (t,z)))
    (pJ : ∀ t ∈ Icc 0 T, PeriodicXY (fun z => J (t,z)) Lx Ly)
    (hi : Integrable (fun w => β w.1*u w*partialX (fun z => J (w.1,z)) w.2)
      (activeRectMeasure T Lx Ly))
    (hj : Integrable (fun w => β w.1*D w*J w) (activeRectMeasure T Lx Ly)) :
    (∫ w, β w.1*u w*partialX (fun z => J (w.1,z)) w.2 ∂activeRectMeasure T Lx Ly) =
      -(∫ w, β w.1*D w*J w ∂activeRectMeasure T Lx Ly) := by
  have hzero : partialX (fun _ => (1:ℝ))=fun _ => 0 := by funext z; simp [partialX]
  have h := weak_periodic_price_relative_quotient_pairing hx hy u D (fun _ => 1) J β hu
    (fun _ _ => contDiff_const) (fun _ _ => ⟨fun _ _ => rfl,fun _ _ => rfl⟩)
    (fun _ _ _ => zero_lt_one) cJ pJ
    (by simpa only [div_one] using hi)
    (by simpa only [hzero,one_pow,mul_one,mul_zero,sub_zero,div_one] using hj)
  simpa only [hzero,one_pow,mul_one,mul_zero,sub_zero,div_one] using h

/-- Factor integration by parts on the same closed periodic cylinder. -/
theorem periodic_factor_weak_pair_c1 {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (u D J : ℝ × (ℝ × ℝ) → ℝ) (β : ℝ → ℝ)
    (hu : HasPeriodicSpaceTimeWeakDerivative T Lx Ly u D (0,1))
    (cJ : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun z => J (t,z)))
    (pJ : ∀ t ∈ Icc 0 T, PeriodicXY (fun z => J (t,z)) Lx Ly)
    (hi : Integrable (fun w => β w.1*u w*partialY (fun z => J (w.1,z)) w.2)
      (activeRectMeasure T Lx Ly))
    (hj : Integrable (fun w => β w.1*D w*J w) (activeRectMeasure T Lx Ly)) :
    (∫ w, β w.1*u w*partialY (fun z => J (w.1,z)) w.2 ∂activeRectMeasure T Lx Ly) =
      -(∫ w, β w.1*D w*J w ∂activeRectMeasure T Lx Ly) := by
  have hzero : partialY (fun _ => (1:ℝ))=fun _ => 0 := by funext z; simp [partialY]
  have h := weak_periodic_factor_relative_quotient_pairing hx hy u D (fun _ => 1) J β hu
    (fun _ _ => contDiff_const) (fun _ _ => ⟨fun _ _ => rfl,fun _ _ => rfl⟩)
    (fun _ _ _ => zero_lt_one) cJ pJ
    (by simpa only [div_one] using hi)
    (by simpa only [hzero,one_pow,mul_one,mul_zero,sub_zero,div_one] using hj)
  simpa only [hzero,one_pow,mul_one,mul_zero,sub_zero,div_one] using h

/-- The second-order generator pairing in (15.27) is the pairing of the
two original first-order currents with the spatial derivative of the
classical test. Each weak flux derivative is in L¹. -/
theorem periodic_calibrated_current_pairing {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (P X C Y H Z D F : ℝ × (ℝ × ℝ) → ℝ) (β : ℝ → ℝ) (cβ : Continuous β)
    (hP : HasPeriodicSpaceTimeWeakDerivative T Lx Ly P X (1,0))
    (hC : HasPeriodicSpaceTimeWeakDerivative T Lx Ly C Y (0,1))
    (hH : HasPeriodicSpaceTimeWeakDerivative T Lx Ly H Z (0,1))
    (hD : Integrable D (activeRectMeasure T Lx Ly))
    (hs : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun z => F (t,z)))
    (hper : ∀ t ∈ Icc 0 T, PeriodicXY (fun z => F (t,z)) Lx Ly)
    (hj : ∀ j : Fin 6, ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => F (w.1,z)) j w.2) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly))) :
    let Fₓ := fun w : ℝ × (ℝ × ℝ) => partialX (fun z => F (w.1,z)) w.2
    let Fᵧ := fun w : ℝ × (ℝ × ℝ) => partialY (fun z => F (w.1,z)) w.2
    (∑ j : Fin 6, ∫ w, (β w.1*spatialTestJet (fun z => F (w.1,z)) j w.2)*
      periodicGeneratorJetFluxes P C H D j w ∂activeRectMeasure T Lx Ly) =
    -(∫ w, (β w.1*Fₓ w)*((X w+P w)/2+Y w)+(β w.1*Fᵧ w)*(Z w/2-D w)
      ∂activeRectMeasure T Lx Ly) := by
  intro Fₓ Fᵧ
  let μ := activeRectMeasure T Lx Ly
  let W := fun (j : Fin 6) (w : ℝ × (ℝ × ℝ)) => β w.1*spatialTestJet (fun z => F (w.1,z)) j w.2
  have hI (j : Fin 6) (g : ℝ × (ℝ × ℝ) → ℝ) (hg : Integrable g μ) :
      Integrable (fun w => W j w*g w) μ :=
    integrable_cylinder_continuousOn_mul ((cβ.comp continuous_fst).continuousOn.mul (hj j)) hg
  have cx t (ht : t ∈ Icc 0 T) : ContDiff ℝ 1 (fun z => Fₓ (t,z)) :=
    spatialDirectionalPartial_contDiff_one (1,0) _ (hs t ht)
  have cy t (ht : t ∈ Icc 0 T) : ContDiff ℝ 1 (fun z => Fᵧ (t,z)) :=
    spatialDirectionalPartial_contDiff_one (0,1) _ (hs t ht)
  have px t (ht : t ∈ Icc 0 T) : PeriodicXY (fun z => Fₓ (t,z)) Lx Ly :=
    periodicXY_partialX_of_contDiff_one _ _ _ ((hs t ht).of_le (by norm_num)) (hper t ht)
  have py t (ht : t ∈ Icc 0 T) : PeriodicXY (fun z => Fᵧ (t,z)) Lx Ly :=
    periodicXY_partialY_of_contDiff_one _ _ _ ((hs t ht).of_le (by norm_num)) (hper t ht)
  have hcomm (j : Fin 6) (g : ℝ × (ℝ × ℝ) → ℝ) :
      (fun w => β w.1*g w*spatialTestJet (fun z => F (w.1,z)) j w.2) = fun w => W j w*g w := by
    funext w
    dsimp only [W]
    ring
  have eqX : (∫ w, W 3 w*P w ∂μ)=-(∫ w, W 1 w*X w ∂μ) := by
    have hh := periodic_price_weak_pair_c1 hx hy P X Fₓ β hP cx px
      (hcomm 3 P ▸ hI 3 P hP.1 : Integrable _ μ)
      (hcomm 1 X ▸ hI 1 X hP.2.1 : Integrable _ μ)
    change (∫ w, β w.1*P w*spatialTestJet (fun z => F (w.1,z)) 3 w.2 ∂μ) =
      -(∫ w, β w.1*X w*spatialTestJet (fun z => F (w.1,z)) 1 w.2 ∂μ) at hh
    rwa [hcomm,hcomm] at hh
  have eqY : (∫ w, W 4 w*C w ∂μ)=-(∫ w, W 1 w*Y w ∂μ) := by
    have hh := periodic_factor_weak_pair_c1 hx hy C Y Fₓ β hC cx px
      (hcomm 4 C ▸ hI 4 C hC.1 : Integrable _ μ)
      (hcomm 1 Y ▸ hI 1 Y hC.2.1 : Integrable _ μ)
    change (∫ w, β w.1*C w*spatialTestJet (fun z => F (w.1,z)) 4 w.2 ∂μ) =
      -(∫ w, β w.1*Y w*spatialTestJet (fun z => F (w.1,z)) 1 w.2 ∂μ) at hh
    rwa [hcomm,hcomm] at hh
  have eqZ : (∫ w, W 5 w*H w ∂μ)=-(∫ w, W 2 w*Z w ∂μ) := by
    have hh := periodic_factor_weak_pair_c1 hx hy H Z Fᵧ β hH cy py
      (hcomm 5 H ▸ hI 5 H hH.1 : Integrable _ μ)
      (hcomm 2 Z ▸ hI 2 Z hH.2.1 : Integrable _ μ)
    change (∫ w, β w.1*H w*spatialTestJet (fun z => F (w.1,z)) 5 w.2 ∂μ) =
      -(∫ w, β w.1*Z w*spatialTestJet (fun z => F (w.1,z)) 2 w.2 ∂μ) at hh
    rwa [hcomm,hcomm] at hh
  have hsplit w : (β w.1*Fₓ w)*((X w+P w)/2+Y w)+(β w.1*Fᵧ w)*(Z w/2-D w) =
      (W 1 w*X w/2+W 1 w*P w/2)+W 1 w*Y w+(W 2 w*Z w/2-W 2 w*D w) := by
    change W 1 w*((X w+P w)/2+Y w)+W 2 w*(Z w/2-D w)=_
    ring
  have i₁ := (hI 1 X hP.2.1).div_const 2
  have i₂ := (hI 1 P hP.1).div_const 2
  have i₃ := hI 1 Y hC.2.1
  have i₄ := (hI 2 Z hH.2.1).div_const 2
  have i₅ := hI 2 D hD
  have i₁₂ : Integrable (fun w => W 1 w*X w/2+W 1 w*P w/2) μ := i₁.add i₂
  have i₁₂₃ : Integrable (fun w => W 1 w*X w/2+W 1 w*P w/2+W 1 w*Y w) μ := i₁₂.add i₃
  have i₄₅ : Integrable (fun w => W 2 w*Z w/2-W 2 w*D w) μ := i₄.sub i₅
  simp_rw [hsplit]
  change (∑ j : Fin 6, ∫ w, W j w*periodicGeneratorJetFluxes P C H D j w ∂μ)=
    -(∫ w, (W 1 w*X w/2+W 1 w*P w/2)+W 1 w*Y w+(W 2 w*Z w/2-W 2 w*D w) ∂μ)
  rw [integral_add i₁₂₃ i₄₅,integral_add i₁₂ i₃,integral_add i₁ i₂,
    integral_sub i₄ i₅,integral_div,integral_div,integral_div]
  have j₁ : (0 : Fin 5).succ=(1 : Fin 6) := rfl
  have j₂ : (0 : Fin 4).succ.succ=(2 : Fin 6) := rfl
  have j₃ : (0 : Fin 3).succ.succ.succ=(3 : Fin 6) := rfl
  have j₄ : (0 : Fin 2).succ.succ.succ.succ=(4 : Fin 6) := rfl
  have j₅ : (0 : Fin 1).succ.succ.succ.succ.succ=(5 : Fin 6) := rfl
  simp only [periodicGeneratorJetFluxes,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,add_zero,mul_zero,integral_zero,zero_add,mul_neg,← mul_div_assoc,
    integral_neg,integral_div,j₁,j₂,j₃,j₄,j₅,eqX,eqY,eqZ]
  ring

end LSV

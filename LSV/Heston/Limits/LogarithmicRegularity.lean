/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Estimates.RootGradients
import LSV.Heston.Limits.CommonOccupation
import LSV.Heston.Limits.CalibratedFluxes
import LSV.SpaceTimeWeightedRootChain

/-! Regularity on the selected limiting law in logarithmic coordinates. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV.Heston
noncomputable section

open OriginalLSVCoefficientValues HestonPreparation CommonDensityPathLimit

variable {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ×ℝ)}
  {hpos : ∀ᵐ z ∂(μ : Measure (ℝ×ℝ)), 0 < z.2}
  {hprice : Integrable (fun z : ℝ×ℝ => Real.exp z.1) (μ : Measure (ℝ×ℝ))}

/-- The every-time CIR moment transfers to the occupation density on the
same limit law. Only the inverse exponents strictly below nu are used. -/
theorem log_density_exp_integrable (C : CommonDensityPathLimit A P μ hpos hprice)
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ×ℝ => z.2^m) (μ : Measure (ℝ×ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ×ℝ => z.2^(-p)) (μ : Measure (ℝ×ℝ)))
    (a : ℝ) (ha : -P.nu < a) :
    Integrable (fun w => Real.exp (a*w.2.2)*C.density w)
      ((compactTimeMeasure A.T).prod (volume : Measure (ℝ×ℝ))) := by
  let f := fun w : ℝ×(ℝ×ℝ) => Real.exp (a*w.2.2)*C.density w
  have hf : Measurable f := (by fun_prop : Measurable (fun w : ℝ×(ℝ×ℝ) => Real.exp (a*w.2.2))).mul C.measurable
  obtain ⟨B,hB,hm⟩ := C.logarithmic_factor_moment hpositive hinverse a ha
  have hs : ∀ᵐ t ∂compactTimeMeasure A.T,
      Integrable (fun z => f (t,z)) volume ∧ (∫ z, ‖f (t,z)‖) ≤ B := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := A.T)),
      C.density_slices] with t ht he
    have hh := hm ⟨t,ht⟩
    dsimp only at hh
    have he' : (planarPathMarginal A.T A.T_pos.le C.pathLaw ((⟨t,ht⟩ : Icc (0:ℝ) A.T) : ℝ) : Measure (ℝ×ℝ)) =
        volume.withDensity (fun z => ENNReal.ofReal (C.density (t,z))) := he
    rw [he'] at hh
    have hx : Measurable (fun z => C.density (t,z)) := C.measurable.comp (measurable_const.prodMk measurable_id)
    have hfi := hh.1
    rw [integrable_withDensity_iff hx.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at hfi
    have eq (z : ℝ×ℝ) : ‖f (t,z)‖ = C.density (t,z)*Real.exp (a*z.2) := by
      exact (Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (C.nonnegative _))).trans (mul_comm _ _)
    refine ⟨?_,?_⟩
    · simpa only [ENNReal.toReal_ofReal (C.nonnegative _), f, mul_comm] using hfi
    · have hJ := hh.2
      rw [integral_withDensity_ofReal _ _ hx.aemeasurable (ae_of_all _ (fun z => C.nonnegative (t,z)))] at hJ
      simpa only [eq] using hJ
  apply (integrable_prod_iff hf.aestronglyMeasurable).2
  refine ⟨hs.mono (fun _ ht => ht.1), (integrable_const B).mono' hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards [hs] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact ht.2

private theorem log_factor_energy_limit (W : HestonCoreWitness A P μ hpos hprice)
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ×ℝ => z.2^m) (μ : Measure (ℝ×ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ×ℝ => z.2^(-p)) (μ : Measure (ℝ×ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T) :
    Nonempty (FactorDerivative A.T δ W.limit.density
      (fun w => Real.exp w.2.2*W.limit.density w/P.xi^2)) := by
  let C := W.limit
  let G := g0_approximation_family A P μ hpos hprice
  let κ := volume.restrict (Icc δ A.T)
  let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ×ℝ))
  have hsub : Icc δ A.T ⊆ Icc 0 A.T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hle : κ.prod volume ≤ Ω := Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  let cn := fun n w => C.approximationDensity n w /
    ((regularized_coefficients A P (C.index n)).eta (w.1,w.2.2))^2
  let c := fun w => Real.exp w.2.2*C.density w/P.xi^2
  obtain ⟨B,_,hB⟩ := (uniform_log_root_gradients W hpositive hinverse δ hδ hδT).1
  have hB' (n : ℕ) : ∃ D : FactorDerivative A.T δ (C.approximationDensity n) (cn n),
      (∫ w, (D.field w)^2/cn n w ∂κ.prod volume) ≤ B := by
    have he : (fun w => ((regularized_coefficients A P (C.index n)).eta (w.1,w.2.2))⁻¹^2*
      (G (C.index n)).curve.density w) = cn n := by
      funext w
      simp only [cn,inv_pow,div_eq_mul_inv,mul_comm]
      rfl
    let good (c' : ℝ×(ℝ×ℝ)→ℝ) := ∃ D : FactorDerivative A.T δ (C.approximationDensity n) c',
      (∫ w, (D.field w)^2/c' w ∂κ.prod volume) ≤ B
    have hh : good (fun w => ((regularized_coefficients A P (C.index n)).eta (w.1,w.2.2))⁻¹^2*
      (G (C.index n)).curve.density w) := hB (C.index n)
    exact show good (cn n) from he ▸ hh
  choose D hD using hB'
  have hn (n : ℕ) : ∀ w, 0 ≤ C.approximationDensity n w := (G (C.index n)).curve.nonnegative
  have hp (n : ℕ) : Integrable (C.approximationDensity n) Ω := (G (C.index n)).curve.integrable
  have H := W.fluxes.inverse_log_diffusion
  obtain ⟨Q,_⟩ := factor_derivative_limit A.T δ C.approximationDensity cn (fun n => (D n).field)
    C.density c (fun n => (hp n).mono_measure hle) (fun n => (H.approximants_integrable n).mono_measure hle)
    (fun n => (D n).integrable) (C.integrable.mono_measure hle) (H.integrable.mono_measure hle)
    (ae_of_all _ (fun w => div_nonneg (mul_nonneg (Real.exp_pos _).le (C.nonnegative w)) (sq_nonneg _)))
    (fun n => ae_of_all _ (fun w => div_nonneg (hn n w) (sq_nonneg _)))
    (fun n => ae_of_all _ (D n).zero_weight) (fun n => (D n).energy)
    B (Eventually.of_forall hD) (fun φ => Eventually.of_forall (fun n => (D n).weak φ))
    (strong_L1_tendsto_mono_measure hle _ _ hp C.integrable C.strong_density)
    (strong_L1_tendsto_mono_measure hle cn c H.approximants_integrable H.integrable H.tendsto)
  exact ⟨Q⟩

/-- Sobolev regularity of the limiting logarithmic density, with the factor
derivative represented using its original entropy energy. -/
theorem limit_log_root_energy (W : HestonCoreWitness A P μ hpos hprice)
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ×ℝ => z.2^m) (μ : Measure (ℝ×ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ×ℝ => z.2^(-p)) (μ : Measure (ℝ×ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T) :
    let p := W.limit.density
    let κ := volume.restrict (Icc δ A.T)
    ∃ D : FactorDerivative A.T δ p (fun w => Real.exp w.2.2*p w/P.xi^2),
      ∀ r : ℝ, 1 < r → r < 2*P.nu/(1+P.nu) →
        let Y := fun w => rootGradient (1/r) (p w) (D.field w)
        ∃ X : ℝ×(ℝ×ℝ)→ℝ, Measurable X ∧
          MemLp (fun w => (p w)^(1/r)) (ENNReal.ofReal r) (κ.prod volume) ∧
          MemLp X (ENNReal.ofReal r) (κ.prod volume) ∧
          MemLp Y (ENNReal.ofReal r) (κ.prod volume) ∧
          Integrable (fun w => |Real.exp (-w.2.2)*Y w|^r) (κ.prod volume) ∧
          (∀ᵐ t ∂κ, HasWeakDirectionalDerivative (fun z => (p (t,z))^(1/r)) (fun z => X (t,z)) (1,0) ∧
            HasWeakDirectionalDerivative (fun z => (p (t,z))^(1/r)) (fun z => Y (t,z)) (0,1)) := by
  intro p κ
  let C := W.limit
  let G := g0_approximation_family A P μ hpos hprice
  let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ×ℝ))
  have hsub : Icc δ A.T ⊆ Icc 0 A.T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hle : κ.prod volume ≤ Ω := Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hp : Integrable p (κ.prod volume) := C.integrable.mono_measure hle
  have hp0 : ∀ᵐ w ∂κ.prod volume, 0 ≤ p w := ae_of_all _ C.nonnegative
  obtain ⟨D⟩ := log_factor_energy_limit W hpositive hinverse δ hδ hδT
  refine ⟨D,?_⟩
  intro r hr hrν Y
  obtain ⟨hr2,_,hβν⟩ := heston_root_exponents P r hr hrν
  let β := r/(2-r)
  let a := fun w : ℝ×(ℝ×ℝ) => P.xi^2*Real.exp (-w.2.2)
  let b := fun w : ℝ×(ℝ×ℝ) => P.xi^2*Real.exp w.2.2
  have hxi := P.xi_pos
  have ha0 (w : ℝ×(ℝ×ℝ)) : 0 < a w := by dsimp [a]; positivity
  have hb0 (w : ℝ×(ℝ×ℝ)) : 0 < b w := by dsimp [b]; positivity
  have hz : ∀ᵐ w ∂κ.prod volume, p w = 0 → D.field w = 0 := by
    exact ae_of_all _ (fun w hw => D.zero_weight w (by
      change Real.exp w.2.2*p w/P.xi^2 = 0
      simp only [hw,mul_zero,zero_div]))
  have hE : Integrable (fun w => a w*(D.field w)^2/p w) (κ.prod volume) := by
    refine D.energy.congr (ae_of_all _ (fun w => ?_))
    change (D.field w)^2/(Real.exp w.2.2*p w/P.xi^2) = _
    dsimp [a]
    rw [div_div_eq_mul_div, div_mul_eq_div_div, Real.exp_neg]
    ring
  have hma : Integrable (fun w => p w*(a w)^(-β)) (κ.prod volume) := by
    have hb := (log_density_exp_integrable C hpositive hinverse β (by
      have h := P.one_lt_nu
      have h' : 0 < β := div_pos (by linarith) (by linarith)
      linarith)).mono_measure hle
    apply (hb.const_mul ((P.xi^2)^(-β))).congr
    apply ae_of_all
    intro w
    dsimp [a]
    rw [Real.mul_rpow (sq_nonneg _) (Real.exp_pos _).le, Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp, show -w.2.2*(-β) = β*w.2.2 by ring]
    ring
  have hmb : Integrable (fun w => p w*(b w)^(-β)) (κ.prod volume) := by
    have hb := (log_density_exp_integrable C hpositive hinverse (-β) (by linarith)).mono_measure hle
    apply (hb.const_mul ((P.xi^2)^(-β))).congr
    apply ae_of_all
    intro w
    dsimp [b]
    rw [Real.mul_rpow (sq_nonneg _) (Real.exp_pos _).le, Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp, mul_comm w.2.2 (-β)]
    ring
  obtain ⟨hpR,hYR,hy,_⟩ := spaceTime_weighted_root_chain κ p D.field a hp D.integrable
    hp0 (ae_of_all _ ha0) hz (0,1) D.weak r hr hr2 hE hma
  let DY := fun w => Real.exp (-w.2.2)*D.field w
  have hEY : Integrable (fun w => b w*(DY w)^2/p w) (κ.prod volume) := by
    apply hE.congr
    apply ae_of_all
    intro w
    dsimp [DY,a,b]
    rw [mul_pow, pow_two (Real.exp (-w.2.2))]
    have he : Real.exp w.2.2*Real.exp (-w.2.2) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    rw [show P.xi^2*Real.exp w.2.2*(Real.exp (-w.2.2)*Real.exp (-w.2.2)*(D.field w)^2) =
      P.xi^2*(Real.exp w.2.2*Real.exp (-w.2.2))*Real.exp (-w.2.2)*(D.field w)^2 by ring, he, mul_one]
  have hZY : ∀ᵐ w ∂κ.prod volume, p w = 0 → DY w = 0 :=
    hz.mono (fun w hw hwp => by simp only [DY,hw hwp,mul_zero])
  have hiY := (weighted_rootGradient_integral_estimate p DY b r hr hr2 hp0 (ae_of_all _ hb0) hZY hEY hmb).1
  have hY : Integrable (fun w => |Real.exp (-w.2.2)*Y w|^r) (κ.prod volume) := by
    convert hiY using 1
    ext w
    unfold Y rootGradient DY
    congr 2
    ring
  obtain ⟨B,hB,hgrad⟩ := (uniform_log_root_gradients W hpositive hinverse δ hδ hδT).2 r hr hrν
  choose X Z hX hZ using hgrad
  have hpn (n : ℕ) : Integrable (C.approximationDensity n) Ω := (G (C.index n)).curve.integrable
  obtain ⟨_,_,Gx,hGx,hXlp,_,_,hx,_⟩ := spaceTime_density_root_and_raw_gradient_limit
    κ C.approximationDensity p (fun n => (hpn n).mono_measure hle) hp
    (fun n => ae_of_all _ (G (C.index n)).curve.nonnegative) hp0
    (strong_L1_tendsto_mono_measure hle _ _ hpn C.integrable C.strong_density)
    r hr (1,0) (fun n => (X n).field) (fun n => (X n).lp) B hB hX
    (fun φ => Eventually.of_forall (fun n => (X n).weak φ))
  exact ⟨Gx,hGx,hpR,hXlp,hYR,hY,hx.and hy⟩

end
end LSV.Heston

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Model.WeakSolution
import LSV.Heston.Estimates.PeriodicMoments
import LSV.WeightedDerivativeStrongLimit
import LSV.Classical.ActualWeakFactorRoot
import LSV.Classical.CenteredFieldTransfer
import LSV.Heston.Estimates.EntropyEnergy
import LSV.Classical.OriginalUniformRootGradients
import LSV.RootTimeBudgets
import LSV.Classical.WeakTorusSpatialTestFibres
import LSV.SmoothCompactSpaceTimeTests
import LSV.SpaceTimeInverseRootChain
import LSV.SpaceTimeRootWeakGradientLimit
import LSV.Classical.OriginalCenteredFactorEnergy
import LSV.L1StrongMeasureRestriction

/-! Uniform positive-time regularity of the actual cutoff densities. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option maxHeartbeats 2600000
set_option autoImplicit false
namespace LSV.Heston

noncomputable section

open OriginalLSVCoefficientValues HestonPreparation

private theorem centered_slice_weighted_integral (Lx Ly t : ℝ)
    (p : ℝ × (ℝ × ℝ) → ℝ) (U : (ℝ × ℝ) → ℝ) :
    (Integrable (fun z => U z * centeredSpaceTimeField Lx Ly p (t,z)) volume ↔
      Integrable (fun z => U (z-(Lx/2,Ly/2))*p (t,z)) (rectangleMeasure Lx Ly)) ∧
    (∫ z, U z * centeredSpaceTimeField Lx Ly p (t,z)) =
      ∫ z, U (z-(Lx/2,Ly/2))*p (t,z) ∂rectangleMeasure Lx Ly := by
  let c : ℝ × ℝ := (Lx/2,Ly/2)
  let F := fun z => U z*centeredSpaceTimeField Lx Ly p (t,z)
  let R := Icc 0 Lx ×ˢ Icc 0 Ly
  have he : (fun z => F (z+ -c)) = R.indicator (fun z => U (z-c)*p (t,z)) := by
    funext z
    dsimp [F, centeredSpaceTimeField]
    have h : (z + -c) + c = z := by abel
    change U (z+ -c) * R.indicator (fun z => p (t,z)) ((z+ -c)+c) = _
    rw [h, ← sub_eq_add_neg]
    by_cases hz : z ∈ R <;> simp only [hz, indicator_of_mem, indicator_of_notMem, mul_zero, not_false_eq_true]
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hm : MeasurePreserving (fun z : ℝ × ℝ => z+ -c) volume volume :=
    measurePreserving_add_right volume (-c)
  have hemb : MeasurableEmbedding (fun z : ℝ × ℝ => z+ -c) :=
    (Homeomorph.addRight (-c)).isClosedEmbedding.measurableEmbedding
  have hν : (volume : Measure (ℝ × ℝ)).restrict R = rectangleMeasure Lx Ly :=
    (Measure.prod_restrict _ _).symm
  constructor
  · have hh := hm.integrable_comp_emb hemb (g := F)
    change Integrable (fun z => F (z+ -c)) volume ↔ Integrable F volume at hh
    rw [he, integrable_indicator_iff hR, IntegrableOn, hν] at hh
    exact hh.symm
  · have hh := hm.integral_comp hemb F
    change (∫ z, F (z+ -c)) = ∫ z, F z at hh
    rw [he, integral_indicator hR, hν] at hh
    exact hh.symm

private theorem exp_inverse_power_bound (ξ e z v β : ℝ) (hξ : 0 < ξ) (he : e ≤ 1)
    (hv : 0 < v) (hβ : 0 < β) (h : v⁻¹^2 ≤ (Real.exp (z+1)+e)/ξ^2) :
    v^(-2*β) ≤ (2/ξ^2)^β * (1+Real.exp β*Real.exp (β*z)) := by
  have hh := h.trans (div_le_div_of_nonneg_right (add_le_add le_rfl he) (sq_nonneg _))
  have hs : (v⁻¹^2)^β = v^(-2*β) := by
    rw [show v⁻¹^2 = v^(-2 : ℝ) by
      rw [Real.rpow_neg hv.le, inv_pow]; norm_num]
    rw [← Real.rpow_mul hv.le]
  rw [← hs]
  apply (Real.rpow_le_rpow (sq_nonneg _) hh hβ.le).trans
  by_cases hz : 1 ≤ Real.exp (z+1)
  · have hh' : (Real.exp (z+1)+1)/ξ^2 ≤ (2/ξ^2)*Real.exp (z+1) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    apply (Real.rpow_le_rpow (by positivity) hh' hβ.le).trans
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp, add_mul, one_mul, Real.exp_add, mul_comm z β, mul_comm (Real.exp (β*z))]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  · have hh' : (Real.exp (z+1)+1)/ξ^2 ≤ 2/ξ^2 :=
      div_le_div_of_nonneg_right (by linarith [lt_of_not_ge hz]) (sq_nonneg _)
    apply (Real.rpow_le_rpow (by positivity) hh' hβ.le).trans
    exact le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))

/-- Uniform power budget for the actual periodic factor-root weight. -/
theorem cir_torus_factor_root_moment_tails
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (r : ℝ) (hr : 1 < r) (hr2 : r < 2) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
      ∃ j₀, ∀ j ≥ j₀,
        let k := Q.subsequence j
        ∀ᵐ t ∂activeTimeMeasure A.T, 0 ≤ (F.dissipation k).factorRootInverseMoment r t ∧
          (F.dissipation k).factorRootInverseMoment r t ≤ B := by
  intro G
  let β := r/(2-r)
  have hβ : 0 < β := div_pos (by linarith) (by linarith)
  have hν : -P.nu < β := by linarith [P.one_lt_nu]
  obtain ⟨B,hB,hMom⟩ := cir_torus_density_moment_tails A P μ hpos hprice hpositive hinverse β hν
  let K := (2/P.xi^2)^β
  refine ⟨K*(1+Real.exp β*B),by dsimp [K]; positivity,?_⟩
  intro n Q d F
  obtain ⟨j₀,hj⟩ := hMom n
  refine ⟨j₀,?_⟩
  intro j hj₀ k
  let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  let hg := d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  let S := F.systems k
  let L := F.limit k
  let D := F.dissipation k
  let ν := rectangleMeasure g.initial.Lx g.initial.Ly
  let c : ℝ×ℝ := (g.initial.Lx/2,g.initial.Ly/2)
  have he : compactTimeMeasure A.T = activeTimeMeasure A.T := restrict_Ioc_eq_restrict_Icc.symm
  have hMomJ := hj j hj₀
  rw [he] at hMomJ
  have hft := (D.factorRootInverse_integrable hg r).prod_right_ae
  have hL := (S.actual_density_active_rect_L1 L).1.prod_right_ae
  have h0 := Measure.ae_ae_of_ae_prod (S.actual_density_active_rect_L1 L).2.1
  have hcd0 : ∀ᵐ t ∂compactTimeMeasure A.T, ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
      0 ≤ S.centeredDensity L (t,z) := Measure.ae_ae_of_ae_prod
    (d.periodicEntropyFamilyDensity_nonnegative A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) k)
  have hunit : ∀ᵐ t ∂compactTimeMeasure A.T, (∫ z, |S.centeredDensity L (t,z)|) = 1 :=
    (S.centeredDensity_unit_mass_timewise hg L).mono (fun _ h => h.2)
  rw [he] at hunit hcd0
  filter_upwards [hMomJ,hft,hL,h0,hunit,hcd0] with t ht hηi hLi hp0 hu hcd
  let p := fun z => L.density (t,z)
  let V := fun z : ℝ×ℝ => Real.exp (β*(z-c).2)
  have hc : c.2 = driftTorusRadius k := by
    change (2*driftTorusRadius k)/2 = _
    ring
  have hw := centered_slice_weighted_integral g.initial.Lx g.initial.Ly t L.density
    (fun z => Real.exp (β*z.2))
  have ht' : Integrable (fun z => Real.exp (β*z.2)*S.centeredDensity L (t,z)) volume ∧
      (∫ z, Real.exp (β*z.2)*S.centeredDensity L (t,z)) ≤ B := ht
  rw [S.centeredDensity_eq_centeredSpaceTimeField] at ht'
  have hi : Integrable (fun z => V z*p z) ν := hw.1.mp ht'.1
  have hbound : (∫ z, V z*p z ∂ν) ≤ B := hw.2.symm.le.trans ht'.2
  have hmass := (centered_slice_weighted_integral g.initial.Lx g.initial.Ly t L.density
    (fun _ => 1)).2
  simp only [one_mul] at hmass
  have hu' : (∫ z, S.centeredDensity L (t,z)) = 1 :=
    (integral_congr_ae (hcd.mono (fun _ hz => (abs_of_nonneg hz).symm))).trans hu
  rw [S.centeredDensity_eq_centeredSpaceTimeField] at hu'
  have hmass' : (∫ z, p z ∂ν) = 1 := hmass.symm.trans hu'
  have hmeas : ∀ᵐ z ∂ν, z ∈ Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly := by
    change ∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly, _
    rw [show rectangleMeasure g.initial.Lx g.initial.Ly =
      (volume : Measure (ℝ × ℝ)).restrict (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly)
      from Measure.prod_restrict _ _]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hpow (z : ℝ × ℝ) : (g.timeEta (t,z.2))^(-2*β) = ((g.timeEta (t,z.2))^2)^(-β) := by
    have hv : 0 ≤ g.timeEta (t,z.2) := ((g.coeff t).peta z.2).le
    rw [show -2*β = (2:ℝ)*(-β) by ring, Real.rpow_mul hv, Real.rpow_two]
  have hηi' : Integrable (fun z => p z*(g.timeEta (t,z.2))^(-2*β)) ν := by
    simpa only [p, hpow] using hηi
  have heta (z : ℝ × ℝ) : 0 < g.timeEta (t,z.2) := (g.coeff t).peta z.2
  refine ⟨integral_nonneg_of_ae (hp0.mono (fun z hz =>
    mul_nonneg hz (Real.rpow_nonneg (heta z).le _))),?_⟩
  change (∫ z, p z*(g.timeEta (t,z.2))^(-2*β) ∂ν) ≤ _
  calc
    _ ≤ ∫ z, K*(p z+Real.exp β*(V z*p z)) ∂ν := by
      apply integral_mono_ae hηi' ((hLi.add (hi.const_mul (Real.exp β))).const_mul K)
      filter_upwards [hp0,hmeas] with z hp hz
      have hz' : |(z-c).2| ≤ driftTorusRadius k := abs_le.mpr (by
        have hL : g.initial.Ly = 2*driftTorusRadius k := rfl
        have hy : 0 ≤ z.2 ∧ z.2 ≤ g.initial.Ly := hz.2
        change -driftTorusRadius k ≤ z.2-c.2 ∧ z.2-c.2 ≤ driftTorusRadius k
        rw [hc]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have hd := cir_periodic_inverse_variance_bound A P n k t (z-c).2 hz'
      have hη (z : ℝ × ℝ) :
          originalDiffusionApproximation A.T d.etaMax k d.eta (t,(z-c).2) = g.timeEta (t,z.2) := by
        change _ = (d.rectangleCoefficients k t).eta z.2
        rw [(d.rectangleCoefficients_identification k t).2.1]
        change _ = originalDiffusionApproximation A.T d.etaMax k d.eta (t,z.2-driftTorusRadius k)
        change originalDiffusionApproximation A.T d.etaMax k d.eta (t,z.2-c.2) = _
        rw [hc]
      have hd' : (g.timeEta (t,z.2))⁻¹^2 ≤
          (Real.exp ((z-c).2+1)+epsilon n)/P.xi^2 := by
        rw [← hη z]
        exact hd.2
      have hε : epsilon n ≤ 1 := by
        unfold epsilon
        apply inv_le_one_of_one_le₀
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hh := exp_inverse_power_bound P.xi (epsilon n) (z-c).2 (g.timeEta (t,z.2)) β
        P.xi_pos hε (heta z) hβ hd'
      exact (mul_le_mul_of_nonneg_left hh hp).trans_eq (by change _ = K*(p z+Real.exp β*(V z*p z)); ring)
    _ = K*(1+Real.exp β*(∫ z, V z*p z ∂ν)) := by
      rw [integral_const_mul, integral_add hLi (hi.const_mul (Real.exp β)), integral_const_mul, hmass']
    _ ≤ _ := by gcongr

theorem heston_root_exponents (P : CIRParameters)
    (r : ℝ) (hr : 1 < r) (hrν : r < 2*P.nu/(1+P.nu)) :
    r < 2 ∧ 1 ≤ r/(2-r) ∧ r/(2-r) < P.nu := by
  have hn := P.one_lt_nu
  have hp : 0 < 1+P.nu := by linarith
  have h2 : r < 2 := hrν.trans ((div_lt_iff₀ hp).2 (by ring_nf; linarith))
  have hd : 0 < 2-r := sub_pos.mpr h2
  have h := (lt_div_iff₀ hp).1 hrν
  exact ⟨h2, (le_div_iff₀ hd).2 (by linarith),
    (div_lt_iff₀ hd).2 (by nlinarith only [h])⟩

/-- Uniform root estimates on the actual inner tails of the selected
Heston family, using only the price inverse moment in the admissible range. -/
theorem periodic_root_energy_tails
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (r : ℝ) (hr : 1 < r) (hrν : r < 2*P.nu/(1+P.nu))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
      ∃ j₀, ∀ j ≥ j₀,
        let k := Q.subsequence j
        let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
        let L := F.limit k
        let R := F.dissipation k
        let Dx := fun w => rootGradient (1/r) (L.density w) (F.weakGradientFamily.price k w)
        (∫ t in δ..A.T,∫ z, |Dx (t,z)|^r ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ B ∧
        (∫ t in δ..A.T,∫ z, |R.factorRootDerivative r (t,z)|^r
          ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ B ∧
        (∫ t in δ..A.T, R.timeEnergy t) ≤ B := by
  intro G
  let β := r/(2-r)
  obtain ⟨hr2,hβ,hβν⟩ := heston_root_exponents P r hr hrν
  obtain ⟨Qy,hQy,hym⟩ := cir_torus_factor_root_moment_tails A P μ hpos hprice hpositive hinverse r hr hr2
  obtain ⟨Qx,hQx,hxm⟩ := cir_torus_conditional_budget_tails A P μ hpos hprice hpositive hinverse β hβ hβν
  obtain ⟨Cs,hCs,hscore⟩ := (regularized_coefficients A P 0).scalarClassicalDensity_uniform_scores
    A.T_pos A.K r A.K_nonneg (by linarith) A.D A.DD A.measurable_D A.measurable_DD
    A.derivative_bounds A.weak
  let J := Cs*(1+(1/δ)^(r/2))
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  obtain ⟨_,_,E,_,_,hE,hen⟩ :=
    periodic_energy_budget A P μ hpos hprice hpositive hinverse δ hδ hδT
  let Bx := (1/r)^r*(3:ℝ)^r*(J*(A.T-δ)+2*Qx^(1-r/2)*(A.T-δ+E/A.amin))
  let By := (1/r)^r*Qy^(1-r/2)*(A.T-δ+E)
  have hdur : 0 ≤ A.T-δ := sub_nonneg.mpr hδT.le
  have hmin := A.amin_pos
  have hBx : 0 ≤ Bx := by dsimp [Bx]; positivity
  have hBy : 0 ≤ By := by dsimp [By]; positivity
  refine ⟨Bx+By+E,by positivity,?_⟩
  intro n Q d F
  obtain ⟨jx,hjx⟩ := hxm n
  obtain ⟨jy,hjy⟩ := hym n
  obtain ⟨je,hje⟩ := hen n
  refine ⟨max jx (max jy je),?_⟩
  intro j hj k g L R Dx
  let S := F.systems k
  let hg := d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  have hEn := (hje j ((le_max_right jy je).trans ((le_max_right jx _).trans hj))).1
  have hYm := hjy j ((le_max_left jy je).trans ((le_max_right jx _).trans hj))
  have hXm := hjx j ((le_max_left jx _).trans hj)
  have ha (t : ℝ) (_ : t∈Icc 0 g.T) (x : ℝ) : A.amin≤g.a (t,x) := by
    have hh := (d.scalarWeakInput_identification A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)).1
    change g.a = _ at hh
    rw [hh]
    exact ((originalLocalVarianceApproximation_properties A.T A.amin A.amax A.K
      A.amin_pos A.amin_le_amax A.K_nonneg A.a A.D A.DD A.measurable_a A.measurable_D
      A.measurable_DD A.bounds A.derivative_bounds A.weak).2.2.1 k _).1
  have hx : ∀ᵐ t ∂activeTimeMeasure g.T,
      0 ≤ S.priceRootInverseMoment L r t ∧ S.priceRootInverseMoment L r t ≤ Qx := by
    filter_upwards [hXm, Measure.ae_ae_of_ae_prod (S.actual_density_active_rect_L1 L).2.1,
      S.actualPriceWeight_positive hg L] with t ht hp hm
    have hh := ht.2.2.2.1
    change (∫ z, ((S.actualPriceWeight L (t,z))⁻¹)^β*L.density (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ Qx at hh
    have he : S.priceRootInverseMoment L r t =
        ∫ z, ((S.actualPriceWeight L (t,z))⁻¹)^β*L.density (t,z)
          ∂rectangleMeasure g.initial.Lx g.initial.Ly := by
      unfold ClassicalSelectedFiniteDensitySequence.priceRootInverseMoment
      apply integral_congr_ae
      filter_upwards [hm] with z hz
      rw [Real.rpow_neg_eq_inv_rpow, mul_comm]
    exact ⟨integral_nonneg_of_ae (by
      filter_upwards [hp,hm] with z hzp hzm
      exact mul_nonneg hzp (Real.rpow_nonneg hzm.le _)),he.trans_le hh⟩
  have hJb (t : ℝ) (ht : t ∈ Ioc δ A.T) : S.scalarScorePowerMoment r t ≤ J := by
    have hh := hscore k 1 (by norm_num) (clippedInitialLaw μ n) t ⟨hδ.trans ht.1,ht.2⟩
    change S.scalarScorePowerMoment r t ≤ Cs*(1+(1/t)^(r/2)) at hh
    have hrt := Real.rpow_le_rpow (one_div_nonneg.mpr (hδ.trans ht.1).le)
      (one_div_le_one_div_of_le hδ ht.1.le) (by linarith : 0 ≤ r/2)
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hrt) hCs.le)
  have hxb := R.actual_weak_price_root_time_estimate hg (F.weakGradientFamily.price k)
    (F.weakGradientFamily.weak_price k) (F.weakGradientFamily.zero_price k)
    (F.weakGradientFamily.fisher k) r hr hr2 A.amin A.amin_pos ha δ Qx J E hδ hδT hQx hx
    hJb hEn
  have hyb := R.actual_weak_factor_root_time_estimate hg r hr hr2 δ Qy E hδ hδT hQy hYm hEn
  exact ⟨(show _ ≤ Bx from hxb).trans (by linarith),
    (show _ ≤ By from hyb).trans (by linarith),hEn.trans (by linarith)⟩

/-- A periodic weak derivative can be tested after centering, on compact
supports interior to the cell. This applies to the actual roots as well. -/
theorem centered_periodic_weak_test (T Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (p D : ℝ × (ℝ × ℝ) → ℝ) (v : ℝ × ℝ) (hv : v = (1,0) ∨ v = (0,1))
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D v)
    (κ : Measure ℝ) [SFinite κ] (hκ : κ ≤ activeTimeMeasure T) (φ : smoothCompactSpaceTimeTests)
    (hs : ∀ w ∈ tsupport (φ : ℝ × (ℝ × ℝ) → ℝ),
      w.2 + (Lx/2,Ly/2) ∈ Ioo 0 Lx ×ˢ Ioo 0 Ly) :
    (∫ w, centeredSpaceTimeField Lx Ly D w*φ w ∂κ.prod volume) =
      -(∫ w, centeredSpaceTimeField Lx Ly p w*spaceTimeTestSpatialDerivative v φ w ∂κ.prod volume) := by
  let c : ℝ×ℝ := (Lx/2,Ly/2)
  let ν := rectangleMeasure Lx Ly
  have hbase : κ.prod ν ≤ (activeTimeMeasure T).prod ν := Measure.prod_mono hκ le_rfl
  have hDi : Integrable D (κ.prod ν) := hw.2.1.mono_measure hbase
  have hpi : Integrable p (κ.prod ν) := hw.1.mono_measure hbase
  obtain ⟨C,hC⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hderiv := spaceTimeTestSpatialDerivative_smooth v φ
  obtain ⟨B,hB⟩ := (spaceTimeTestSpatialDerivative_compact v φ).exists_bound_of_continuous hderiv.continuous
  rw [(centeredSpaceTimeField_test_integral κ Lx Ly D φ hDi φ.property.1.continuous.measurable C hC).2,
    (centeredSpaceTimeField_test_integral κ Lx Ly p (spaceTimeTestSpatialDerivative v φ)
      hpi hderiv.continuous.measurable B hB).2]
  have htestm : Measurable (fun w : ℝ×(ℝ×ℝ) => φ (w.1,w.2-c)) :=
    φ.property.1.continuous.measurable.comp (measurable_fst.prodMk (measurable_snd.sub_const _))
  have hderivm : Measurable (fun w : ℝ×(ℝ×ℝ) => spaceTimeTestSpatialDerivative v φ (w.1,w.2-c)) :=
    hderiv.continuous.measurable.comp (measurable_fst.prodMk (measurable_snd.sub_const _))
  have hiD : Integrable (fun w => D w*φ (w.1,w.2-c)) (κ.prod ν) :=
    hDi.mul_bdd htestm.aestronglyMeasurable (ae_of_all _ (fun w => hC _))
  have hip : Integrable (fun w => p w*spaceTimeTestSpatialDerivative v φ (w.1,w.2-c)) (κ.prod ν) :=
    hpi.mul_bdd hderivm.aestronglyMeasurable (ae_of_all _ (fun w => hB _))
  rw [integral_prod _ hiD, integral_prod _ hip, ← integral_neg]
  have hz (t : ℝ) (z : ℝ×ℝ) (h : z ∉ Ioo 0 Lx ×ˢ Ioo 0 Ly) : φ (t,z-c) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hh := hs _ ht
    change (z-c)+c ∈ Ioo 0 Lx ×ˢ Ioo 0 Ly at hh
    rw [sub_add_cancel] at hh
    exact h hh
  rcases hv with rfl|rfl
  · have htime := ae_mono hκ (periodic_price_full_spatial_tests_timewise T Lx Ly hLx hLy p D hw)
    apply integral_congr_ae
    filter_upwards [htime] with t ht
    let ψ : ℝ×ℝ→ℝ := fun z => φ (t,z-c)
    have hψ : ContDiff ℝ ∞ ψ := φ.property.1.comp
      (contDiff_const.prodMk (contDiff_id.sub contDiff_const))
    have htrace (y : ℝ) : ψ (Lx,y) = ψ (0,y) :=
      (hz t _ (fun h => (lt_irrefl Lx) h.1.2)).trans (hz t _ (fun h => (lt_irrefl 0) h.1.1)).symm
    have hh := ht.2.2 ψ hψ htrace
    have he (z : ℝ×ℝ) : partialX ψ z = spaceTimeTestSpatialDerivative (1,0) φ (t,z-c) :=
      spaceTimeTest_slice_translate_derivative φ t z c (1,0)
    simpa only [ψ,he] using hh
  · have htime := ae_mono hκ (periodic_factor_full_spatial_tests_timewise T Lx Ly hLx hLy p D hw)
    apply integral_congr_ae
    filter_upwards [htime] with t ht
    let ψ : ℝ×ℝ→ℝ := fun z => φ (t,z-c)
    have hψ : ContDiff ℝ ∞ ψ := φ.property.1.comp
      (contDiff_const.prodMk (contDiff_id.sub contDiff_const))
    have htrace (x : ℝ) : ψ (x,Ly) = ψ (x,0) :=
      (hz t _ (fun h => (lt_irrefl Ly) h.2.2)).trans (hz t _ (fun h => (lt_irrefl 0) h.2.1)).symm
    have hh := ht.2.2 ψ hψ htrace
    have he (z : ℝ×ℝ) : partialY ψ z = spaceTimeTestSpatialDerivative (0,1) φ (t,z-c) :=
      spaceTimeTest_slice_translate_derivative φ t z c (0,1)
    simpa only [ψ,he] using hh

theorem centered_root_eq (Lx Ly : ℝ) (p : ℝ×(ℝ×ℝ)→ℝ) (a : ℝ) (ha : a ≠ 0)
    (w : ℝ×(ℝ×ℝ)) :
    centeredSpaceTimeField Lx Ly (fun w => (p w)^a) w =
      (centeredSpaceTimeField Lx Ly p w)^a := by
  unfold centeredSpaceTimeField
  by_cases hw : w.2+(Lx/2,Ly/2) ∈ Icc 0 Lx ×ˢ Icc 0 Ly
  · rw [indicator_of_mem hw, indicator_of_mem hw]
  · rw [indicator_of_notMem hw, indicator_of_notMem hw, Real.zero_rpow ha]

private theorem centered_abs_rpow_eq (Lx Ly : ℝ) (p : ℝ×(ℝ×ℝ)→ℝ) (r : ℝ) (hr : 0 < r)
    (w : ℝ×(ℝ×ℝ)) :
    |centeredSpaceTimeField Lx Ly p w|^r =
      centeredSpaceTimeField Lx Ly (fun w => |p w|^r) w := by
  unfold centeredSpaceTimeField
  by_cases hw : w.2+(Lx/2,Ly/2) ∈ Icc 0 Lx ×ˢ Icc 0 Ly
  · rw [indicator_of_mem hw, indicator_of_mem hw]
  · rw [indicator_of_notMem hw, indicator_of_notMem hw, abs_zero, Real.zero_rpow hr.ne']

theorem centered_root_gradient_memLp (κ : Measure ℝ) [SFinite κ] (Lx Ly r : ℝ)
    (p : ℝ×(ℝ×ℝ)→ℝ) (hp : MemLp p (ENNReal.ofReal r) (κ.prod (rectangleMeasure Lx Ly)))
    (hr : 0 < r) :
    let q := centeredSpaceTimeField Lx Ly p
    MemLp q (ENNReal.ofReal r) (κ.prod volume) ∧
      (∫ w, |q w|^r ∂κ.prod volume) = ∫ w, |p w|^r ∂κ.prod (rectangleMeasure Lx Ly) := by
  intro q
  have hP := integrable_abs_rpow_of_memLp hr hp
  have hi := centeredSpaceTimeField_integrable_and_integral κ Lx Ly _ hP
  have hEq : (fun w => |q w|^r) = centeredSpaceTimeField Lx Ly (fun w => |p w|^r) :=
    funext (centered_abs_rpow_eq Lx Ly p r hr)
  have ha := hp.aestronglyMeasurable
  have hm : AEStronglyMeasurable q (κ.prod (volume : Measure (ℝ×ℝ))) := by
    have heq := centeredSpaceTimeField_congr_ae κ Lx Ly p (ha.mk p) ha.ae_eq_mk
    have hh := centeredSpaceTimeField_measurable Lx Ly _ ha.stronglyMeasurable_mk.measurable
    exact hh.aestronglyMeasurable.congr heq.symm
  have hI : Integrable (fun w => |q w|^r) (κ.prod (volume : Measure (ℝ×ℝ))) := hEq.symm ▸ hi.1
  exact ⟨memLp_of_integrable_abs_rpow q r hr hm hI, hEq.symm ▸ hi.2⟩

/-- An actual weak spatial derivative on the positive-time window. -/
structure RootDerivative (T δ r : ℝ) (p : ℝ×(ℝ×ℝ)→ℝ) (v : ℝ×ℝ) where
  field : ℝ×(ℝ×ℝ)→ℝ
  measurable : Measurable field
  lp : MemLp field (ENNReal.ofReal r) ((volume.restrict (Icc δ T)).prod volume)
  weak : ∀ φ : smoothCompactSpaceTimeTests,
    (∫ w, field w*φ w ∂(volume.restrict (Icc δ T)).prod volume) =
      -(∫ w,(p w)^(1/r)*spaceTimeTestSpatialDerivative v φ w
        ∂(volume.restrict (Icc δ T)).prod volume)
  fibres : ∀ᵐ t ∂volume.restrict (Icc δ T),
    HasWeakDirectionalDerivative (fun z=>(p (t,z))^(1/r)) (fun z=>field (t,z)) v

/-- Transfer a root bound along the already-selected periodic subsequence.
The weak identities are used only for tests interior to the expanding cell. -/
private theorem selected_root_derivative
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (μ : ProbabilityMeasure (ℝ×ℝ)) (Q : d.WholeSpaceDensityCurve hT 1 (by norm_num) μ)
    (r δ : ℝ) (hr : 1 < r) (hδ : 0 < δ) (hδT : δ < d.T)
    (v : ℝ×ℝ) (hv : v = (1,0) ∨ v = (0,1))
    (D : ℕ → ℝ×(ℝ×ℝ)→ℝ)
    (hD : ∀ k, let g := d.classicalScalarCurve hT k 1 (by norm_num) μ
      let F := d.periodicEntropyFamily hT 1 (by norm_num) μ
      MemLp (D k) (ENNReal.ofReal r) (activeRectMeasure d.T g.initial.Lx g.initial.Ly) ∧
        HasPeriodicSpaceTimeWeakDerivative d.T g.initial.Lx g.initial.Ly
          (fun w => ((F.limit k).density w)^(1/r)) (D k) v)
    (E : ℝ) (hE : 0 ≤ E) (j₀ : ℕ)
    (hbound : ∀ j ≥ j₀, let k := Q.subsequence j
      let g := d.classicalScalarCurve hT k 1 (by norm_num) μ
      (∫ t in δ..d.T, ∫ z, |D k (t,z)|^r ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ E) :
    ∃ G : RootDerivative d.T δ r Q.density v,
      (∫ w, |G.field w|^r ∂(volume.restrict (Icc δ d.T)).prod volume) ≤ E := by
  let κ := volume.restrict (Icc δ d.T)
  let ν := (compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))
  have hsub : Icc δ d.T ⊆ Ioc 0 d.T := fun t ht => ⟨hδ.trans_le ht.1,ht.2⟩
  have hsub' : Icc δ d.T ⊆ Icc 0 d.T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hκ : κ ≤ activeTimeMeasure d.T := Measure.restrict_mono hsub le_rfl
  have hμ : κ.prod volume ≤ ν :=
    Measure.prod_mono (Measure.restrict_mono hsub' le_rfl) le_rfl
  let k := fun j => Q.subsequence (j+j₀)
  have hk : Tendsto k atTop atTop := Q.strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat j₀)
  let g := fun j => d.classicalScalarCurve hT (k j) 1 (by norm_num) μ
  let pn := fun j => d.periodicEntropyFamilyDensity hT 1 (by norm_num) μ (k j)
  let gn := fun j => centeredSpaceTimeField (g j).initial.Lx (g j).initial.Ly (D (k j))
  have hpn (j : ℕ) : Integrable (pn j) ν :=
    d.periodicEntropyFamilyDensity_integrable hT 1 (by norm_num) μ (k j)
  have hpt : Tendsto (fun j => ∫ w, |pn j w-Q.density w| ∂ν) atTop (𝓝 0) :=
    Q.strong_density.comp (tendsto_add_atTop_nat j₀)
  have hLp (j : ℕ) : MemLp (D (k j)) (ENNReal.ofReal r)
      (κ.prod (rectangleMeasure (g j).initial.Lx (g j).initial.Ly)) :=
    (hD (k j)).1.mono_measure (Measure.prod_mono hκ le_rfl)
  have hcenter (j : ℕ) := centered_root_gradient_memLp κ (g j).initial.Lx (g j).initial.Ly r
    (D (k j)) (hLp j) (by linarith)
  have hgi (j : ℕ) : (∫ w, |gn j w|^r ∂κ.prod volume) ≤ E := by
    change (∫ w, |centeredSpaceTimeField (g j).initial.Lx (g j).initial.Ly (D (k j)) w|^r
      ∂κ.prod volume) ≤ E
    rw [(hcenter j).2, integral_prod _ (integrable_abs_rpow_of_memLp (by linarith) (hLp j))]
    have hcc : κ = volume.restrict (Ioc δ d.T) :=
      Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm
    rw [hcc, ← intervalIntegral.integral_of_le hδT.le]
    exact hbound (j+j₀) (Nat.le_add_left _ _)
  have hw (φ : smoothCompactSpaceTimeTests) : ∀ᶠ j in atTop,
      (∫ w,gn j w*φ w ∂κ.prod volume) =
        -(∫ w,(pn j w)^(1/r)*spaceTimeTestSpatialDerivative v φ w ∂κ.prod volume) := by
    filter_upwards [hk.eventually (compact_spaceTime_test_eventually_interior φ)] with j hj
    let F := d.periodicEntropyFamily hT 1 (by norm_num) μ
    let L := F.limit (k j)
    have hLx : 0 < (g j).initial.Lx := (g j).initial.hLx
    have hLy : 0 < (g j).initial.Ly := (g j).initial.hLy
    have hs : ∀ w ∈ tsupport (φ : ℝ×(ℝ×ℝ)→ℝ),
        w.2+((g j).initial.Lx/2,(g j).initial.Ly/2) ∈
          Ioo 0 (g j).initial.Lx ×ˢ Ioo 0 (g j).initial.Ly := by
      intro w hm
      change w.2+((2*driftTorusRadius (k j))/2,(2*driftTorusRadius (k j))/2) ∈
        Ioo 0 (2*driftTorusRadius (k j)) ×ˢ Ioo 0 (2*driftTorusRadius (k j))
      simpa only [show (2*driftTorusRadius (k j))/2 = driftTorusRadius (k j) by ring] using hj w hm
    have hh := centered_periodic_weak_test d.T _ _ hLx hLy
      (fun w => (L.density w)^(1/r)) (D (k j)) v hv (hD (k j)).2 κ hκ φ hs
    have he (w : ℝ×(ℝ×ℝ)) :
        centeredSpaceTimeField (g j).initial.Lx (g j).initial.Ly
          (fun w => (L.density w)^(1/r)) w = (pn j w)^(1/r) := by
      rw [centered_root_eq _ _ _ _ (by positivity)]
      change _ = ((F.systems (k j)).centeredDensity L w)^(1/r)
      rw [(F.systems (k j)).centeredDensity_eq_centeredSpaceTimeField]
    simpa only [gn, he] using hh
  obtain ⟨_,_,G,hG,hGLp,_,hGE,hGw,hfib⟩ := spaceTime_density_root_gradient_limit κ pn Q.density
    (fun j => (hpn j).mono_measure hμ) (Q.integrable.mono_measure hμ)
    (fun j => ae_mono hμ (d.periodicEntropyFamilyDensity_nonnegative hT 1 (by norm_num) μ (k j)))
    (ae_of_all _ Q.nonnegative) (strong_L1_tendsto_mono_measure hμ pn Q.density hpn Q.integrable hpt)
    r hr v gn (fun j => (hcenter j).1) E hE hgi hw
  exact ⟨⟨G,hG,hGLp,hGw,hfib⟩,hGE⟩

/-- Raw factor derivative and its perspective energy for the supplied
inverse-diffusion density. The field is independent of the root exponent. -/
structure FactorDerivative (T δ : ℝ) (p c : ℝ×(ℝ×ℝ)→ℝ) where
  field : ℝ×(ℝ×ℝ)→ℝ
  integrable : Integrable field ((volume.restrict (Icc δ T)).prod volume)
  energy : Integrable (fun w => (field w)^2/c w) ((volume.restrict (Icc δ T)).prod volume)
  weak : ∀ φ : smoothCompactSpaceTimeTests,
    (∫ w, field w*φ w ∂(volume.restrict (Icc δ T)).prod volume) =
      -(∫ w,p w*spaceTimeTestSpatialDerivative (0,1) φ w
        ∂(volume.restrict (Icc δ T)).prod volume)
  zero_weight : ∀ w, c w = 0 → field w = 0

/-- The factor-energy limit uses the same inverse-diffusion density as the
perspective budget. No unweighted Fisher bound is used. -/
theorem factor_derivative_limit
    (T δ : ℝ) (pn cn Dn : ℕ→ℝ×(ℝ×ℝ)→ℝ) (p c : ℝ×(ℝ×ℝ)→ℝ)
    (hpn : ∀ n, Integrable (pn n) ((volume.restrict (Icc δ T)).prod volume))
    (hcn : ∀ n, Integrable (cn n) ((volume.restrict (Icc δ T)).prod volume))
    (hDn : ∀ n, Integrable (Dn n) ((volume.restrict (Icc δ T)).prod volume))
    (hp : Integrable p ((volume.restrict (Icc δ T)).prod volume))
    (hc : Integrable c ((volume.restrict (Icc δ T)).prod volume))
    (hc0 : ∀ᵐ w ∂(volume.restrict (Icc δ T)).prod volume, 0 ≤ c w)
    (hcn0 : ∀ n, ∀ᵐ w ∂(volume.restrict (Icc δ T)).prod volume, 0 ≤ cn n w)
    (hz : ∀ n, ∀ᵐ w ∂(volume.restrict (Icc δ T)).prod volume, cn n w = 0 → Dn n w = 0)
    (hen : ∀ n, Integrable (fun w => (Dn n w)^2/cn n w)
      ((volume.restrict (Icc δ T)).prod volume))
    (B : ℝ) (hB : ∀ᶠ n in atTop,
      (∫ w, (Dn n w)^2/cn n w ∂(volume.restrict (Icc δ T)).prod volume) ≤ B)
    (hw : ∀ φ : smoothCompactSpaceTimeTests, ∀ᶠ n in atTop,
      (∫ w, Dn n w*φ w ∂(volume.restrict (Icc δ T)).prod volume) =
        -(∫ w,pn n w*spaceTimeTestSpatialDerivative (0,1) φ w
          ∂(volume.restrict (Icc δ T)).prod volume))
    (hpl : Tendsto (fun n => ∫ w, |pn n w-p w| ∂(volume.restrict (Icc δ T)).prod volume)
      atTop (𝓝 0))
    (hcl : Tendsto (fun n => ∫ w, |cn n w-c w| ∂(volume.restrict (Icc δ T)).prod volume)
      atTop (𝓝 0)) :
    ∃ G : FactorDerivative T δ p c,
      (∫ w, (G.field w)^2/c w ∂(volume.restrict (Icc δ T)).prod volume) ≤ B := by
  let m := (volume.restrict (Icc δ T)).prod (volume : Measure (ℝ×ℝ))
  have hm (φ : smoothCompactSpaceTimeTests) : AEStronglyMeasurable (spaceTimeTestValue φ) m :=
    φ.property.1.continuous.measurable.aestronglyMeasurable
  have hdm (φ : smoothCompactSpaceTimeTests) :
      AEStronglyMeasurable (spaceTimeTestSpatialDerivative (0,1) φ) m :=
    (spaceTimeTestSpatialDerivative_smooth (0,1) φ).continuous.measurable.aestronglyMeasurable
  have hb (φ : smoothCompactSpaceTimeTests) : ∃ C, ∀ᵐ w ∂m, |spaceTimeTestValue φ w| ≤ C := by
    obtain ⟨C,hC⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
    exact ⟨C,ae_of_all _ (fun w => by
      change |φ w| ≤ C
      simpa only [Real.norm_eq_abs] using hC w)⟩
  have hdb (φ : smoothCompactSpaceTimeTests) :
      ∃ C, ∀ᵐ w ∂m, |spaceTimeTestSpatialDerivative (0,1) φ w| ≤ C := by
    obtain ⟨C,hC⟩ := (spaceTimeTestSpatialDerivative_compact (0,1) φ).exists_bound_of_continuous
      (spaceTimeTestSpatialDerivative_smooth (0,1) φ).continuous
    exact ⟨C,ae_of_all _ (fun w => by simpa only [Real.norm_eq_abs] using hC w)⟩
  obtain ⟨D,hD,hDE,hDw,hDz,hDB⟩ := weighted_derivative_of_strong_limit pn cn Dn p c
    spaceTimeTestValue (spaceTimeTestSpatialDerivative (0,1))
    hpn hcn hDn hp hc hc0 hcn0 hz hen B hB hm hdm hb hdb hw hpl hcl
  exact ⟨⟨D,hD,hDE,hDw,hDz⟩,hDB⟩

private theorem selected_factor_derivative
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (μ : ProbabilityMeasure (ℝ×ℝ))
    (hμ : Integrable (fun z : ℝ×ℝ => Real.exp (2*1*z.2^2)) (μ : Measure (ℝ×ℝ)))
    (Q : d.WholeSpaceDensityCurve hT 1 (by norm_num) μ)
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < d.T) (B : ℝ)
    (hB : ∀ᶠ j in atTop,
      let F := d.periodicEntropyFamily hT 1 (by norm_num) μ
      (∫ t in δ..d.T, (F.dissipation (Q.subsequence j)).timeEnergy t) ≤ B) :
    let c := fun w => (d.eta (w.1,w.2.2))⁻¹^2*Q.density w
    ∃ G : FactorDerivative d.T δ Q.density c,
      (∫ w, (G.field w)^2/c w ∂(volume.restrict (Icc δ d.T)).prod volume) ≤ B := by
  intro c
  let ν := (compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))
  let m := (volume.restrict (Icc δ d.T)).prod (volume : Measure (ℝ×ℝ))
  have hsub : Icc δ d.T ⊆ Icc 0 d.T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hm : m ≤ ν := Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  let F := d.periodicEntropyFamily hT 1 (by norm_num) μ
  let R := fun j => F.dissipation (Q.subsequence j)
  let pn := fun j => d.periodicEntropyFamilyDensity hT 1 (by norm_num) μ (Q.subsequence j)
  let Dn := fun j => d.periodicEntropyFamilyFactorDerivative hT 1 (by norm_num) μ (Q.subsequence j)
  let cn := fun j w => (d.centeredPrimitiveWeight 2 (Q.subsequence j) w)^2*pn j w
  have hweight (j : ℕ) (w : ℝ×(ℝ×ℝ)) : (R j).centeredFactorInverseDensity w = cn j w :=
    d.periodicEntropyFamily_factor_weight hT 1 (by norm_num) μ (Q.subsequence j) w
  have hpn (j : ℕ) : Integrable (pn j) ν :=
    d.periodicEntropyFamilyDensity_integrable hT 1 (by norm_num) μ (Q.subsequence j)
  obtain ⟨hci,hcni,hct⟩ := d.periodicEntropyFamily_weighted_products_tendsto
    hT 1 (by norm_num) μ hμ Q.subsequence Q.strictMono Q.density Q.integrable Q.strong_density 2 2
  have hen (j : ℕ) := (R j).centered_factor_energy
    (d.classicalScalarCurve_profile hT (Q.subsequence j) 1 (by norm_num) μ) δ hδ hδT
  have ht (φ : smoothCompactSpaceTimeTests) := Q.strictMono.tendsto_atTop.eventually
    (d.periodicEntropyFamily_factor_test_eventually hT 1 (by norm_num) μ δ hδ φ)
  apply factor_derivative_limit d.T δ pn cn Dn Q.density c
    (fun j => (hpn j).mono_measure hm) (fun j => (hcni j).mono_measure hm)
    (fun j => (hen j).1) (Q.integrable.mono_measure hm) (hci.mono_measure hm)
    (ae_of_all _ (fun w => mul_nonneg (sq_nonneg _) (Q.nonnegative w)))
    (fun j => by simp only [← hweight j]; exact (hen j).2.2.1)
    (fun j => ae_of_all _ (fun w hz => (R j).centeredFactorInverseDensity_zero w ((hweight j w).trans hz)))
    (fun j => by simp only [← hweight j]; exact (hen j).2.2.2.1) B
    (hB.mono (fun j hj => by simp only [← hweight j]; exact (hen j).2.2.2.2.trans hj)) ht
    (strong_L1_tendsto_mono_measure hm pn Q.density hpn Q.integrable Q.strong_density)
    (strong_L1_tendsto_mono_measure hm cn c hcni hci hct)

/-- Uniform root and factor-energy bounds on the concrete cutoff laws used
by the core witness. All estimates concern the chosen densities, and the raw
factor field is chosen independently of the exponent. -/
theorem uniform_log_root_gradients
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ×ℝ)}
    {hpos : ∀ᵐ z ∂(μ : Measure (ℝ×ℝ)), 0 < z.2}
    {hprice : Integrable (fun z : ℝ×ℝ => Real.exp z.1) (μ : Measure (ℝ×ℝ))}
    (W : HestonCoreWitness A P μ hpos hprice)
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ×ℝ => z.2^m) (μ : Measure (ℝ×ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ×ℝ => z.2^(-p)) (μ : Measure (ℝ×ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T) :
    let G := g0_approximation_family A P μ hpos hprice
    let pn := fun n => (G n).curve.density
    let c := fun n w => ((regularized_coefficients A P n).eta (w.1,w.2.2))⁻¹^2*pn n w
    (∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∃ D : FactorDerivative A.T δ (pn n) (c n),
      (∫ w, (D.field w)^2/c n w ∂(volume.restrict (Icc δ A.T)).prod volume) ≤ B) ∧
    (∀ r : ℝ, 1 < r → r < 2*P.nu/(1+P.nu) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
        ∃ (Dx : RootDerivative A.T δ r (W.limit.approximationDensity n) (1,0))
          (Dy : RootDerivative A.T δ r (W.limit.approximationDensity n) (0,1)),
          (∫ w, |Dx.field w|^r ∂(volume.restrict (Icc δ A.T)).prod volume) ≤ B ∧
          (∫ w, |Dy.field w|^r ∂(volume.restrict (Icc δ A.T)).prod volume) ≤ B) := by
  intro G pn c
  constructor
  · obtain ⟨_,_,B,_,_,hB,hbudget⟩ :=
      periodic_energy_budget A P μ hpos hprice hpositive hinverse δ hδ hδT
    refine ⟨B,hB,?_⟩
    intro n
    let d := regularized_coefficients A P n
    let Q := (G n).curve
    let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
    let I := initial_log_approximation μ hpos
    have hg := I.gaussian n 2 (by norm_num)
    rw [I.actual n] at hg
    obtain ⟨j₀,hj⟩ := hbudget n
    have he : ∀ᶠ j in atTop, (∫ t in δ..d.T, (F.dissipation (Q.subsequence j)).timeEnergy t) ≤ B :=
      (eventually_ge_atTop j₀).mono (fun j hj₀ => (hj j hj₀).1)
    exact selected_factor_derivative d A.T_pos (clippedInitialLaw μ n)
      (by simpa only [mul_one] using hg) Q δ hδ hδT B he
  · intro r hr hrν
    obtain ⟨hr2,_,_⟩ := heston_root_exponents P r hr hrν
    obtain ⟨B,hB,hbudget⟩ :=
      periodic_root_energy_tails A P μ hpos hprice hpositive hinverse r hr hrν δ hδ hδT
    refine ⟨B,hB,?_⟩
    intro n
    let d := regularized_coefficients A P (W.limit.index n)
    let Q := (G (W.limit.index n)).curve
    let m := clippedInitialLaw μ (W.limit.index n)
    let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) m
    let Dx := fun k w => rootGradient (1/r) ((F.limit k).density w) (F.weakGradientFamily.price k w)
    let Dy := fun k => (F.dissipation k).factorRootDerivative r
    obtain ⟨j₀,hj⟩ := hbudget (W.limit.index n)
    obtain ⟨X,hX⟩ := selected_root_derivative d A.T_pos m Q r δ hr hδ hδT (1,0) (Or.inl rfl) Dx
      (fun k => F.weakGradientFamily.roots k r hr hr2) B hB j₀ (fun j hj₀ => (hj j hj₀).1)
    obtain ⟨Y,hY⟩ := selected_root_derivative d A.T_pos m Q r δ hr hδ hδT (0,1) (Or.inr rfl) Dy
      (fun k => (F.dissipation k).actual_weak_factor_root
        (d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) m) r hr hr2 |>.2)
      B hB j₀ (fun j hj₀ => (hj j hj₀).2.1)
    exact ⟨X,Y,hX,hY⟩

end
end LSV.Heston

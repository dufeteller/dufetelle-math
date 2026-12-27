/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Estimates.PeriodicMoments
import LSV.Heston.Estimates.EntropyEnergy
import LSV.Heston.Estimates.LocalCompactness
import LSV.Classical.OriginalUniformMollificationError

/-! Local mollification at the first inverse-moment endpoint. -/

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV.Heston
noncomputable section

open OriginalLSVCoefficientValues HestonPreparation

private theorem raw_price_slice_bound {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (r : S.DissipationRepresentative L)
    (D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0))
    (hz : ∀ w, L.density w=0 → D w=0)
    (amin : ℝ) (hmin : 0<amin) (ha : ∀ t∈Icc 0 g.T, ∀ x, amin≤g.a (t,x)) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      (∫ z, |D (t,z)| ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤
        3*(S.scalarScorePowerMoment 1 t+
          2*Real.sqrt (r.timeEnergy t/amin)*
            Real.sqrt (∫ z, L.density (t,z)/(S.actualPriceWeight L (t,z))
              ∂rectangleMeasure g.initial.Lx g.initial.Ly)) := by
  let ϕ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Lx)
  let ψ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Ly)
  let ν := rectangleMeasure g.initial.Lx g.initial.Ly
  have hp0 := (S.actual_density_active_rect_L1 L).2.1
  have hmass := S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  filter_upwards [hw.1.prod_right_ae,hw.2.1.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,
    Measure.ae_ae_of_ae_prod hmass,S.actual_raw_price_marginal_derivative L D hw,
    r.actual_centered_price_score_energy hg D hw hz amin hmin ha,S.actualPriceWeight_positive hg L,
    S.actualPriceWeight_inverse_power_integrable hg L 1 le_rfl,ae_restrict_mem measurableSet_Ioc]
    with t hp hD h0 hmass hmargin hE hW hM ht
  let p := fun z => L.density (t,z)
  let σ : ℝ × ℝ → ℝ := fun z => D (t,z)/p z
  let m := fun x => S.rawPriceDerivativeMean L D (t,x)
  let w := fun z => S.actualPriceWeight L (t,z)
  have ht' : t∈Icc 0 g.T := ⟨ht.1.le,ht.2⟩
  have hDscore (z : ℝ × ℝ) : D (t,z) = p z*σ z := weak_score_identity _ _ (hz (t,z))
  have hσp : Integrable (fun z => σ z*p z) ν :=
    hD.congr (ae_of_all _ (fun z => (hDscore z).trans (mul_comm _ _)))
  have hσmean : ∀ᵐ x ∂ϕ,
      (∫ y, σ (x,y)*p (x,y) ∂ψ) = g.q (t,x)*(g.qx (t,x)/g.q (t,x)) := by
    filter_upwards [hmargin] with x hx
    have hh : (∫ y, σ (x,y)*p (x,y) ∂ψ) = g.qx (t,x) := by
      rw [← hx]
      apply integral_congr_ae
      exact ae_of_all _ (fun y => (mul_comm _ _).trans (hDscore (x,y)).symm)
    rw [hh]
    field_simp [ne_of_gt (g.positive_q t ht' x)]
  have he : (fun z => |σ z| * p z) =ᵐ[ν] (fun z => |D (t,z)|) := by
    filter_upwards [h0] with z hpz
    rw [hDscore z,abs_mul,abs_of_nonneg hpz,mul_comm]
  have hσa : Integrable (fun z => |σ z| * p z) ν := hD.abs.congr he.symm
  have hqc : Continuous (fun x => g.q (t,x)) := g.continuous_q.comp (continuous_const.prodMk continuous_id)
  have hqxc : Continuous (fun x => g.qx (t,x)) := g.continuous_qx.comp (continuous_const.prodMk continuous_id)
  have hS : Integrable (fun x => g.q (t,x)*|g.qx (t,x)/g.q (t,x)|) ϕ :=
    (hqc.mul ((hqxc.div hqc (fun x => (g.positive_q t ht' x).ne')).abs)).integrableOn_Icc
  have hMi : Integrable (fun z => p z*(w z)^(-(1:ℝ))) (ϕ.prod ψ) := hM
  have hraw := raw_price_L1_slice ϕ ψ p σ w (fun x => g.q (t,x))
    (fun x => g.qx (t,x)/g.q (t,x)) m hp h0 (ae_of_all _ (g.positive_q t ht'))
    hmass hσp hσmean hσa hS hW hE.1 hMi
  have hI : (∫ z, p z*(w z)^(-(1:ℝ)) ∂ν) = ∫ z, p z/w z ∂ν := by
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by
      change p z*(w z)^(-(1:ℝ))=p z/w z
      rw [Real.rpow_neg_one,div_eq_mul_inv])
  have hJ : (∫ x, g.q (t,x)*|g.qx (t,x)/g.q (t,x)| ∂ϕ) = S.scalarScorePowerMoment 1 t := by
    simp only [ClassicalSelectedFiniteDensitySequence.scalarScorePowerMoment,Real.rpow_one,ϕ]
  change (∫ z,|σ z| * p z ∂ν) ≤ 3*((∫ x, g.q (t,x)*|g.qx (t,x)/g.q (t,x)| ∂ϕ)+
    2*(∫ z, p z*w z*(σ z-m z.1)^2 ∂ν)^((1:ℝ)/2)*
      (∫ z,p z*(w z)^(-(1:ℝ)) ∂ν)^((1:ℝ)/2)) at hraw
  rw [integral_congr_ae he,hJ,hI,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hraw
  have hb := Real.sqrt_le_sqrt hE.2
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤2))
    (Real.sqrt_nonneg (∫ z,p z/w z ∂ν))
  change 2*Real.sqrt (∫ z, p z*w z*(σ z-m z.1)^2 ∂ν)*Real.sqrt (∫ z,p z/w z ∂ν) ≤
    2*Real.sqrt (r.timeEnergy t/amin)*Real.sqrt (∫ z,p z/w z ∂ν) at hs
  exact hraw.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) (by norm_num))

private theorem raw_factor_slice_bound {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (r : S.DissipationRepresentative L) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      (∫ z, |r.Dy (t,z)| ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤
        1+r.weakInverseFactorMoment t*r.timeEnergy t := by
  have hQ : Integrable (fun w : ℝ × (ℝ × ℝ) => L.density w/(g.timeEta (w.1,w.2.2))^2)
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) := by
    have hh := (S.actual_factor_inverse_density_L1 hg L).1
    change Integrable (fun w => ((g.timeEta (w.1,w.2.2))^2)⁻¹*L.density w) _ at hh
    simpa only [div_eq_mul_inv,mul_comm] using hh
  have hp0 := (S.actual_density_active_rect_L1 L).2.1
  filter_upwards [Measure.ae_ae_of_ae_prod hp0,r.wy.2.1.prod_right_ae,hQ.prod_right_ae,
    r.iy.prod_right_ae,r.actual_weak_factor_energy_le_total hg] with t hp hd hq hi he
  have h := weak_density_factor_variation_weighted_bound (fun z => L.density (t,z))
    (fun z => r.Dy (t,z)) (fun z => g.timeEta (t,z.2)) hp
    (ae_of_all _ (fun z => ((g.coeff t).peta z.2).ne'))
    (ae_of_all _ (fun z => r.zy (t,z))) hd hq hi
  change (∫ z,|r.Dy (t,z)| ∂rectangleMeasure g.initial.Lx g.initial.Ly)^2 ≤
    r.weakInverseFactorMoment t*r.weakFactorEnergy t at h
  have hb := h.trans (mul_le_mul_of_nonneg_left he.2.2 he.1)
  nlinarith only [hb,sq_nonneg ((∫ z,|r.Dy (t,z)|
    ∂rectangleMeasure g.initial.Lx g.initial.Ly)-1/2)]

private theorem integrate_slice_affine_bound {g : ClassicalPeriodicScalarCurve}
    {S : ClassicalSelectedFiniteDensitySequence g} {L : S.StrongDensityLimit}
    (r : S.DissipationRepresentative L) (δ : ℝ) (hδ : 0<δ) (hδT : δ<g.T)
    (D : ℝ × (ℝ × ℝ) → ℝ)
    (hi : Integrable D (activeRectMeasure g.T g.initial.Lx g.initial.Ly))
    (M K B : ℝ) (hK : 0≤K) (hB : (∫ t in δ..g.T,r.timeEnergy t) ≤ B)
    (h : ∀ᵐ t ∂volume.restrict (Icc δ g.T),
      (∫ z, |D (t,z)| ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ M+K*r.timeEnergy t) :
    let κ := volume.restrict (Icc δ g.T)
    let ν := rectangleMeasure g.initial.Lx g.initial.Ly
    Integrable D (κ.prod ν) ∧ (∫ w, |D w| ∂κ.prod ν) ≤ (g.T-δ)*M+K*B := by
  intro κ ν
  have hsub : Icc δ g.T ⊆ Ioc 0 g.T := fun t ht => ⟨hδ.trans_le ht.1,ht.2⟩
  have hle : κ ≤ activeTimeMeasure g.T := Measure.restrict_mono hsub le_rfl
  have hi' : Integrable D (κ.prod ν) := hi.mono_measure (Measure.prod_mono hle le_rfl)
  have he : Integrable r.timeEnergy κ :=
    r.energy_integrable.integral_prod_left.mono_measure hle
  have hEq : (∫ t, r.timeEnergy t ∂κ) = ∫ t in δ..g.T, r.timeEnergy t := by
    rw [intervalIntegral.integral_of_le hδT.le,restrict_Ioc_eq_restrict_Icc]
  refine ⟨hi',?_⟩
  rw [integral_prod _ hi'.abs]
  calc
    _ ≤ ∫ t, M+K*r.timeEnergy t ∂κ :=
      integral_mono_ae hi'.abs.integral_prod_left ((integrable_const M).add (he.const_mul K)) h
    _ = (g.T-δ)*M+K*(∫ t in δ..g.T,r.timeEnergy t) := by
      rw [integral_add (integrable_const M) (he.const_mul K),integral_const_mul,hEq]
      simp [κ,integral_const,measureReal_def,Real.volume_Icc,hδT.le]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hB hK)

/-- Raw derivative bounds only on the periodic cell. They use the first
conditional inverse moment in the price direction. -/
private theorem periodic_raw_L1_tails
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let c := (G n).curve
      let d := regularized_coefficients A P n
      let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := c.subsequence j
        let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
        let κ := (volume.restrict (Icc δ A.T)).prod (rectangleMeasure g.initial.Lx g.initial.Ly)
        let D := F.weakGradientFamily.price k
        let Dy := (F.dissipation k).Dy
        Integrable D κ ∧ Integrable Dy κ ∧
        (∫ w, |D w| ∂κ) ≤ B ∧ (∫ w, |Dy w| ∂κ) ≤ B := by
  intro G
  obtain ⟨C,U,E,_,_,hE,hEtail⟩ := periodic_energy_budget A P μ hpos hprice hpositive hinverse δ hδ hδT
  obtain ⟨Q,hQ,hQtail⟩ := cir_torus_rectangle_inverse_factor_budget A P μ
    hpos hprice hpositive hinverse
  obtain ⟨W,hW,hWtail⟩ := cir_torus_conditional_budget_tails A P μ
    hpos hprice hpositive hinverse 1 le_rfl P.one_lt_nu
  obtain ⟨Cs,hCs,hscore⟩ := (regularized_coefficients A P 0).scalarClassicalDensity_uniform_scores
    A.T_pos A.K 1 A.K_nonneg zero_lt_one A.D A.DD A.measurable_D A.measurable_DD
    A.derivative_bounds A.weak
  let J := Cs*(1+(1/δ)^((1 : ℝ)/2))
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let M := 3*(J+2*Real.sqrt W)
  let K := 6*Real.sqrt W/A.amin
  let Bx := (A.T-δ)*M+K*E
  let By := (A.T-δ)+Q*E
  have hK : 0≤K := div_nonneg (by positivity) A.amin_pos.le
  have hBx : 0≤Bx := add_nonneg
    (mul_nonneg (sub_nonneg.mpr hδT.le) (by dsimp [M]; positivity)) (mul_nonneg hK hE)
  have hBy : 0≤By := add_nonneg (sub_nonneg.mpr hδT.le) (mul_nonneg hQ.le hE)
  refine ⟨Bx+By,add_nonneg hBx hBy,?_⟩
  intro n c d F
  obtain ⟨je,hje⟩ := hEtail n
  obtain ⟨jq,hjq⟩ := hQtail n
  obtain ⟨jw,hjw⟩ := hWtail n
  have hTset : Icc δ A.T ⊆ Ioc 0 A.T := fun t ht => ⟨hδ.trans_le ht.1,ht.2⟩
  have hCset : Icc δ A.T ⊆ Icc 0 A.T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  refine ⟨max je (max jq jw),?_⟩
  intro j hj k g κ D Dy
  let S := F.systems k
  let L := F.limit k
  let r := F.dissipation k
  let hg := d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  have hE' := (hje j ((le_max_left _ _).trans hj)).1
  have hQ' := hjq j ((le_max_left jq jw).trans ((le_max_right je _).trans hj))
  have hW' := hjw j ((le_max_right jq jw).trans ((le_max_right je _).trans hj))
  have ha (t : ℝ) (_ : t∈Icc 0 g.T) (x : ℝ) : A.amin≤g.a (t,x) := by
    have hh := (d.scalarWeakInput_identification A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)).1
    change g.a = _ at hh
    rw [hh]
    exact ((originalLocalVarianceApproximation_properties A.T A.amin A.amax A.K
      A.amin_pos A.amin_le_amax A.K_nonneg A.a A.D A.DD A.measurable_a A.measurable_D
      A.measurable_DD A.bounds A.derivative_bounds A.weak).2.2.1 k _).1
  have hpriceRaw := raw_price_slice_bound S hg L r D (F.weakGradientFamily.weak_price k)
    (F.weakGradientFamily.zero_price k) A.amin A.amin_pos ha
  have hmK : ∀ᵐ t ∂volume.restrict (Icc δ A.T),
      (∫ z, |D (t,z)| ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ M+K*r.timeEnergy t := by
    have hJs : ∀ᵐ t ∂volume.restrict (Icc δ A.T), t∈Ioc δ A.T := by
      rw [← restrict_Ioc_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hTset hpriceRaw,
      ae_restrict_of_ae_restrict_of_subset hTset hW',
      ae_restrict_of_ae_restrict_of_subset hTset (r.timeEnergy_nonnegative hg),hJs]
      with t hb hw he ht
    have hs : S.scalarScorePowerMoment 1 t ≤ J := by
      have hh := hscore k 1 (by norm_num) (clippedInitialLaw μ n) t ⟨hδ.trans ht.1,ht.2⟩
      change S.scalarScorePowerMoment 1 t ≤ Cs*(1+(1/t)^((1 : ℝ)/2)) at hh
      have hr := Real.rpow_le_rpow (one_div_nonneg.mpr (hδ.trans ht.1).le)
        (one_div_le_one_div_of_le hδ ht.1.le) (by norm_num : (0 : ℝ) ≤ 1/2)
      exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) hCs.le)
    have hInv : (∫ z, L.density (t,z)/(S.actualPriceWeight L (t,z))
        ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ W := by
      have hh := hw.2.2.2.1
      simp only [Real.rpow_one] at hh
      change (∫ z, (S.actualPriceWeight L (t,z))⁻¹*L.density (t,z)
        ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ W at hh
      rw [show (fun z => L.density (t,z)/(S.actualPriceWeight L (t,z))) =
        (fun z => (S.actualPriceWeight L (t,z))⁻¹*L.density (t,z)) by
          funext z; rw [div_eq_inv_mul]]
      exact hh
    have he0 : 0 ≤ r.timeEnergy t/A.amin := div_nonneg he A.amin_pos.le
    have hsqrt : Real.sqrt (r.timeEnergy t/A.amin) ≤ 1+r.timeEnergy t/A.amin := by
      nlinarith only [Real.sq_sqrt he0,sq_nonneg (Real.sqrt (r.timeEnergy t/A.amin)-1/2)]
    have hterm := mul_le_mul hsqrt (Real.sqrt_le_sqrt hInv)
      (Real.sqrt_nonneg _) (by linarith : 0 ≤ 1+r.timeEnergy t/A.amin)
    calc
      _ ≤ 3*(J+2*((1+r.timeEnergy t/A.amin)*Real.sqrt W)) := by
        apply hb.trans
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [mul_assoc]
        exact add_le_add hs (mul_le_mul_of_nonneg_left hterm (by norm_num))
      _ = _ := by dsimp [M,K]; ring
  have hmQ : ∀ᵐ t ∂volume.restrict (Icc δ A.T),
      (∫ z, |Dy (t,z)| ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ 1+Q*r.timeEnergy t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hTset (raw_factor_slice_bound S hg L r),
      ae_restrict_of_ae_restrict_of_subset hCset hQ',
      ae_restrict_of_ae_restrict_of_subset hTset (r.timeEnergy_nonnegative hg)]
      with t hb hq he
    exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hq he))
  have hx := integrate_slice_affine_bound r δ hδ hδT D
    (F.weakGradientFamily.weak_price k).2.1 M K E hK hE' hmK
  have hy := integrate_slice_affine_bound r δ hδ hδT Dy r.wy.2.1 1 Q E hQ.le hE' hmQ
  have hy' : (∫ w, |Dy w| ∂κ) ≤ By := by
    calc
      _ ≤ (g.T-δ)*1+Q*E := hy.2
      _ = By := by rw [show g.T=A.T from rfl,mul_one]
  exact ⟨hx.1,hy.1,hx.2.trans (le_add_of_nonneg_right hBy),hy'.trans (le_add_of_nonneg_left hBx)⟩

private theorem periodic_local_mollification_tails
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T)
    (χ : ℝ × ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) :
    let G := g0_approximation_family A P μ hpos hprice
    let κ := (volume.restrict (Icc δ A.T)).prod (volume : Measure (ℝ × ℝ))
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let c := (G n).curve
      let d := regularized_coefficients A P n
      let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := c.subsequence j
        let p := (F.systems k).localizedCenteredDensity (F.limit k) χ
        Integrable p κ ∧ ∀ m : ℕ,
          (∫ w, |spatialMollification m p w-p w| ∂κ) ≤ B/((m:ℝ)+1) := by
  intro G κ
  obtain ⟨C,hC,hraw⟩ := periodic_raw_L1_tails A P μ hpos hprice hpositive hinverse δ hδ hδT
  obtain ⟨N,hN⟩:=compact_cutoff_eventually_interior χ hcχ
  obtain ⟨B,hB,hbχ,_,_⟩:=smooth_compact_spatial_bounded_lipschitz χ hχ hcχ
  have hdx : ContDiff ℝ ∞ (fun z=>fderiv ℝ χ z (1,0)):=
    (show ContDiff ℝ ∞ (fderiv ℝ χ) from hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hdy : ContDiff ℝ ∞ (fun z=>fderiv ℝ χ z (0,1)):=
    (show ContDiff ℝ ∞ (fderiv ℝ χ) from hχ.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨Bx,hBx,hbx,_,_⟩:=smooth_compact_spatial_bounded_lipschitz _ hdx (hcχ.fderiv_apply ℝ (1,0))
  obtain ⟨By,hBy,hby,_,_⟩:=smooth_compact_spatial_bounded_lipschitz _ hdy (hcχ.fderiv_apply ℝ (0,1))
  refine ⟨2*(2*B*C+(Bx+By)*(A.T-δ)),by positivity,?_⟩
  intro n c d F
  obtain ⟨jr,hjr⟩ := hraw n
  let G := F.weakGradientFamily
  have hk : ∀ᶠ j in atTop, N ≤ c.subsequence j :=
    c.strictMono.tendsto_atTop.eventually (eventually_ge_atTop N)
  obtain ⟨jc,hjc⟩ := eventually_atTop.1 hk
  refine ⟨max jc jr,?_⟩
  intro j hj k
  have hn := hjc j ((le_max_left jc jr).trans hj)
  let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  let S := F.systems k
  let L := F.limit k
  let τ:=volume.restrict (Icc δ A.T)
  let p:=S.localizedCenteredDensity L χ
  let px:=S.localizedCenteredGradient L (G.price k) χ (1,0)
  let py:=S.localizedCenteredGradient L (F.dissipation k).Dy χ (0,1)
  have hsχ : ∀ z∈tsupport χ,z+(g.initial.Lx/2,g.initial.Ly/2)∈
      Ioo 0 g.initial.Lx ×ˢ Ioo 0 g.initial.Ly := by
    intro z hz
    change z+((2*driftTorusRadius k)/2,(2*driftTorusRadius k)/2)∈
      Ioo 0 (2*driftTorusRadius k) ×ˢ Ioo 0 (2*driftTorusRadius k)
    simpa only [show (2*driftTorusRadius k)/2=driftTorusRadius k by ring] using hN k hn z hz
  have hsc : ∀ z∈tsupport χ,z+(g.initial.Lx/2,g.initial.Ly/2)∈
      Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly := fun z hz=>
    ⟨⟨(hsχ z hz).1.1.le,(hsχ z hz).1.2.le⟩,⟨(hsχ z hz).2.1.le,(hsχ z hz).2.2.le⟩⟩
  have hip : Integrable L.density (τ.prod (rectangleMeasure g.initial.Lx g.initial.Ly)):=
    (L1.integrable_coeFn L.density).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  obtain ⟨hix,hiy,hxb,hyb⟩:=hjr j ((le_max_right jc jr).trans hj)
  have hpx:=centered_cutoff_gradient_spaceTime_L1 τ g.initial.Lx g.initial.Ly
    L.density (G.price k) hip hix χ hχ hcχ (1,0) B Bx hB hBx hbχ hbx hsc
  have hpy:=centered_cutoff_gradient_spaceTime_L1 τ g.initial.Lx g.initial.Ly
    L.density (F.dissipation k).Dy hip hiy χ hχ hcχ (0,1) B By hB hBy hbχ hby hsc
  have hm:=S.actual_density_time_slab_L1 (d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n))
    L δ A.T hδ.le hδT.le le_rfl
  have hip' : Integrable p (τ.prod volume):=by
    exact ((S.centeredDensity_integrable_nonnegative L).1.mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)).bdd_mul
        (hχ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
        (ae_of_all _ (fun w=>by simpa only [Real.norm_eq_abs] using hbχ w.2))
  refine ⟨hip',?_⟩
  intro m
  have hsub : Icc δ A.T⊆Ioc 0 A.T:=fun t ht=>⟨hδ.trans_le ht.1,ht.2⟩
  have hle : τ≤activeTimeMeasure A.T:=Measure.restrict_mono_set (μ:=volume) hsub
  have hwx:=(S.actual_centered_cutoff_price_derivative_timewise L (G.price k)
    (G.weak_price k) χ hχ hcχ hsχ).filter_mono (ae_mono hle)
  have hwy:=(S.actual_centered_cutoff_factor_derivative_timewise L (F.dissipation k).Dy
    (F.dissipation k).wy χ hχ hcχ hsχ).filter_mono (ae_mono hle)
  have hw : ∀ᵐ t ∂τ,
      (∀ φ : smoothCompactTests,(∫ z,px (t,z)*φ z ∂volume)=
        -(∫ z,p (t,z)*smoothTestDerivative (1,0) φ z ∂volume)) ∧
      (∀ φ : smoothCompactTests,(∫ z,py (t,z)*φ z ∂volume)=
        -(∫ z,p (t,z)*smoothTestDerivative (0,1) φ z ∂volume)) := by
    filter_upwards [hwx,hwy] with t hx hy
    exact ⟨hx.2.2,hy.2.2⟩
  have he:=weak_spatialMollification_L1_error τ p px py
    (S.localizedCenteredDensity_measurable L χ hχ.continuous.measurable)
    hip' hpx.1 hpy.1 hw m
  have hx : (∫ w,|px w| ∂τ.prod volume)≤B*C+Bx*(A.T-δ):=by
    have hh:=hpx.2
    change (∫ w,|px w| ∂τ.prod volume)≤B*(∫ w,|G.price k w| ∂τ.prod (rectangleMeasure g.initial.Lx g.initial.Ly))+Bx*(∫ w,|L.density w| ∂τ.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) at hh
    rw [hm] at hh
    have hmul:=mul_le_mul_of_nonneg_left hxb hB
    change B*(∫ w,|G.price k w| ∂τ.prod (rectangleMeasure g.initial.Lx g.initial.Ly))≤B*C at hmul
    linarith
  have hy : (∫ w,|py w| ∂τ.prod volume)≤B*C+By*(A.T-δ):=by
    have hh:=hpy.2
    change (∫ w,|py w| ∂τ.prod volume)≤B*(∫ w,|(F.dissipation k).Dy w| ∂τ.prod (rectangleMeasure g.initial.Lx g.initial.Ly))+By*(∫ w,|L.density w| ∂τ.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) at hh
    rw [hm] at hh
    have hmul:=mul_le_mul_of_nonneg_left hyb hB
    change B*(∫ w,|(F.dissipation k).Dy w| ∂τ.prod (rectangleMeasure g.initial.Lx g.initial.Ly))≤B*C at hmul
    linarith
  apply he.trans
  have hbxy : (∫ w,|px w| ∂τ.prod volume)+(∫ w,|py w| ∂τ.prod volume)≤
      2*B*C+(Bx+By)*(A.T-δ):=by linarith
  calc
    _ ≤ (2/((m:ℝ)+1))*(2*B*C+(Bx+By)*(A.T-δ)) :=
      mul_le_mul_of_nonneg_left hbxy (by positivity)
    _ = _ := by ring


private theorem spatial_mollification_error_comparison
    (τ : Measure ℝ) [SFinite τ] (m : ℕ) (p q : ℝ × (ℝ × ℝ) → ℝ)
    (hpm : Measurable p) (hqm : Measurable q)
    (hp : Integrable p (τ.prod volume)) (hq : Integrable q (τ.prod volume)) :
    (∫ w, |spatialMollification m p w-p w| ∂τ.prod volume) ≤
      2*(∫ w, |p w-q w| ∂τ.prod volume)+(∫ w, |spatialMollification m q w-q w| ∂τ.prod volume) := by
  let f := fun w => p w-q w
  let F := spatialMollification m f
  let G := fun w => spatialMollification m q w-q w
  have hf : Integrable f (τ.prod volume) := hp.sub hq
  have hF : Integrable F (τ.prod volume) :=
    spatialMollification_integrable τ m f (hpm.sub hqm) hf
  have hG : Integrable G (τ.prod volume) :=
    (spatialMollification_integrable τ m q hqm hq).sub hq
  have hP := (spatialMollification_integrable τ m p hpm hp).sub hp
  have hlin : ∀ᵐ w ∂τ.prod (volume : Measure (ℝ × ℝ)),
      F w = spatialMollification m p w-spatialMollification m q w := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp.prod_right_ae,
      Measure.quasiMeasurePreserving_fst.ae hq.prod_right_ae] with w hpt hqt
    exact congrFun (lsvMollify_sub m _ _ hpt hqt) w.2
  have hdom : ∀ᵐ w ∂τ.prod (volume : Measure (ℝ × ℝ)),
      |spatialMollification m p w-p w| ≤ |F w|+|f w|+|G w| := by
    filter_upwards [hlin] with w hw
    have he : spatialMollification m p w-p w = (F w-f w)+G w := by
      dsimp [f,G]
      rw [hw]
      ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hc : (∫ w, |F w| ∂τ.prod volume) ≤ ∫ w, |f w| ∂τ.prod volume := by
    rw [integral_prod _ hF.abs,integral_prod _ hf.abs]
    apply integral_mono_ae hF.abs.integral_prod_left hf.abs.integral_prod_left
    filter_upwards [hf.prod_right_ae] with t ht
    exact lsvMollify_L1_le m _ ht
  have hh := integral_mono_ae hP.abs ((hF.abs.add hf.abs).add hG.abs) hdom
  change _ ≤ ∫ w, (|F w|+|f w|)+|G w| ∂τ.prod volume at hh
  have hsum := integral_add (hF.abs.add hf.abs) hG.abs
  have hsum' := integral_add hF.abs hf.abs
  simp only [Pi.add_apply] at hsum hsum'
  rw [hsum,hsum'] at hh
  exact hh.trans (by dsimp only [f,G] at hc ⊢; linarith)

theorem uniform_local_mollification_error
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T)
    (χ : ℝ × ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) :
    let G := g0_approximation_family A P μ hpos hprice
    let κ := (volume.restrict (Icc δ A.T)).prod (volume : Measure (ℝ × ℝ))
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let p := fun w => χ w.2*(G n).curve.density w
      Integrable p κ ∧ ∀ m : ℕ,
        (∫ w, |spatialMollification m p w-p w| ∂κ) ≤ B/((m:ℝ)+1) := by
  intro G κ
  obtain ⟨B,hB,h⟩ :=
    periodic_local_mollification_tails A P μ hpos hprice hpositive hinverse δ hδ hδT χ hχ hcχ
  obtain ⟨K,hK,hχb,_,_⟩ := smooth_compact_spatial_bounded_lipschitz χ hχ hcχ
  let τ := (volume : Measure ℝ).restrict (Icc δ A.T)
  let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
  have hsub : Icc δ A.T ⊆ Icc 0 A.T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hle : κ ≤ Ω := Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hχm := hχ.continuous.measurable.comp (measurable_snd :
    Measurable (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ))
  refine ⟨B,hB,?_⟩
  intro n p
  let c := (G n).curve
  let d := regularized_coefficients A P n
  let p' := fun j => d.periodicEntropyFamilyDensity A.T_pos 1 (by norm_num)
    (clippedInitialLaw μ n) (c.subsequence j)
  let q := fun j (w : ℝ × (ℝ × ℝ)) => χ w.2*p' j w
  have hi (j : ℕ) : Integrable (p' j) Ω :=
    d.periodicEntropyFamilyDensity_integrable A.T_pos 1 (by norm_num)
      (clippedInitialLaw μ n) (c.subsequence j)
  have hpm : Measurable p := hχm.mul c.measurable
  have hqm (j : ℕ) : Measurable (q j) := by
    let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
    exact (F.systems (c.subsequence j)).localizedCenteredDensity_measurable
      (F.limit (c.subsequence j)) χ hχ.continuous.measurable
  have hχbκ : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂κ, ‖χ w.2‖ ≤ K :=
    ae_of_all _ (fun w => hχb w.2)
  have hip : Integrable p κ := (c.integrable.mono_measure hle).bdd_mul
    hχm.aestronglyMeasurable hχbκ
  have hiq (j : ℕ) : Integrable (q j) κ := ((hi j).mono_measure hle).bdd_mul
    hχm.aestronglyMeasurable hχbκ
  refine ⟨hip,?_⟩
  intro m
  have ht := strong_L1_tendsto_mono_measure hle p' c.density hi c.integrable c.strong_density
  let e := fun j => ∫ w, |p w-q j w| ∂κ
  have he : Tendsto e atTop (𝓝 0) := by
    have hk := ht.const_mul K
    rw [mul_zero] at hk
    refine squeeze_zero (fun j => integral_nonneg (fun _ => abs_nonneg _)) (fun j => ?_) hk
    change e j ≤ K*(∫ w,|p' j w-c.density w| ∂κ)
    rw [← integral_const_mul]
    apply integral_mono (hip.sub (hiq j)).abs ((((hi j).sub c.integrable).mono_measure hle).abs.const_mul K)
    intro w
    change |χ w.2*c.density w-χ w.2*p' j w| ≤ K*|p' j w-c.density w|
    rw [← mul_sub,abs_mul,abs_sub_comm (c.density w) (p' j w)]
    exact mul_le_mul_of_nonneg_right (hχb _) (abs_nonneg _)
  apply transfer_mollification_error e _ _ he
  obtain ⟨j₀,hj⟩ := h n
  filter_upwards [eventually_ge_atTop j₀] with j hj₀
  have hcmp := spatial_mollification_error_comparison τ m p (q j) hpm (hqm j) hip (hiq j)
  exact hcmp.trans (add_le_add le_rfl ((hj j hj₀).2 m))

end
end LSV.Heston

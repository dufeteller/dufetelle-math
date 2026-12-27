/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Estimates.PeriodicMoments

/-! generic fixed-index transfers, adapted from the Heston periodic
proofs in the reference repository. No CIR identity is used. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues

def positiveLogEntropyH (d : OriginalLSVCoefficientValues) (h : d.ClassicalSourceDerivatives)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let u := (w.1,w.2.2)
  let K := d.rho w * h.etaY u + d.eta u * h.rhoY w +
    d.rho w * d.eta u / 2 * h.ellY w
  let D := d.b u / d.eta u - h.etaY u
  K^2+D^2

theorem positiveLogEntropyH_measurable (a : OriginalLSVCoefficientValues)
    (h : a.ClassicalSourceDerivatives) :
    Measurable (positiveLogEntropyH a h) := by
  have hu : Measurable (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hη := a.eta_measurable.comp hu
  have hηY := h.etaY_measurable.comp hu
  have hDr := ((a.b_measurable.comp hu).div hη).sub hηY
  have hK := ((a.rho_measurable.mul hηY).add (hη.mul h.rhoY_measurable)).add
    (((a.rho_measurable.mul hη).div_const 2).mul h.ellY_measurable)
  exact (hK.pow_const 2).add (hDr.pow_const 2)

def centeredSourceField (W : ℕ → CoefficientSpace → ℝ)
    (k : ℕ) (w : CoefficientSpace) : ℝ :=
  W k (w.1,(w.2.1+driftTorusRadius k,w.2.2+driftTorusRadius k))

private theorem translate_spatial_derivative (F : CoefficientSpace → ℝ)
    (hF : ContDiff ℝ ∞ F) (c z v : ℝ × ℝ) (t : ℝ) :
    fderiv ℝ (fun w : ℝ × ℝ => F (t,w-c)) z v = fderiv ℝ F (t,z-c) (0,v) := by
  have hh := ((hF.differentiable (by simp) (t,z-c)).hasFDerivAt).comp z
    ((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk ((hasFDerivAt_id z).sub_const c))
  simpa [Function.comp_def] using congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f v) hh.fderiv

theorem positive_centeredH_field_ae_tendsto
    (d : OriginalLSVCoefficientValues) (h : d.ClassicalSourceDerivatives) :
    ∀ᵐ w ∂(compactTimeMeasure d.T).prod (volume : Measure (ℝ × ℝ)),
      Tendsto (fun k => centeredSourceField d.classicalEntropyHField k w) atTop
        (𝓝 (positiveLogEntropyH d h w)) := by
  let Ω := (compactTimeMeasure d.T).prod (volume : Measure (ℝ × ℝ))
  have hη := factor_statement_lift d.T _ (originalDiffusionApproximation_properties
    d.T d.etaMax d.etaMax_pos d.eta d.eta_measurable d.eta_bounds d.eta_inverse_growth).2.2.2.2
  have hηY := factor_statement_lift d.T _ (originalDiffusionApproximation_derivative_properties
    d.T d.etaMax d.etaMax_pos d.eta h.etaY d.eta_measurable h.etaY_measurable
    d.eta_bounds h.etaY_growth h.etaY_weak).2
  have hb := factor_statement_lift d.T _ (originalDriftApproximation_properties d.T d.b
    d.b_measurable d.b_growth d.Cd d.Cd_nonneg d.b_one_sided).2.2.2.2
  have hℓ := (originalLogVarianceApproximation_derivative_properties d.T d.ell h.ellY
    d.ell_measurable h.ellY_measurable d.ell_subquadratic h.ellY_growth (0,1) h.ellY_weak).2
  have hρ := originalCorrelationApproximation_properties d.T d.rhoStar d.rhoStar_nonneg
    d.rho h.rhoY d.rho_measurable h.rhoY_measurable d.rho_bound h.rhoY_growth h.rhoY_weak
  have hρt := hρ.2.2.2.2.2
  rw [← compactTime_prod_volume] at hℓ hρt
  have ht : ∀ᵐ w ∂Ω, w.1 ∈ Icc 0 d.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hη,hηY,hb,hℓ,hρt,ht] with w he hey hbt hly hrt ht
  let u := (w.1,w.2.2)
  have he₀ : d.eta u ≠ 0 := (d.eta_bounds w.1 ht w.2.2).1.ne'
  have hK := (((hrt.1.mul hey).add (he.mul hrt.2)).add
    (((hrt.1.mul he).div_const 2).mul hly)).pow 2
  have hD := ((hbt.div he he₀).sub hey).pow 2
  have hlim := hK.add hD
  change Tendsto _ atTop (𝓝 (positiveLogEntropyH d h w)) at hlim
  refine hlim.congr (fun k => ?_)
  let R := driftTorusRadius k
  let x := w.2.1+R
  let z := w.2.2+R
  let c := d.rectangleCoefficients k w.1
  let e := fun y => originalDiffusionApproximation d.T d.etaMax k d.eta (w.1,y)
  let r := originalCorrelationApproximation d.T k d.rho
  let v := originalLogVarianceApproximation d.T k d.ell
  have hx : x-R=w.2.1 := add_sub_cancel_right _ _
  have hz : z-R=w.2.2 := add_sub_cancel_right _ _
  have hη₁ : c.eta z = e w.2.2 := by
    change (d.rectangleCoefficients k w.1).eta z = _
    rw [(d.rectangleCoefficients_identification k w.1).2.1]
    change e (z-R)=_
    rw [hz]
  have hη₂ : deriv c.eta z = deriv e w.2.2 := by
    change deriv (d.rectangleCoefficients k w.1).eta z = _
    rw [(d.rectangleCoefficients_identification k w.1).2.1]
    change deriv (fun y => e (y-R)) z=_
    rw [deriv_comp_sub_const,hz]
  have hb₁ : c.b z = originalDriftApproximation d.T k d.b u := by
    change (d.rectangleCoefficients k w.1).b z = _
    rw [(d.rectangleCoefficients_identification k w.1).2.2.1]
    change originalDriftApproximation d.T k d.b (w.1,z-R)=_
    rw [hz]
  have hr₁ : c.rho (x,z) = r w := by
    change (d.rectangleCoefficients k w.1).rho (x,z)=_
    rw [(d.rectangleCoefficients_identification k w.1).2.2.2.2]
    change r (w.1,(x-R,z-R))=_
    rw [hx,hz]
  have hr₂ : partialY c.rho (x,z) = fderiv ℝ r w (0,(0,1)) := by
    change partialY (d.rectangleCoefficients k w.1).rho (x,z)=_
    unfold partialY
    rw [(d.rectangleCoefficients_identification k w.1).2.2.2.2]
    change fderiv ℝ (fun z : ℝ × ℝ => r (w.1,z-(R,R))) (x,z) (0,1) = _
    rw [translate_spatial_derivative _ (hρ.1 k)]
    change fderiv ℝ r (w.1,(x-R,z-R)) (0,(0,1)) = _
    rw [hx,hz]
  have hv₁ : partialY c.V (x,z)/c.V (x,z) = fderiv ℝ v w (0,(0,1)) := by
    change d.classicalLogField (0,1) k (w.1,(x,z))=_
    rw [d.classical_log_field_identification]
    change fderiv ℝ v (w.1,(x-R,z-R)) (0,(0,1))=_
    rw [hx,hz]
  change _ = (c.rho (x,z)*deriv c.eta z+c.eta z*partialY c.rho (x,z)+
    c.rho (x,z)*c.eta z/2*(partialY c.V (x,z)/c.V (x,z)))^2 +
      (c.b z/c.eta z-deriv c.eta z)^2
  rw [hη₁,hη₂,hb₁,hr₁,hr₂,hv₁]
  rfl

theorem positive_fixed_centered_source_L2
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {initial : ProbabilityMeasure (ℝ × ℝ)}
    (Q : d.WholeSpaceDensityCurve hT 1 (by norm_num) initial)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*1*z.2^2))
      (initial : Measure (ℝ × ℝ)))
    (W : ℕ → CoefficientSpace → ℝ) (hW : ∀ k, Measurable (W k))
    (hG : d.HasClassicalGrowth W) :
    let Ω := (compactTimeMeasure d.T).prod (volume : Measure (ℝ × ℝ))
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ,
      let k := Q.subsequence j
      let p := d.periodicEntropyFamilyDensity hT 1 (by norm_num) initial k
      let h := centeredSourceField W k
      Integrable (fun w => |h w|^(2 : ℝ)*p w) Ω ∧
        (∫ w, |h w|^(2 : ℝ)*p w ∂Ω) ≤ B := by
  intro Ω
  obtain ⟨B,hB,h⟩ := d.classical_actual_uniform_weight_powers hT 1 (by norm_num)
    initial hi₀ W hW hG 2 (by norm_num)
  refine ⟨B,hB,?_⟩
  intro j k p h₀
  let g := d.classicalScalarCurve hT k 1 (by norm_num) initial
  let F := d.periodicEntropyFamily hT 1 (by norm_num) initial
  let S := F.systems k
  let L := F.limit k
  let U := fun w => |h₀ w|^(2 : ℝ)
  let c : ℝ×ℝ := (g.initial.Lx/2,g.initial.Ly/2)
  have hc : c=(driftTorusRadius k,driftTorusRadius k) := by
    change ((2*driftTorusRadius k)/2,(2*driftTorusRadius k)/2)=_
    congr 1 <;> ring
  have hU (w : CoefficientSpace) : U (w.1,w.2-c) = |W k w|^(2 : ℝ) := by
    rw [hc]
    change |W k (w.1,(w.2.1-driftTorusRadius k+driftTorusRadius k,
      w.2.2-driftTorusRadius k+driftTorusRadius k))|^(2 : ℝ)=_
    rw [sub_add_cancel,sub_add_cancel,Prod.eta]
  have hiU : Integrable (fun w => L.density w*U (w.1,w.2-c)) S.occupationBase := by
    simpa only [hU] using (h k S L).1
  obtain ⟨hci,hcv⟩ := S.centered_weighted_integrability_and_integral L U hiU
  have hcI : Integrable (fun w => p w*U w) Ω := hci
  have hcV : (∫ w, p w*U w ∂Ω) ≤ B := by
    change (∫ w, p w*U w ∂Ω) =
      ∫ w,L.density w*U (w.1,w.2-c) ∂S.occupationBase at hcv
    rw [hcv]
    simpa only [hU] using (h k S L).2
  exact ⟨hcI.congr (ae_of_all _ (fun w => mul_comm _ _)),
    (integral_congr_ae (ae_of_all _ (fun w => mul_comm _ _))).trans_le hcV⟩

theorem positive_fixed_torus_source_product_limit
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {initial : ProbabilityMeasure (ℝ × ℝ)}
    (Q : d.WholeSpaceDensityCurve hT 1 (by norm_num) initial)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*1*z.2^2))
      (initial : Measure (ℝ × ℝ)))
    (W : ℕ → CoefficientSpace → ℝ) (hW : ∀ k, Measurable (W k))
    (hG : d.HasClassicalGrowth W)
    (H : CoefficientSpace → ℝ) (hH : Measurable H)
    (hlim : ∀ᵐ w ∂(compactTimeMeasure d.T).prod (volume : Measure (ℝ × ℝ)),
      Tendsto (fun k => centeredSourceField W k w) atTop (𝓝 (H w))) :
    let Ω := (compactTimeMeasure d.T).prod (volume : Measure (ℝ × ℝ))
    let p := fun j => d.periodicEntropyFamilyDensity hT 1 (by norm_num)
      initial (Q.subsequence j)
    let h := fun j => centeredSourceField W (Q.subsequence j)
    Integrable (fun w => H w*Q.density w) Ω ∧
    (∀ j,Integrable (fun w => h j w*p j w) Ω) ∧
    Tendsto (fun j => ∫ w, |h j w*p j w-H w*Q.density w| ∂Ω) atTop (𝓝 0) := by
  intro Ω p h
  obtain ⟨B,_,hB⟩ := positive_fixed_centered_source_L2 Q hi₀ W hW hG
  apply weighted_products_from_strong_L1 p h Q.density H 2 B (by norm_num)
    (fun j => d.periodicEntropyFamilyDensity_integrable hT 1 (by norm_num)
      initial (Q.subsequence j)) Q.integrable
  · intro j
    let R := driftTorusRadius (Q.subsequence j)
    exact ((hW (Q.subsequence j)).comp (show Measurable (fun w : CoefficientSpace =>
      (w.1,(w.2.1+R,w.2.2+R))) by fun_prop)).aestronglyMeasurable
  · exact hH.aestronglyMeasurable
  · exact fun j => d.periodicEntropyFamilyDensity_nonnegative hT 1 (by norm_num)
      initial (Q.subsequence j)
  · exact hlim.mono (fun _ hw => hw.comp Q.strictMono.tendsto_atTop)
  · exact fun j => (hB j).1
  · exact fun j => (hB j).2
  · exact Q.strong_density

/-- The actual entropy H source of the SAME periodic subsequence, with
only an integrated bound on the outer original H source. No bound on
sup_t E[Y^-2] is a premise. -/
theorem positive_torus_H_budget_tail
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {initial : ProbabilityMeasure (ℝ × ℝ)}
    (Q : d.WholeSpaceDensityCurve hT 1 (by norm_num) initial)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*1*z.2^2))
      (initial : Measure (ℝ × ℝ)))
    (hDer : d.ClassicalSourceDerivatives) (B : ℝ)
    (hb : (∫ w, positiveLogEntropyH d hDer w * Q.density w
      ∂(compactTimeMeasure d.T).prod (volume : Measure (ℝ × ℝ))) ≤ B) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let k := Q.subsequence j
      let F := d.periodicEntropyFamily hT 1 (by norm_num) initial
      (∫ t, (F.systems k).limitEntropyHSource (F.limit k) t ∂compactTimeMeasure d.T) ≤ B+1 := by
  let Ω := (compactTimeMeasure d.T).prod (volume : Measure (ℝ × ℝ))
  let p := fun j => d.periodicEntropyFamilyDensity hT 1 (by norm_num)
    initial (Q.subsequence j)
  let W := d.classicalEntropyHField
  let H := positiveLogEntropyH d hDer
  let h₀ := fun j => centeredSourceField W (Q.subsequence j)
  have hW (k : ℕ) : Measurable (W k) :=
    ((d.classicalScalarCurve hT k 1 (by norm_num) initial).timeEntropyH_continuous
      (d.classicalScalarCurve_profile hT k 1 (by norm_num) initial)).measurable
  have hG := d.classical_entropyH_growth hDer
  obtain ⟨hi,hj,hconv⟩ := positive_fixed_torus_source_product_limit Q hi₀ W hW hG H
    (positiveLogEntropyH_measurable d hDer) (positive_centeredH_field_ae_tendsto d hDer)
  have hconvInt : Tendsto (fun j => ∫ w, h₀ j w*p j w ∂Ω) atTop (𝓝 (∫ w,H w*Q.density w ∂Ω)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ hconv
    intro j
    rw [← integral_sub (hj j) hi]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun w => h₀ j w*p j w-H w*Q.density w) (μ := Ω)
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 (eventual_integral_upper _ _ B hb hconvInt)
  refine ⟨j₀,?_⟩
  intro j hj₁ k F
  let g := d.classicalScalarCurve hT k 1 (by norm_num) initial
  let S := F.systems k
  let L := F.limit k
  let U := centeredSourceField W k
  let c : ℝ×ℝ := (g.initial.Lx/2,g.initial.Ly/2)
  have hc : c=(driftTorusRadius k,driftTorusRadius k) := by
    change ((2*driftTorusRadius k)/2,(2*driftTorusRadius k)/2)=_
    congr 1 <;> ring
  have hU (w : CoefficientSpace) : U (w.1,w.2-c) = g.timeEntropyH w := by
    rw [hc]
    change W k (w.1,(w.2.1-driftTorusRadius k+driftTorusRadius k,
      w.2.2-driftTorusRadius k+driftTorusRadius k))=_
    rw [sub_add_cancel,sub_add_cancel,Prod.eta]
    rfl
  have hposU (w : CoefficientSpace) : 0 ≤ g.timeEntropyH w :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  obtain ⟨_,_,hBound⟩ := d.classical_actual_uniform_weight_powers hT 1 (by norm_num)
    initial hi₀ W hW hG 1 (by norm_num)
  have hI₀ : Integrable (fun w => L.density w*U (w.1,w.2-c)) S.occupationBase := by
    have hh := (hBound k S L).1
    change Integrable (fun w => L.density w*|g.timeEntropyH w|^(1 : ℝ)) S.occupationBase at hh
    simpa only [hU,Real.rpow_one,abs_of_nonneg (hposU _)] using hh
  have heq := (S.centered_weighted_integrability_and_integral L U hI₀).2
  change (∫ w, p j w*h₀ j w ∂Ω) =
    ∫ w,L.density w*U (w.1,w.2-c) ∂S.occupationBase at heq
  unfold ClassicalSelectedFiniteDensitySequence.occupationBase at heq
  rw [integral_prod _ hI₀] at heq
  change (∫ w, p j w*h₀ j w ∂Ω) = ∫ t, ∫ z, L.density (t,z)*U (t,z-c)
    ∂rectangleMeasure g.initial.Lx g.initial.Ly ∂compactTimeMeasure d.T at heq
  have he : (∫ t, S.limitEntropyHSource L t ∂compactTimeMeasure d.T) =
      ∫ w, p j w*h₀ j w ∂Ω := by
    rw [heq]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    unfold ClassicalSelectedFiniteDensitySequence.limitEntropyHSource
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by
      change g.timeEntropyH (t,z)*L.density (t,z) = L.density (t,z)*U (t,z-c)
      have h := hU (t,z)
      change U (t,z-c) = g.timeEntropyH (t,z) at h
      rw [h]
      exact mul_comm _ _)
  rw [he]
  simpa only [mul_comm] using hj₀ j hj₁

end
end LSV.PositiveFactor.Scaffold

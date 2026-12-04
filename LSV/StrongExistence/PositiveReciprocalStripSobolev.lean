import LSV.StrongExistence.PositiveConditionalMomentExtraction
import LSV.StrongExistence.PositiveReciprocalStripEstimate

/-! The inverse square root of the moment of the selected positive-profile
law has the local mixed Sobolev regularity of Lemma 15.3. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace LSV.PositiveFactor

open Scaffold LSV.Heston LSV.HestonPreparation

variable {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {I : PositiveInitialData P μ}

/-- Absolutely continuous space sections and the mixed bounds of
Lemma 15.3 for the exact normalized moment of the selected weak law. -/
theorem PositiveFactorWeakSolution.normalized_moment_reciprocal_strip_sobolev
    (S : PositiveFactorWeakSolution A P F μ I) (β δ R : ℝ)
    (hβ : 1 < β) (hβν : β*P.gamma < P.nu) (hδ : 0 < δ) (hδT : δ < A.T) (hR : 0 < R) :
    let κ := volume.restrict (Ioc δ A.T)
    let ξ := volume.restrict (Ioc (-R) R)
    let s := 2*β/(1+β)
    let M₀ := positiveModelMoment (F.coefficients 0) S.common.density
    ∃ (f g : ℝ × ℝ → ℝ) (C : ℝ≥0∞), Measurable f ∧ Measurable g ∧ C < ⊤ ∧
      (∀ᵐ t ∂κ, AbsolutelyContinuousOnInterval (fun x => f (t,x)) (-R) R ∧
        (fun x => (Real.sqrt (M₀ (t,x)))⁻¹) =ᵐ[volume.restrict (Icc (-R) R)] (fun x => f (t,x)) ∧
        (fun x => g (t,x)) =ᵐ[ξ] deriv (fun x => f (t,x))) ∧
      (∀ᵐ t ∂κ, (∫⁻ x, ENNReal.ofReal |f (t,x)|^s ∂ξ) ≤ C) ∧
      (∫⁻ t, (∫⁻ x, ENNReal.ofReal |g (t,x)|^s ∂ξ)^(2/s) ∂κ) < ⊤ := by
  intro κ ξ s M₀
  obtain ⟨sel,idx,c,B,H,_,hc,_,_,hdata,hlim⟩ :=
    S.exists_periodic_conditional_moment_diagonal β δ R hβ hβν hδ hδT hR.le
  let G := F.selected μ I F.sourceDerivatives
  let n := fun i => S.common.index (idx i)
  let k := fun i => (G (n i)).curve.subsequence (sel (idx i))
  let d := fun i => F.coefficients (n i)
  let cl := fun i => clippedInitialLaw μ (n i)
  let E := fun i => (d i).periodicEntropyFamily A.T_pos 1 (by norm_num) (cl i)
  let g := fun i => (d i).classicalScalarCurve A.T_pos (k i) 1 (by norm_num) (cl i)
  let L := fun i => (E i).limit (k i)
  let a := fun i => driftTorusRadius (k i)
  let M := fun i (w : ℝ × ℝ) => (g i).limitConditionalMoment (L i).density (w.1,w.2+a i)
  let p := fun i => (d i).periodicEntropyFamilyDensity A.T_pos 1 (by norm_num) (cl i) (k i)
  let V := fun i => originalVarianceApproximation A.T (k i) (d i).ell
  have ha (i : ℕ) : R+1 ≤ a i :=
    (hdata i).1.trans (by
      change (k i : ℝ) ≤ driftTorusRadius (k i)
      unfold driftTorusRadius
      linarith [Nat.cast_nonneg (α := ℝ) (k i)])
  let price := fun i (w : ℝ × ℝ) => ENNReal.ofReal ((g i).q (w.1,w.2+a i))
  have hcertificate (i : ℕ) : Nonempty (ReciprocalStripInputs κ (-(R+1)) (-R) R
      (R+1) β (M i) (fun _ => 0) (price i) (ENNReal.ofReal c) (ENNReal.ofReal B) (ENNReal.ofReal (H/A.amin))) := by
    refine F.periodic_reciprocal_strip_inputs μ (n i) (k i) δ R β hδ hδT.le hR.le hβ
      (hdata i).1 c B H (hdata i).2.2.2 ?_ (hdata i).2.1
    have hp₀ := Measure.ae_ae_of_ae_prod
      ((d i).periodicEntropyFamilyDensity_nonnegative A.T_pos 1 (by norm_num) (cl i) (k i))
    filter_upwards [(hdata i).2.2.1,hp₀] with t ht hp
    change Integrable (fun z => (V i (t,z))^(-β)*p i (t,z)) volume ∧
      (∫ z, (V i (t,z))^(-β)*p i (t,z)) ≤ B at ht
    change (∫⁻ z, ENNReal.ofReal ((V i (t,z))^(-β)*p i (t,z))) ≤ ENNReal.ofReal B
    rw [← ofReal_integral_eq_lintegral_ofReal ht.1
      (hp.mono (fun z hz => mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) hz))]
    exact ENNReal.ofReal_le_ofReal ht.2
  let e := fun i => (hcertificate i).some
  have hκ : κ ≤ activeTimeMeasure A.T :=
    Measure.restrict_mono (Ioc_subset_Ioc_left hδ.le) le_rfl
  have htime : Ioc δ A.T ⊆ Icc 0 A.T :=
    fun _ hx => ⟨(hδ.trans hx.1).le,hx.2⟩
  have hκ' : κ ≤ compactTimeMeasure A.T := Measure.restrict_mono htime le_rfl
  have hM (i : ℕ) : Measurable (M i) :=
    (((E i).systems (k i)).limitConditionalMoment_measurable
      ((d i).classicalScalarCurve_profile A.T_pos (k i) 1 (by norm_num) (cl i)) (L i)).comp
      (measurable_fst.prodMk (measurable_snd.add_const (a i)))
  have heq (i : ℕ) : ∀ᵐ t ∂κ, ∀ᵐ x ∂volume.restrict (Icc (-R) R),
      M i (t,x) = wholeSpaceFactorIntegral (fun w => V i w*p i w) (t,x) /
        wholeSpaceFactorIntegral (p i) (t,x) := by
    have he := ((d i).periodicEntropyFamily_centered_moment_eq A.T_pos 1 (by norm_num)
      (cl i) (k i)).filter_mono (ae_mono hκ)
    filter_upwards [he] with t ht
    exact ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc (by linarith [ha i]) (by linarith [ha i])) ht
  have hconv : ∀ᵐ t ∂κ, ∀ᵐ x ∂volume.restrict (Icc (-R) R),
      Tendsto (fun i => M i (t,x)) atTop (𝓝 (M₀ (t,x))) := by
    filter_upwards [(Measure.ae_ae_of_ae_prod hlim).filter_mono (ae_mono hκ'),
      ae_all_iff.mpr heq] with t ht₁ ht₂
    filter_upwards [ht₁.filter_mono (ae_mono Measure.restrict_le_self), ae_all_iff.mpr ht₂] with x hx he
    exact hx.congr' (Eventually.of_forall (fun i => (he i).symm))
  let C := (ENNReal.ofReal c)⁻¹*(1+ENNReal.ofReal B)
  have hc₀ : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hC : C < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hc))
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.ofReal_lt_top⟩)
  obtain ⟨u,v,hu,hv,hac,hbound,henergy⟩ :=
    conditional_moment_sobolev_of_local_fibre_bounds κ
      (show -(R+1) < -R by linarith) (show -R < R by linarith) (show R < R+1 by linarith) hβ
      M (fun i => (e i).slope) (fun _ _ => 0) M₀
      hM (fun i => (e i).slope_measurable) (fun _ => measurable_const)
      (positive_model_moment_measurable _ _ S.common.measurable)
      (ae_all_iff.mpr (fun i => (e i).weak))
      (ae_all_iff.mpr (fun i => (e i).positive))
      (ae_of_all _ (fun t => ae_of_all _ (fun x => positive_model_moment_pos _ _ (t,x)))) hconv
      price (fun i => (e i).energy) (fun i => (e i).inverse) (fun _ _ => 0)
      (fun i => (e i).price_measurable) (fun i => (e i).energy_measurable)
      (fun i => (e i).inverse_measurable) (fun _ => measurable_const)
      (ENNReal.ofReal c) (ENNReal.ofReal (H/A.amin)) (ENNReal.ofReal B) 0
      hc₀ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.zero_ne_top
      (fun i => (e i).lower) (fun i => (e i).mass) (fun i => (e i).centered)
      (fun _ => ae_of_all _ (fun _ => ae_of_all _ (fun _ => by simp)))
      (fun i => (e i).amplitude) (fun i => (e i).centered_budget) (fun i => (e i).inverse_budget)
      (fun _ => by simp)
  exact ⟨u,v,C,hu,hv,hC,hac,hbound,henergy⟩

end LSV.PositiveFactor

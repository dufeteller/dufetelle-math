/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveConditionalAssembly
import LSV.PositiveFactor.Scaffold.EntropyEntryBridge

/-! reciprocal factor diffusion and conditional entropy floor. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {a : LocalVariance} {P : PositiveParameters}
private theorem centered_slice_weight_transfer_H {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (L : S.StrongDensityLimit)
    (t : ℝ) (U : ℝ × ℝ → ℝ) :
    let ν := rectangleMeasure g.initial.Lx g.initial.Ly
    let c : ℝ × ℝ := (g.initial.Lx/2,g.initial.Ly/2)
    (Integrable (fun z => U z*S.centeredDensity L (t,z)) volume ↔
      Integrable (fun z => U (z-c)*L.density (t,z)) ν) ∧
    (∫ z, U z*S.centeredDensity L (t,z) ∂volume) =
      ∫ z, U (z-c)*L.density (t,z) ∂ν := by
  intro ν c
  let R := Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly
  let F := fun z : ℝ×ℝ => U z*S.centeredDensity L (t,z)
  let W := fun z : ℝ×ℝ => U (z-c)*L.density (t,z)
  have he : (fun z => F (z+ -c)) = R.indicator W := by
    funext z
    have hc : z+ -c=(z.1-g.initial.Lx/2,z.2-g.initial.Ly/2) := by
      ext <;> simp [c,sub_eq_add_neg]
    dsimp only [F]
    rw [hc, S.centeredDensity_translate L t z]
    by_cases hz : z ∈ R
    · rw [indicator_of_mem hz,indicator_of_mem hz]
      rfl
    · rw [indicator_of_notMem hz,indicator_of_notMem hz,mul_zero]
  let m := (volume : Measure (ℝ×ℝ))
  have hm : MeasurePreserving (fun z : ℝ×ℝ => z+ -c) m m :=
    measurePreserving_add_right volume (-c)
  have hmb : MeasurableEmbedding (fun z : ℝ×ℝ => z+ -c) :=
    (Homeomorph.addRight (-c)).isClosedEmbedding.measurableEmbedding
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hν : m.restrict R = ν := (Measure.prod_restrict _ _).symm
  constructor
  · have hh := hm.integrable_comp_emb hmb (g := F)
    change Integrable (fun z => F (z+ -c)) m ↔ Integrable F m at hh
    rw [he, integrable_indicator_iff hR,IntegrableOn,hν] at hh
    exact hh.symm
  · have hh := hm.integral_comp hmb F
    change (∫ z, F (z+ -c) ∂m) = ∫ z, F z ∂m at hh
    rw [he,integral_indicator hR,hν] at hh
    exact hh.symm

/-- The reciprocal diffusion needs no inverse moments at all. -/
theorem PositiveInput.periodic_inverse_eta_square_tail (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives) :
    let G := F.selected law I hDer
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := F.coefficients n
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := Q.subsequence j
        let p := d.periodicEntropyFamilyDensity a.T_pos 1 (by norm_num) (clippedInitialLaw law n) k
        let η := originalDiffusionApproximation a.T d.etaMax k d.eta
        ∀ᵐ t ∂compactTimeMeasure a.T,
          Integrable (fun z => (η (t,z.2))⁻¹ ^ (2:ℕ)*p (t,z)) volume ∧
          (∫ z,(η (t,z.2))⁻¹ ^ (2:ℕ)*p (t,z) ∂volume) ≤ B := by
  intro G
  let r := 2*(1+P.lambda)
  have hr : 0 ≤ r := by dsimp [r]; linarith [P.lambda_nonneg]
  obtain ⟨U,hU,hp⟩ := F.periodic_signed_moments law I hDer r (by linarith [P.nu_gt_one])
  obtain ⟨N,hN,hn⟩ := F.periodic_signed_moments law I hDer 0 (by linarith [P.nu_gt_one])
  let K := 3*Real.exp (P.lambda*Real.log 2)/P.sMinus
  have hK : 0 < K := div_pos (by positivity) P.sMinus_pos
  let C := K^2*Real.exp r
  have hC : 0 < C := mul_pos (sq_pos_of_pos hK) (Real.exp_pos _)
  refine ⟨1+C*(U+N),by positivity,?_⟩
  intro n Q d
  obtain ⟨jp,hjp⟩ := hp n
  obtain ⟨jn,hjn⟩ := hn n
  refine ⟨max jp jn,?_⟩
  intro j hj k p η
  have hη : Measurable η := ((originalDiffusionApproximation_properties d.T d.etaMax
    d.etaMax_pos d.eta d.eta_measurable d.eta_bounds d.eta_inverse_growth).1 k).continuous.measurable
  let f := fun w : CoefficientSpace => (η (w.1,w.2.2))⁻¹ ^ (2:ℕ)
  have hm : Measurable f := (measurable_inv.comp (hη.comp (measurable_fst.prodMk measurable_snd.snd))).pow_const 2
  have hdom (w : CoefficientSpace) (_ : |w.2.1| ≤ driftTorusRadius k)
      (hz : |w.2.2| ≤ driftTorusRadius k) : f w ≤ C*(Real.exp (r*w.2.2)+Real.exp (0*w.2.2)) := by
    obtain ⟨he,hb⟩ := F.periodic_inverse_eta n k w.1 w.2.2 hz
    change 0 < η (w.1,w.2.2) at he
    change (η (w.1,w.2.2))⁻¹ ≤ K*Real.exp ((1+P.lambda)*max (w.2.2+1) 0) at hb
    have hs := (sq_le_sq₀ (inv_nonneg.mpr he.le) (by positivity : 0 ≤ K*Real.exp ((1+P.lambda)*max (w.2.2+1) 0))).2 hb
    calc
      f w ≤ (K*Real.exp ((1+P.lambda)*max (w.2.2+1) 0))^2 := hs
      _ = K^2*Real.exp (r*max (w.2.2+1) 0) := by
        rw [mul_pow,pow_two (Real.exp _),← Real.exp_add]
        congr 2 <;> dsimp [r] <;> ring
      _ ≤ C*(Real.exp (r*w.2.2)+Real.exp (0*w.2.2)) := by
        rw [zero_mul,Real.exp_zero]
        by_cases hw : 0 ≤ w.2.2+1
        · rw [max_eq_left hw,mul_add,mul_one,Real.exp_add]
          dsimp [C]
          nlinarith only [mul_nonneg (sq_nonneg K) (Real.exp_pos r).le]
        · rw [max_eq_right (le_of_not_ge hw),mul_zero,Real.exp_zero,mul_one]
          have hE : 1 ≤ Real.exp r := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hr
          dsimp [C]
          calc
            _ ≤ K^2*Real.exp r := by simpa using mul_le_mul_of_nonneg_left hE (sq_nonneg K)
            _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg K) (Real.exp_pos r).le) (Real.exp_pos (r*w.2.2)).le]
  have h := positive_periodic_two_power_budget d a.T_pos (clippedInitialLaw law n) k
    r 0 C U N hC.le f hm (fun _ => sq_nonneg _) hdom
    (hjp j ((le_max_left _ _).trans hj)) (hjn j ((le_max_right _ _).trans hj))
  exact h.mono (fun t ht => ⟨ht.1,ht.2.trans (by linarith)⟩)

theorem PositiveInput.periodic_rectangle_inverse_factor (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives) :
    let G := F.selected law I hDer
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := F.coefficients n
      let F := d.periodicEntropyFamily a.T_pos 1 (by norm_num) (clippedInitialLaw law n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := Q.subsequence j
        let g := d.classicalScalarCurve a.T_pos k 1 (by norm_num) (clippedInitialLaw law n)
        let L := F.limit k
        ∀ᵐ t ∂compactTimeMeasure a.T,
          (∫ z, L.density (t,z)/(g.timeEta (t,z.2))^2
            ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ B := by
  intro G
  obtain ⟨B,hB,h⟩ := F.periodic_inverse_eta_square_tail law I hDer
  refine ⟨B,hB,?_⟩
  intro n Q d F
  obtain ⟨j₀,hj⟩ := h n
  refine ⟨j₀,?_⟩
  intro j hj₀ k g L
  let S := F.systems k
  let c : ℝ × ℝ := (g.initial.Lx/2,g.initial.Ly/2)
  have hc : c.2 = driftTorusRadius k := by
    change (2*driftTorusRadius k)/2 = _
    ring
  let η := originalDiffusionApproximation a.T d.etaMax k d.eta
  filter_upwards [hj j hj₀] with t ht
  have he := (centered_slice_weight_transfer_H S L t (fun z => (η (t,z.2))⁻¹ ^ (2 : ℕ))).2
  change _ = ∫ z, (η (t,(z-c).2))⁻¹ ^ (2 : ℕ)*L.density (t,z)
    ∂rectangleMeasure g.initial.Lx g.initial.Ly at he
  have hη (z : ℝ × ℝ) : η (t,(z-c).2) = g.timeEta (t,z.2) := by
    change η (t,z.2-c.2) = (d.rectangleCoefficients k t).eta z.2
    rw [(d.rectangleCoefficients_identification k t).2.1,hc]
    rfl
  have hw :
      (fun z => (η (t,(z-c).2))⁻¹ ^ (2 : ℕ)*L.density (t,z)) =
        fun z => L.density (t,z)/(g.timeEta (t,z.2))^2 := by
    funext z
    rw [hη,inv_pow,div_eq_inv_mul]
  rw [hw] at he
  rw [← he]
  exact ht.2

theorem PositiveInput.periodic_entropy_floor (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives) :
    let G := F.selected law I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := F.coefficients n
      let F := d.periodicEntropyFamily a.T_pos 1 (by norm_num) (clippedInitialLaw law n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := Q.subsequence j
        ∀ᵐ t ∂compactTimeMeasure a.T, -B ≤ (F.systems k).limitConditionalEntropy (F.limit k) t := by
  intro G
  have hn := P.nu_gt_one
  obtain ⟨U,hU,hp⟩ := F.periodic_signed_moments law I hDer 1 (by linarith)
  obtain ⟨N,hN,hm⟩ := F.periodic_signed_moments law I hDer (-1) (by linarith)
  let C := 4*(U+N)+|Real.log (Real.sqrt Real.pi)|
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n Q d F
  obtain ⟨jp,hjp⟩ := hp n
  obtain ⟨jm,hjm⟩ := hm n
  refine ⟨max jp jm,?_⟩
  intro j hj k
  let g := d.classicalScalarCurve a.T_pos k 1 (by norm_num) (clippedInitialLaw law n)
  let S := F.systems k
  let L := F.limit k
  let p := S.centeredDensity L
  have hp0 : ∀ᵐ t ∂compactTimeMeasure a.T, ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), 0 ≤ p (t,z) :=
    Measure.ae_ae_of_ae_prod (d.periodicEntropyFamilyDensity_nonnegative
      a.T_pos 1 (by norm_num) (clippedInitialLaw law n) k)
  filter_upwards [hjp j ((le_max_left _ _).trans hj), hjm j ((le_max_right _ _).trans hj),
    S.actual_limit_entropy_gaussian_lower L (g.initial.Ly/2),hp0]
    with t hp hm hEnt ht
  change Integrable (fun z : ℝ × ℝ => Real.exp (1*z.2)*p (t,z)) volume ∧
    (∫ z, Real.exp (1*z.2)*p (t,z) ∂volume) ≤ U at hp
  change Integrable (fun z : ℝ × ℝ => Real.exp (-1*z.2)*p (t,z)) volume ∧
    (∫ z, Real.exp (-1*z.2)*p (t,z) ∂volume) ≤ N at hm
  simp only [one_mul,neg_one_mul] at hp hm
  have hb : (∫ z : ℝ × ℝ, z.2^2*p (t,z) ∂volume) ≤ 4*(U+N) := by
    calc
      _ ≤ ∫ z : ℝ × ℝ, 4*(Real.exp z.2*p (t,z)+Real.exp (-z.2)*p (t,z)) ∂volume := by
        apply integral_mono_of_nonneg (ht.mono (fun _ hz => mul_nonneg (sq_nonneg _) hz))
          ((hp.1.add hm.1).const_mul 4)
        filter_upwards [ht] with z hz
        have h := mul_le_mul_of_nonneg_right (log_square_moment_envelope z.2) hz
        convert h using 1 <;> simp only [Pi.add_apply] <;> ring
      _ ≤ _ := by
        rw [integral_const_mul,integral_add hp.1 hm.1]
        exact mul_le_mul_of_nonneg_left (add_le_add hp.2 hm.2) (by norm_num)
  have he := (centered_slice_weight_transfer_H S L t (fun z => z.2^2)).2
  have hMom :
      S.densityMoment L (fun z => (z.2-g.initial.Ly/2)^2) t =
        (∫ z : ℝ × ℝ, z.2^2*p (t,z) ∂volume) := by
    rw [he]
    unfold ClassicalSelectedFiniteDensitySequence.densityMoment
    exact integral_congr_ae (ae_of_all _ (fun z => by rfl))
  rw [hMom] at hEnt
  dsimp only [C]
  linarith [le_abs_self (Real.log (Real.sqrt Real.pi))]

end
end LSV.PositiveFactor.Scaffold

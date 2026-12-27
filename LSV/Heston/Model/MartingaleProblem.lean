/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Model.PhysicalTestFunctions
import LSV.Heston.Limits.CalibratedFluxes
import LSV.Heston.Model.PhysicalDensity
import LSV.PlanarContinuousCoefficientObservation
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import LSV.ContinuousDensityProbability

open MeasureTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Heston

noncomputable section

/-- A common bounded continuous approximation controls the Borel generators
on their own laws when the occupation products converge. -/
theorem occupation_products_approximate_continuously
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [TopologicalSpace.PseudoMetrizableSpace Z] [NormalSpace Z]
    (μ : Measure Z) (p : Z → ℝ) (pn : ℕ → Z → ℝ)
    (hpm : Measurable p) (hpnm : ∀ n, Measurable (pn n))
    (h0 : 0 ≤ p) (hn0 : ∀ n, 0 ≤ pn n)
    (hp : Integrable p μ) (hpn : ∀ n, Integrable (pn n) μ)
    (f : Z → ℝ) (fn : ℕ → Z → ℝ)
    (hF : Integrable (fun z => f z*p z) μ)
    (hFn : ∀ n, Integrable (fun z => fn n z*pn n z) μ)
    (hP : Tendsto (fun n => ∫ z, |pn n z-p z| ∂μ) atTop (𝓝 0))
    (hL : Tendsto (fun n => ∫ z, |fn n z*pn n z-f z*p z| ∂μ) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    let occ := μ.withDensity (fun z => ENNReal.ofReal (p z))
    let occn := fun n => μ.withDensity (fun z => ENNReal.ofReal (pn n z))
    ∃ g : Z →ᵇℝ, (∫ z, |f z-g z| ∂occ) ≤ δ ∧
      ∀ᶠ n in atTop, (∫ z, |fn n z-g z| ∂occn n) ≤ δ := by
  intro occ occn
  let : IsFiniteMeasure occ := isFiniteMeasure_withDensity_ofReal hp.hasFiniteIntegral
  have hfi : Integrable f occ := by
    change Integrable f (μ.withDensity (fun z => ENNReal.ofReal (p z)))
    rw [integrable_withDensity_iff hpm.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simpa only [ENNReal.toReal_ofReal (h0 _)] using hF
  obtain ⟨g,hg,-⟩ := hfi.exists_boundedContinuous_integral_sub_le (half_pos hδ)
  simp only [Real.norm_eq_abs] at hg
  have hmass (r : Z → ℝ) (hm : Measurable r) (hr : 0 ≤ r) (a : Z → ℝ) :
      (∫ z, |a z-g z| ∂μ.withDensity (fun z => ENNReal.ofReal (r z))) =
        ∫ z, |a z-g z| *r z ∂μ := by
    rw [integral_withDensity_ofReal _ _ hm.aemeasurable (ae_of_all _ hr)]
    exact integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))
  refine ⟨g,hg.trans (half_le_self hδ.le),?_⟩
  have hE := hL.add (hP.const_mul ‖g‖)
  simp only [mul_zero,add_zero] at hE
  filter_upwards [hE.eventually (gt_mem_nhds (half_pos hδ))] with n hn
  change (∫ z, |fn n z-g z| ∂μ.withDensity (fun z => ENNReal.ofReal (pn n z))) ≤ δ
  rw [hmass (pn n) (hpnm n) (hn0 n)]
  have hi (r : Z → ℝ) (hr : Integrable r μ) : Integrable (fun z => g z*r z) μ :=
    hr.bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
  have ha : Integrable (fun z => |fn n z-g z| *pn n z) μ := by
    have hh : Integrable (fun z => |fn n z*pn n z-g z*pn n z|) μ :=
      ((hFn n).sub (hi _ (hpn n))).abs
    simpa only [← sub_mul, abs_mul, abs_of_nonneg (hn0 n _)] using hh
  have hb : Integrable (fun z => |f z-g z| *p z) μ := by
    have hh : Integrable (fun z => |f z*p z-g z*p z|) μ := (hF.sub (hi _ hp)).abs
    simpa only [← sub_mul, abs_mul, abs_of_nonneg (h0 _)] using hh
  have h1 : Integrable (fun z => |fn n z*pn n z-f z*p z|) μ := ((hFn n).sub hF).abs
  have h2 : Integrable (fun z => ‖g‖*|pn n z-p z|) μ := ((hpn n).sub hp).abs.const_mul ‖g‖
  have hb' : (∫ z, |f z-g z| *p z ∂μ) ≤ δ/2 := by
    rw [← hmass p hpm h0]
    exact hg
  calc
    _ ≤ ∫ z, |fn n z*pn n z-f z*p z| + ‖g‖*|pn n z-p z| + |f z-g z| *p z ∂μ := by
      apply integral_mono ha ((h1.add h2).add hb)
      intro z
      have hsum : (fn n z-g z)*pn n z =
          (fn n z*pn n z-f z*p z)-(g z*(pn n z-p z))+(f z-g z)*p z := by ring
      have he : |g z*(pn n z-p z)| ≤ ‖g‖*|pn n z-p z| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm z) (abs_nonneg _)
      calc
        _ = |(fn n z-g z)*pn n z| := by rw [abs_mul, abs_of_nonneg (hn0 n z)]
        _ ≤ _ := by
          rw [hsum]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (abs_sub _ _).trans (add_le_add le_rfl he)
          · rw [abs_mul, abs_of_nonneg (h0 z)]
    _ ≤ δ := by
      have hsum : (∫ z, |fn n z*pn n z-f z*p z| + ‖g‖*|pn n z-p z| +
          |f z-g z| *p z ∂μ) =
          (∫ z, |fn n z*pn n z-f z*p z| ∂μ) + (∫ z, ‖g‖*|pn n z-p z| ∂μ) +
          ∫ z, |f z-g z| *p z ∂μ :=
        (integral_add (h1.add h2) hb).trans (congrArg (fun r : ℝ => r+(∫ z, |f z-g z| *p z ∂μ))
          (integral_add h1 h2))
      rw [hsum, integral_const_mul]
      linarith only [hn, hb']

end
end LSV.Heston

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Heston

noncomputable section

open HestonPreparation

private abbrev ObservationPath (T : ℝ) := C(Icc (0 : ℝ) T, ℝ × ℝ)

private def pathObservation (T : ℝ) (hT : 0 ≤ T) (φ : (ℝ × ℝ) →ᵇℝ)
    (F : ObservationPath T →ᵇℝ) (s t : Icc (0 : ℝ) T)
    (g : ℝ × (ℝ × ℝ) → ℝ) (u : ObservationPath T) : ℝ :=
  F u * (φ (u t)-φ (u s)-planarPathCoefficientIntegral g T hT t u+
    planarPathCoefficientIntegral g T hT s u)

private theorem full_observation_error (T : ℝ) (hT : 0 ≤ T)
    (Q : ProbabilityMeasure (ObservationPath T))
    (φ : (ℝ × ℝ) →ᵇℝ) (F : ObservationPath T →ᵇℝ) (s t : Icc (0 : ℝ) T)
    (f g : ℝ × (ℝ × ℝ) → ℝ) (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable f ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel (planarPathMarginal T hT Q)
      (planarPathMarginal_continuous T hT Q)))
    (hg : Integrable g ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel (planarPathMarginal T hT Q)
      (planarPathMarginal_continuous T hT Q))) :
    |(∫ u, pathObservation T hT φ F s t f u ∂(Q : Measure _)) -
      (∫ u, pathObservation T hT φ F s t g u ∂(Q : Measure _))| ≤
      2 * ‖F‖ * (∫ w, |f w-g w| ∂((compactTimeMeasure T)⊗ₘ
        narrowContinuousKernel (planarPathMarginal T hT Q) (planarPathMarginal_continuous T hT Q))) := by
  let μ := (Q : Measure (ObservationPath T))
  let occ := (compactTimeMeasure T)⊗ₘ narrowContinuousKernel (planarPathMarginal T hT Q)
    (planarPathMarginal_continuous T hT Q)
  let c := fun x r u => planarPathCoefficientIntegral x T hT r u
  let D := fun (r : Icc (0 : ℝ) T) (u : ObservationPath T) => F u * (c f r u-c g r u)
  have hc (x : ℝ × (ℝ × ℝ) → ℝ) (hx : Measurable x) (hi : Integrable x occ) (r : Icc (0 : ℝ) T) :
      Integrable (c x r) μ := (planarPathOccupation_primitive_L1_bound T hT Q _ hx hi r).1
  have hD (r : Icc (0 : ℝ) T) : Integrable (D r) μ :=
    ((hc f hfm hf r).sub (hc g hgm hg r)).bdd_mul F.continuous.aestronglyMeasurable
      (ae_of_all _ F.norm_coe_le_norm)
  have hφ (r : Icc (0 : ℝ) T) : Integrable (fun u : ObservationPath T => φ (u r)) μ :=
    (integrable_const ‖φ‖).mono' (φ.continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ (fun u => φ.norm_coe_le_norm (u r)))
  have hi (x : ℝ × (ℝ × ℝ) → ℝ) (hx : Measurable x) (hi : Integrable x occ) :
      Integrable (pathObservation T hT φ F s t x) μ :=
    ((((hφ t).sub (hφ s)).sub (hc x hx hi t)).add (hc x hx hi s)).bdd_mul
      F.continuous.aestronglyMeasurable (ae_of_all _ F.norm_coe_le_norm)
  have he : pathObservation T hT φ F s t f - pathObservation T hT φ F s t g = D s-D t := by
    funext u
    dsimp [pathObservation, D, c]
    ring
  change |(∫ u, pathObservation T hT φ F s t f u ∂μ) -
      (∫ u, pathObservation T hT φ F s t g u ∂μ)| ≤ _
  rw [← integral_sub (hi f hfm hf) (hi g hgm hg)]
  change |∫ u, (pathObservation T hT φ F s t f - pathObservation T hT φ F s t g) u ∂μ| ≤ _
  rw [he]
  change |∫ u, D s u-D t u ∂μ| ≤ _
  rw [integral_sub (hD s) (hD t)]
  have hs := planarPathOccupation_observation_error T hT Q f g hfm hgm hf hg F s
  have ht := planarPathOccupation_observation_error T hT Q f g hfm hgm hf hg F t
  exact (abs_sub _ _).trans ((add_le_add hs ht).trans_eq (by ring))

/-- Strong occupation-product approximation passes every bounded continuous
path observation to the same narrowly limiting law. -/
theorem full_borel_observation_limit (T : ℝ) (hT : 0 ≤ T)
    (Q : ProbabilityMeasure (ObservationPath T))
    (Qn : ℕ → ProbabilityMeasure (ObservationPath T)) (hQ : Tendsto Qn atTop (𝓝 Q))
    (φ : (ℝ × ℝ) →ᵇℝ) (F : ObservationPath T →ᵇℝ) (s t : Icc (0 : ℝ) T)
    (f : ℝ × (ℝ × ℝ) → ℝ) (fn : ℕ → ℝ × (ℝ × ℝ) → ℝ)
    (hf : Measurable f) (hfn : ∀ n, Measurable (fn n))
    (hfi : Integrable f ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel (planarPathMarginal T hT Q)
      (planarPathMarginal_continuous T hT Q)))
    (hfni : ∀ n, Integrable (fn n) ((compactTimeMeasure T)⊗ₘ
      narrowContinuousKernel (planarPathMarginal T hT (Qn n))
        (planarPathMarginal_continuous T hT (Qn n))))
    (hzero : ∀ n, (∫ u, pathObservation T hT φ F s t (fn n) u ∂(Qn n : Measure _)) = 0)
    (happ : ∀ δ : ℝ, 0 < δ → ∃ g : (ℝ × (ℝ × ℝ)) →ᵇℝ,
      (∫ w, |f w-g w| ∂((compactTimeMeasure T)⊗ₘ narrowContinuousKernel (planarPathMarginal T hT Q)
        (planarPathMarginal_continuous T hT Q))) ≤ δ ∧
      ∀ᶠ n in atTop, (∫ w, |fn n w-g w| ∂((compactTimeMeasure T)⊗ₘ
        narrowContinuousKernel (planarPathMarginal T hT (Qn n))
          (planarPathMarginal_continuous T hT (Qn n)))) ≤ δ) :
    (∫ u, pathObservation T hT φ F s t f u ∂(Q : Measure _)) = 0 := by
  let a := ∫ u, pathObservation T hT φ F s t f u ∂(Q : Measure _)
  have hab (δ : ℝ) (hδ : 0 < δ) : |a| ≤ 4 * ‖F‖ * δ := by
    obtain ⟨g,hg,hgn⟩ := happ δ hδ
    let b := ∫ u, pathObservation T hT φ F s t g u ∂(Q : Measure _)
    have hlim : Tendsto (fun n => ∫ u, pathObservation T hT φ F s t g u ∂(Qn n : Measure _))
        atTop (𝓝 b) :=
      planar_continuous_coefficient_observation_tendsto T hT φ g F s t Q Qn hQ
    have hsmall : |b| ≤ 2 * ‖F‖ * δ := by
      apply le_of_tendsto hlim.abs
      filter_upwards [hgn] with n hn
      have hi := full_observation_error T hT (Qn n) φ F s t (fn n) g
        (hfn n) g.continuous.measurable (hfni n) (g.integrable _)
      rw [hzero n, zero_sub, abs_neg] at hi
      exact hi.trans (mul_le_mul_of_nonneg_left hn (by positivity))
    have hdiff : |a-b| ≤ 2 * ‖F‖ * δ :=
      (full_observation_error T hT Q φ F s t f g hf g.continuous.measurable hfi (g.integrable _)).trans
        (mul_le_mul_of_nonneg_left hg (by positivity))
    calc
      |a| = |(a-b)+b| := by rw [sub_add_cancel]
      _ ≤ |a-b|+|b| := abs_add_le _ _
      _ ≤ _ := by linarith only [hsmall, hdiff]
  have hlim : Tendsto (fun n : ℕ => 4 * ‖F‖ * ((1 : ℝ)/(n+1 : ℕ))) atTop (𝓝 0) := by
    have hh := ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul (4*‖F‖)
    simpa only [mul_zero, Function.comp_def] using hh
  have ha0 : |a| ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    (fun n => hab ((1:ℝ)/(n+1:ℕ)) (by positivity))
  exact abs_eq_zero.mp (le_antisymm ha0 (abs_nonneg _))

end
end LSV.Heston

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Heston

noncomputable section

open HestonPreparation CommonDensityPathLimit

variable {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2}
  {hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))}

private theorem FluxConvergesL1.congr_flux
    {T : ℝ} {f g : ℝ × (ℝ × ℝ) → ℝ} {fn gn : ℕ → ℝ × (ℝ × ℝ) → ℝ}
    (h : FluxConvergesL1 T fn f)
    (he : f =ᵐ[(compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ))] g)
    (hen : ∀ n, fn n =ᵐ[(compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ))] gn n) :
    FluxConvergesL1 T gn g := by
  refine ⟨h.integrable.congr he, fun n => (h.approximants_integrable n).congr (hen n), ?_⟩
  apply h.tendsto.congr'
  exact Eventually.of_forall (fun n => integral_congr_ae (by
    filter_upwards [he,hen n] with w hw hn
    rw [hw,hn]))

private theorem generator_fluxes_tendsto
    (C : CommonDensityPathLimit A P μ hpos hprice) (L : PhysicalFluxLimits C)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    FluxConvergesL1 A.T (fun n w => C.Gapprox n φ w*C.approximationDensity n w)
      (fun w => C.physicalCoefficients.generator φ (spaceTimeExp w)*C.density w) := by
  let J := fun (i : Fin 6) (w : ℝ × (ℝ × ℝ)) => spatialTestJet φ i (spaceTimeExp w).2
  have hj (i : Fin 6) : Measurable (J i) :=
    (spatialTestJet_smooth φ hφ i).continuous.measurable.comp
      (measurable_snd.comp spaceTimeExp_measurable)
  have hB (i : Fin 6) : ∃ B : ℝ, ∀ w, |J i w| ≤ B := by
    obtain ⟨B,hB⟩ := (spatialTestJet_smooth φ hφ i).continuous.bounded_above_of_compact_support
      (spatialTestJet_compact φ hc i)
    exact ⟨B, fun w => by simpa only [Real.norm_eq_abs] using hB (spaceTimeExp w).2⟩
  have mulJ {fn : ℕ → ℝ × (ℝ × ℝ) → ℝ} {f : ℝ × (ℝ × ℝ) → ℝ}
      (h : FluxConvergesL1 A.T fn f) (i : Fin 6) :
      FluxConvergesL1 A.T (fun n w => J i w*fn n w) (fun w => J i w*f w) := by
    obtain ⟨B,hB⟩ := hB i
    exact h.mul_bounded (fun _ => J i) (J i) B (fun _ => hj i) (hj i)
      (fun _ => ae_of_all _ hB) (ae_of_all _ (fun _ => tendsto_const_nhds))
  have p := ((mulJ L.price 3).add ((mulJ L.price 1).const_mul (-1))).const_mul (1/2)
  have m := mulJ L.mixed 4
  have y := (mulJ L.factor_variance 5).const_mul (1/2)
  have b := mulJ L.factor_drift 2
  have h := ((p.add m).add y).add b
  apply h.congr_flux
  · have htime : ∀ᵐ w ∂(compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ)),
        w.1 ∈ Icc 0 A.T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [htime] with w hw
    have H := C.physical_fields_pullback w hw
    rw [C.physicalCoefficients.generator_formula, H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2]
    let z := (spaceTimeExp w).2
    let x := partialX φ z
    let xx := partialX (partialX φ) z
    let xy := partialY (partialX φ) z
    let dy := partialY φ z
    let yy := partialY (partialY φ) z
    let v := effectiveVariance A P C.density w
    let cov := limitPhysicalFactorVariance P w
    let mix := P.rho*Real.sqrt v*Real.sqrt cov
    let b := physicalFactorDrift P w
    let d := C.density w
    change 1/2*(xx*(v*d)+(-1)*(x*(v*d))) + xy*(mix*d) + 1/2*(yy*(cov*d)) + dy*(b*d) =
      (-v/2*x + b*dy + v*xx/2 + mix*xy + cov*yy/2)*d
    ring
  · intro n
    exact ae_of_all _ (fun w => by
      let z := (spaceTimeExp w).2
      let x := partialX φ z
      let xx := partialX (partialX φ) z
      let xy := partialY (partialX φ) z
      let dy := partialY φ z
      let yy := partialY (partialY φ) z
      let v := effectiveVariance A P (C.approximationDensity n) w
      let cov := physicalFactorVariance P (C.index n) w
      let mix := P.rho*Real.sqrt v*Real.sqrt cov
      let b := physicalFactorDrift P w
      let d := C.approximationDensity n w
      change 1/2*(xx*(v*d)+(-1)*(x*(v*d))) + xy*(mix*d) + 1/2*(yy*(cov*d)) + dy*(b*d) =
        (v*(xx-x)/2 + mix*xy + cov*yy/2 + b*dy)*d
      ring)

private theorem measurable_Gapprox
    (C : CommonDensityPathLimit A P μ hpos hprice) (n : ℕ)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) : Measurable (C.Gapprox n φ) := by
  let G := g0_approximation_family A P μ hpos hprice (C.index n)
  let c := G.curve.originalPathField G.fluxes
  let ψ := physicalTestPullback φ
  have he : c.generator ψ = C.Gapprox n φ := by
    funext w
    rw [G.curve.originalPathField_generator_eq G.fluxes ψ]
    exact regularized_physical_generator_pullback A P (C.index n) G.curve.density φ hφ w
  exact he ▸ c.generator_measurable ψ (physicalTestPullback_smooth φ hφ)

/-- Compact martingale problem on the physical image of exactly the D3 law.
Borel generators are passed using their occupation fluxes on the log cylinder. -/
theorem physical_limit_martingale_problem
    (C : CommonDensityPathLimit A P μ hpos hprice) (L : PhysicalFluxLimits C)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Martingale (C.physicalCoefficients.pathGeneratorCompensated φ A.T A.T_pos.le)
      (planarNaturalPathFiltration A.T) (C.physicalLaw : Measure (Path A.T)) := by
  let c := C.physicalCoefficients
  let Q := C.physicalLaw
  let logQ := C.pathLaw
  let Qn := C.logApproximationLaw
  let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
  have hconst := completed_physical_coefficients C L
  have hG := compact_generator_integrable c _ hconst.2.2.1 hconst.2.2.2.1 φ hφ hc
  obtain ⟨B,hB⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hb (z : ℝ × ℝ) : |φ z| ≤ B := by simpa only [Real.norm_eq_abs] using hB z
  apply c.pathGeneratorCompensated_martingale_of_occupation_past_tests φ hφ B hb
    A.T A.T_pos.le Q hG
  intro s t hst F hpast
  let ψ : (ℝ × ℝ) →ᵇℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (physicalTestPullback φ) (physicalTestPullback_smooth φ hφ).continuous B
    (fun z => by simpa only [Real.norm_eq_abs, physicalTestPullback] using hb (z.1,Real.exp z.2))
  let J : Path A.T →ᵇℝ := F.compContinuous ⟨physicalPath,physicalPath_continuous⟩
  let f := c.generator φ ∘ spaceTimeExp
  let fn := fun n => C.Gapprox n φ
  have hm : Measurable f := (c.generator_measurable φ hφ).comp spaceTimeExp_measurable
  have hmn (n : ℕ) : Measurable (fn n) := measurable_Gapprox C n φ hφ
  have hV := generator_fluxes_tendsto C L φ hφ hc
  have hi : Integrable f (HestonPreparation.occupation A.T A.T_pos.le logQ) := by
    unfold HestonPreparation.occupation
    rw [C.occupation, integrable_withDensity_iff C.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simpa only [f, Function.comp_apply, ENNReal.toReal_ofReal (C.nonnegative _)] using hV.integrable
  let G := g0_approximation_family A P μ hpos hprice
  have hn0 (n : ℕ) : 0 ≤ C.approximationDensity n := (G (C.index n)).curve.nonnegative
  have hnm (n : ℕ) : Measurable (C.approximationDensity n) := (G (C.index n)).curve.measurable
  have hni (n : ℕ) : Integrable (C.approximationDensity n) Ω := (G (C.index n)).curve.integrable
  have hin (n : ℕ) : Integrable (fn n) (HestonPreparation.occupation A.T A.T_pos.le (Qn n)) := by
    rw [C.approximation_occupation n, integrable_withDensity_iff (hnm n).ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simpa only [ENNReal.toReal_ofReal (hn0 n _)] using hV.approximants_integrable n
  have hzero (n : ℕ) : (∫ u, pathObservation A.T A.T_pos.le ψ J s t (fn n) u
        ∂(Qn n : Measure (Path A.T))) = 0 :=
    (physical_approximation_martingales C).2.2 n φ hφ hc s t hst F hpast
  have hlim := full_borel_observation_limit A.T A.T_pos.le logQ Qn C.path_convergence
    ψ J s t f fn hm hmn hi hin hzero (fun δ hδ => by
      obtain ⟨g,hg,hgn⟩ := occupation_products_approximate_continuously Ω C.density
        C.approximationDensity C.measurable hnm C.nonnegative hn0 C.integrable hni
        f fn hV.integrable hV.approximants_integrable C.strong_density hV.tendsto δ hδ
      refine ⟨g, ?_, ?_⟩
      · rw [C.occupation]
        exact hg
      · filter_upwards [hgn] with n hn
        rw [← C.approximation_occupation n] at hn
        exact hn)
  have hobs : Measurable (fun u : Path A.T => F u *
      (c.pathGeneratorCompensated φ A.T A.T_pos.le t u-c.pathGeneratorCompensated φ A.T A.T_pos.le s u)) :=
    F.continuous.measurable.mul ((c.pathGeneratorCompensated_measurable φ hφ A.T A.T_pos.le t).sub
      (c.pathGeneratorCompensated_measurable φ hφ A.T A.T_pos.le s))
  change (∫ u, F u * (c.pathGeneratorCompensated φ A.T A.T_pos.le t u -
      c.pathGeneratorCompensated φ A.T A.T_pos.le s u)
      ∂((logQ : Measure (Path A.T)).map physicalPath)) = 0
  rw [integral_map_of_stronglyMeasurable physicalPath_continuous.measurable hobs.stronglyMeasurable]
  convert hlim using 1
  congr 1
  funext u
  change F (physicalPath u) * _ = F (physicalPath u) * _
  simp only [PlanarCoefficientField.pathGeneratorCompensated]
  change F (physicalPath u) * (φ (physicalPath u t) - φ (physicalPath u ⟨0,le_rfl,A.T_pos.le⟩) -
      planarPathCoefficientIntegral f A.T A.T_pos.le t u -
      (φ (physicalPath u s) - φ (physicalPath u ⟨0,le_rfl,A.T_pos.le⟩) -
       planarPathCoefficientIntegral f A.T A.T_pos.le s u)) =
    F (physicalPath u) * (φ (physicalPath u t) - φ (physicalPath u s) -
      planarPathCoefficientIntegral f A.T A.T_pos.le t u +
      planarPathCoefficientIntegral f A.T A.T_pos.le s u)
  ring

end
end LSV.Heston

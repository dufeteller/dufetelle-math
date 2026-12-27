/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Limits.CommonOccupation
import LSV.Heston.Estimates.ConditionalBudgets
import LSV.Heston.CIR.UniformMoments
import LSV.SpatialDensityMarginal
import Foundations.MeasureTheory.StrongWeightedProducts
import Foundations.MeasureTheory.BoundedMultiplier
import Foundations.MeasureTheory.MixedDensityConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Strong convergence of the physical generator fluxes on the log cylinder. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV.Heston
noncomputable section

open OriginalLSVCoefficientValues HestonPreparation

private abbrev SpaceTime := ℝ × (ℝ × ℝ)

private theorem occupation_exponential_density_bound
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (c B : ℝ)
    (hB : ∀ t ∈ Icc 0 A.T, (∫ z, Real.exp (c*z.2)
      ∂(G.curve.law t : Measure (ℝ × ℝ))) ≤ B) :
    let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
    let g := fun w : SpaceTime => Real.exp (c*w.2.2)*G.curve.density w
    Integrable g Ω ∧ (∫ w,g w ∂Ω) ≤ A.T*B := by
  intro Ω g
  let Q := G.curve
  let f := fun w : SpaceTime => Real.exp (c*w.2.2)
  let N := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hi : Integrable f N := fixed_approximation_factor_exponential_occupation G hpos c
  have he : N = Ω.withDensity (fun w => ENNReal.ofReal (Q.density w)) := Q.occupation
  have hig : Integrable g Ω := by
    have hh := hi
    rw [he,integrable_withDensity_iff Q.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at hh
    change Integrable (fun w => f w * Q.density w) Ω
    simpa only [ENNReal.toReal_ofReal (Q.nonnegative _)] using hh
  have hmass : (∫ w,g w ∂Ω) = ∫ w,f w ∂N := by
    rw [he, integral_withDensity_ofReal Ω Q.density Q.measurable.aemeasurable
      (ae_of_all _ Q.nonnegative)]
    exact integral_congr_ae (ae_of_all _ (fun w => mul_comm _ _))
  refine ⟨hig,?_⟩
  rw [hmass, Measure.integral_compProd hi]
  calc
    _ ≤ ∫ _ : ℝ,B ∂compactTimeMeasure A.T := by
      apply integral_mono_of_nonneg
        (ae_of_all _ (fun t => integral_nonneg (fun _ => (Real.exp_pos _).le)))
        (integrable_const B)
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=A.T))]
        with t ht
      exact hB t ht
    _ = _ := by
      simp [compactTimeMeasure,integral_const,measureReal_def,Real.volume_Icc,A.T_pos.le]

private theorem common_fibre_marginals
    (T : ℝ) (p q : SpaceTime → ℝ)
    (hpm : Measurable p) (hqm : Measurable q)
    (hp0 : ∀ w, 0 ≤ p w) (hq0 : ∀ w, 0 ≤ q w)
    (hp : Integrable p ((compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ))))
    (hq : Integrable q ((compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ))))
    (P Q : ℝ → ProbabilityMeasure (ℝ × ℝ))
    (hP : ∀ᵐ t ∂compactTimeMeasure T, (P t : Measure (ℝ × ℝ)) =
      volume.withDensity (fun z => ENNReal.ofReal (p (t,z))))
    (hQ : ∀ᵐ t ∂compactTimeMeasure T, (Q t : Measure (ℝ × ℝ)) =
      volume.withDensity (fun z => ENNReal.ofReal (q (t,z))))
    (hPQ : ∀ᵐ t ∂compactTimeMeasure T, (P t).map Prod.fst = (Q t).map Prod.fst) :
    wholeSpaceFactorIntegral p =ᵐ[(compactTimeMeasure T).prod (volume : Measure ℝ)]
      wholeSpaceFactorIntegral q := by
  have htime : ∀ᵐ t ∂compactTimeMeasure T, ∀ᵐ x ∂(volume : Measure ℝ),
      wholeSpaceFactorIntegral p (t,x) = wholeSpaceFactorIntegral q (t,x) := by
    filter_upwards [hp.prod_right_ae,hq.prod_right_ae,hP,hQ,hPQ]
      with t hpt hqt hPt hQt hEt
    let pt := fun z => p (t,z)
    let qt := fun z => q (t,z)
    let p₁ := fun x => ∫ y,pt (x,y) ∂volume
    let q₁ := fun x => ∫ y,qt (x,y) ∂volume
    have he := congrArg (fun law : ProbabilityMeasure ℝ => (law : Measure ℝ)) hEt
    simp only [ProbabilityMeasure.toMeasure_map,hPt,hQt] at he
    rw [spatial_density_map_fst pt hpt (ae_of_all _ (fun z => hp0 (t,z))),
      spatial_density_map_fst qt hqt (ae_of_all _ (fun z => hq0 (t,z)))] at he
    have hpi : Integrable p₁ (volume : Measure ℝ) := hpt.integral_prod_left
    have hqi : Integrable q₁ (volume : Measure ℝ) := hqt.integral_prod_left
    have hEq := (withDensity_eq_iff_of_sigmaFinite hpi.aemeasurable.ennreal_ofReal
      hqi.aemeasurable.ennreal_ofReal).mp he
    filter_upwards [hEq] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun y => hp0 (t,(x,y))))
      (integral_nonneg (fun y => hq0 (t,(x,y))))).mp hx
  have hm (r : SpaceTime → ℝ) (hr : Measurable r) :
      Measurable (wholeSpaceFactorIntegral r) := by
    have h := hr.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
      (measurable_snd : Measurable (Prod.snd : (ℝ × ℝ) × ℝ → ℝ))))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have he : MeasurableSet {w : ℝ×ℝ | wholeSpaceFactorIntegral p w =
      wholeSpaceFactorIntegral q w} := measurableSet_eq_fun (hm p hpm) (hm q hqm)
  exact (Measure.ae_prod_iff_ae_ae he).mpr htime

/-- Strong convergence of a generator flux on the common time-space cylinder. -/
structure FluxConvergesL1 (T : ℝ) (fn : ℕ → SpaceTime → ℝ) (f : SpaceTime → ℝ) : Prop where
  integrable : Integrable f ((compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ)))
  approximants_integrable : ∀ n, Integrable (fn n)
    ((compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ)))
  tendsto : Tendsto (fun n => ∫ w, |fn n w-f w|
    ∂(compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ))) atTop (𝓝 0)

theorem FluxConvergesL1.mul_bounded {T : ℝ} {pn : ℕ → SpaceTime → ℝ}
    {p : SpaceTime → ℝ} (h : FluxConvergesL1 T pn p)
    (an : ℕ → SpaceTime → ℝ) (a : SpaceTime → ℝ) (C : ℝ)
    (han : ∀ n, Measurable (an n)) (ha : Measurable a)
    (hb : ∀ n, ∀ᵐ w ∂(compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ)), |an n w| ≤ C)
    (ht : ∀ᵐ w ∂(compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ)),
      Tendsto (fun n => an n w) atTop (𝓝 (a w))) :
    FluxConvergesL1 T (fun n w => an n w*pn n w) (fun w => a w*p w) := by
  obtain ⟨hi,hconv⟩ := bounded_multiplier_L1_of_ae_bound pn an p a C
    h.approximants_integrable h.integrable (fun n => (han n).aestronglyMeasurable)
    ha.aestronglyMeasurable hb ht h.tendsto
  refine ⟨hi,fun n => (h.approximants_integrable n).bdd_mul (c:=C)
    (han n).aestronglyMeasurable ?_,hconv⟩
  exact hb n

theorem FluxConvergesL1.const_mul {T : ℝ} {pn : ℕ → SpaceTime → ℝ}
    {p : SpaceTime → ℝ} (h : FluxConvergesL1 T pn p) (c : ℝ) :
    FluxConvergesL1 T (fun n w => c*pn n w) (fun w => c*p w) :=
  h.mul_bounded (fun _ _ => c) (fun _ => c) |c| (fun _ => measurable_const) measurable_const
    (fun _ => ae_of_all _ (fun _ => le_rfl)) (ae_of_all _ (fun _ => tendsto_const_nhds))

theorem FluxConvergesL1.add {T : ℝ} {fn gn : ℕ → SpaceTime → ℝ}
    {f g : SpaceTime → ℝ} (hf : FluxConvergesL1 T fn f) (hg : FluxConvergesL1 T gn g) :
    FluxConvergesL1 T (fun n w => fn n w+gn n w) (fun w => f w+g w) := by
  let Ω := (compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ))
  have hi (n : ℕ) := (hf.approximants_integrable n).add (hg.approximants_integrable n)
  have hh := hf.integrable.add hg.integrable
  refine ⟨hh,hi,?_⟩
  have he := hf.tendsto.add hg.tendsto
  rw [zero_add] at he
  refine squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_) he
  have hfn : Integrable (fun w => |fn n w-f w|) Ω :=
    ((hf.approximants_integrable n).sub hf.integrable).abs
  have hgn : Integrable (fun w => |gn n w-g w|) Ω :=
    ((hg.approximants_integrable n).sub hg.integrable).abs
  change _ ≤ (∫ w, |fn n w-f w| ∂Ω)+(∫ w, |gn n w-g w| ∂Ω)
  rw [← integral_add hfn hgn]
  apply integral_mono ((hi n).sub hh).abs (hfn.add hgn)
  intro w
  change |fn n w+gn n w-(f w+g w)| ≤ |fn n w-f w|+|gn n w-g w|
  rw [show fn n w+gn n w-(f w+g w)=(fn n w-f w)+(gn n w-g w) by ring]
  exact abs_add_le _ _

private theorem epsilon_tendsto_zero : Tendsto epsilon atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0))

private theorem epsilon_le_one (n : ℕ) : epsilon n ≤ 1 := by
  dsimp [epsilon]
  apply inv_le_one_of_one_le₀
  linarith [Nat.cast_nonneg (α := ℝ) n]

variable {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2}
  {hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))}

private theorem nonnegative_moment_of_narrow_limit
    (μn : ℕ → ProbabilityMeasure (ℝ × ℝ)) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hμ : Tendsto μn atTop (𝓝 μ)) (f : ℝ × ℝ → ℝ)
    (hf : Continuous f) (h0 : 0 ≤ f) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ n : ℕ, Integrable f (μn n : Measure (ℝ × ℝ)) ∧
      (∫ z, f z ∂(μn n : Measure (ℝ × ℝ))) ≤ B) :
    Integrable f (μ : Measure (ℝ × ℝ)) ∧
      (∫ z, f z ∂(μ : Measure (ℝ × ℝ))) ≤ B := by
  have hn := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (μ : Measure (ℝ × ℝ))) (μs := fun n => (μn n : Measure (ℝ × ℝ)))
    hf h0 (fun _ hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG)
  have he (n : ℕ) : (∫⁻ z, ENNReal.ofReal (f z) ∂(μn n : Measure (ℝ × ℝ))) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hb n).1 (ae_of_all _ h0)]
    exact ENNReal.ofReal_le_ofReal (hb n).2
  have hh : (∫⁻ z, ENNReal.ofReal (f z) ∂(μ : Measure (ℝ × ℝ))) ≤ ENNReal.ofReal B := by
    apply hn.trans
    refine liminf_le_of_le (hf := ?_) (h := ?_)
    · exact ⟨0,Eventually.of_forall (fun _ => zero_le)⟩
    intro b hb'
    obtain ⟨n,h⟩ := hb'.exists
    exact h.trans (he n)
  have hi : Integrable f (μ : Measure (ℝ × ℝ)) :=
    ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2
      (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 hh

namespace CommonDensityPathLimit

/-- Densities of the selected subsequence, in the coordinates of the log factor. -/
def approximationDensity (C : CommonDensityPathLimit A P μ hpos hprice) (n : ℕ) :
    SpaceTime → ℝ :=
  (g0_approximation_family A P μ hpos hprice (C.index n)).curve.density

private theorem density_L1 (C : CommonDensityPathLimit A P μ hpos hprice) :
    FluxConvergesL1 A.T C.approximationDensity C.density :=
  ⟨C.integrable,fun n => (g0_approximation_family A P μ hpos hprice (C.index n)).curve.integrable,
    C.strong_density⟩

private theorem variance_density_L1 (C : CommonDensityPathLimit A P μ hpos hprice)
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    FluxConvergesL1 A.T (fun n w => Real.exp w.2.2*C.approximationDensity n w)
      (fun w => Real.exp w.2.2*C.density w) := by
  let G := g0_approximation_family A P μ hpos hprice
  let p := C.density
  let pn := C.approximationDensity
  let V := fun w : SpaceTime => Real.exp w.2.2
  let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
  have hV : Measurable V := measurable_snd.snd.exp
  obtain ⟨B,hB,hb⟩ :=
    (cir_uniform_moments A P μ hpos hprice hpositive hinverse).1 2 (by norm_num)
  have he : ∀ n : ℕ,
      Integrable (fun w => |V w|^(2:ℝ)*pn n w) Ω ∧
        (∫ w, |V w|^(2:ℝ)*pn n w ∂Ω) ≤ A.T*B := by
    intro n
    have hh := occupation_exponential_density_bound (G (C.index n)) hpos 2 B
      (fun t ht => (hb (C.index n) t ht).2)
    have hfun : (fun w => |V w|^(2:ℝ)*pn n w) =
        (fun w : SpaceTime => Real.exp (2*w.2.2)*pn n w) := by
      funext w
      dsimp [V]
      rw [abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        mul_comm w.2.2]
    rw [hfun]
    exact hh
  obtain ⟨hI,hIn,hconv⟩ := weighted_products_from_strong_L1 pn (fun _ => V) p V 2 (A.T*B)
    (by norm_num) C.density_L1.approximants_integrable C.integrable
    (fun _ => hV.aestronglyMeasurable) hV.aestronglyMeasurable
    (fun n => ae_of_all _ (G (C.index n)).curve.nonnegative)
    (ae_of_all _ (fun _ => tendsto_const_nhds)) (fun n => (he n).1) (fun n => (he n).2)
    C.strong_density
  exact ⟨hI,hIn,hconv⟩

private theorem positive_limit_price_fibre (C : CommonDensityPathLimit A P μ hpos hprice) :
    ∀ᵐ tx ∂(compactTimeMeasure A.T).prod (volume : Measure ℝ),
      0 < wholeSpaceFactorIntegral C.density tx := by
  let G := g0_approximation_family A P μ hpos hprice 0
  let q := planarPathMarginal A.T A.T_pos.le C.pathLaw
  have he := common_fibre_marginals A.T C.density G.curve.density
    C.measurable G.curve.measurable C.nonnegative G.curve.nonnegative
    C.integrable G.curve.integrable q G.curve.law C.density_slices G.curve.density_slices (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=A.T))]
        with t ht
      exact (C.calibrated ⟨t,ht⟩).trans (C.approximation_calibrated 0 ⟨t,ht⟩).symm)
  filter_upwards [he,G.fluxes.core.marginal_positive] with tx ht hp
  exact ht.symm ▸ hp

/-- Effective variance using the completed conditional expectation of the same
log density. The record index only supplies the common local variance and exp. -/
def effectiveVariance (A : LocalVariance) (P : CIRParameters) (p : SpaceTime → ℝ) :
    SpaceTime → ℝ :=
  (regularized_coefficients A P 0).wholeSpaceEffectiveVariance p

private theorem calibrated_flux_L1 (C : CommonDensityPathLimit A P μ hpos hprice)
    (hV : FluxConvergesL1 A.T
      (fun n w => Real.exp w.2.2*C.approximationDensity n w) (fun w => Real.exp w.2.2*C.density w)) :
    FluxConvergesL1 A.T
      (fun n => (regularized_coefficients A P 0).wholeSpaceCompletedFlux (C.approximationDensity n))
      ((regularized_coefficients A P 0).wholeSpaceCompletedFlux C.density) := by
  let G := g0_approximation_family A P μ hpos hprice
  let d := regularized_coefficients A P 0
  let Ψ := (compactTimeMeasure A.T).prod (volume : Measure ℝ)
  let Ω := Ψ.prod (volume : Measure ℝ)
  let shift : ((ℝ×ℝ)×ℝ) ≃ᵐ (ℝ×(ℝ×ℝ)) := MeasurableEquiv.prodAssoc
  have hm := measurePreserving_prodAssoc (compactTimeMeasure A.T) (volume : Measure ℝ) (volume : Measure ℝ)
  let ps := fun w => C.density (shift w)
  let pn := fun n w => C.approximationDensity n (shift w)
  let Vs := fun w : (ℝ×ℝ)×ℝ => Real.exp w.2
  let q := fun tx => ∫ y, ps (tx,y) ∂volume
  let qn := fun n tx => ∫ y, pn n (tx,y) ∂volume
  have hpsi : Integrable ps Ω := hm.integrable_comp_of_integrable C.integrable
  have hpni (n : ℕ) : Integrable (pn n) Ω := hm.integrable_comp_of_integrable (C.density_L1.approximants_integrable n)
  have hps0 : ∀ᵐ w ∂Ω, 0≤ps w := ae_of_all _ (fun w => C.nonnegative (shift w))
  have hpn0 (n : ℕ) : ∀ᵐ w ∂Ω, 0≤pn n w :=
    ae_of_all _ (fun w => (G (C.index n)).curve.nonnegative (shift w))
  have hVi : Integrable (fun w => Vs w*ps w) Ω := hm.integrable_comp_of_integrable hV.integrable
  have hVni (n : ℕ) : Integrable (fun w => Vs w*pn n w) Ω :=
    hm.integrable_comp_of_integrable (hV.approximants_integrable n)
  have hPL1 : Tendsto (fun n => ∫ w,|pn n w-ps w| ∂Ω) atTop (𝓝 0) :=
    C.strong_density.congr' (Eventually.of_forall (fun n =>
      (hm.integral_comp' (fun w => |C.approximationDensity n w-C.density w|)).symm))
  have hVL1 : Tendsto (fun n => ∫ w,|Vs w*pn n w-Vs w*ps w| ∂Ω) atTop (𝓝 0) :=
    hV.tendsto.congr' (Eventually.of_forall (fun n =>
      (hm.integral_comp' (fun w => |Real.exp w.2.2*C.approximationDensity n w-Real.exp w.2.2*C.density w|)).symm))
  have hq : ∀ᵐ tx ∂Ψ, 0 < q tx := C.positive_limit_price_fibre
  have hv : ∀ᵐ w ∂Ω, ps w≠0 → 0<Vs w := ae_of_all _ (fun w _=>Real.exp_pos _)
  have hvn : ∀ n, ∀ᵐ w ∂Ω, pn n w≠0 → 0<Vs w := fun _ => ae_of_all _ (fun w _=>Real.exp_pos _)
  have hc := Calibration.flux_L1_tendsto pn (fun _ => Vs) ps Vs qn q hpni hpsi hpn0 hps0
    hvn hv hVni hVi (fun _ => Filter.EventuallyEq.rfl) Filter.EventuallyEq.rfl hq hPL1 hVL1
  have hVm : Measurable Vs := measurable_snd.exp
  have hpsm : Measurable ps := C.measurable.comp shift.measurable
  have hpnm (n : ℕ) : Measurable (pn n) := (G (C.index n)).curve.measurable.comp shift.measurable
  have hP := (Calibration.completedConditionalMoment_ae_identification ps Vs hpsm hVm
    hpsi hps0 hv hVi).2
  have hN (n : ℕ) := (Calibration.completedConditionalMoment_ae_identification (pn n) Vs (hpnm n) hVm
    (hpni n) (hpn0 n) (hvn n) (hVni n)).2
  have hi := (DufetelleMath.Probability.completed_conditional_moment_calibration ps Vs hpsm hVm hpsi hps0 hv hVi).1
  have hiN (n : ℕ) := (DufetelleMath.Probability.completed_conditional_moment_calibration
    (pn n) Vs (hpnm n) hVm (hpni n) (hpn0 n) (hvn n) (hVni n)).1
  refine ⟨(hm.integrable_comp_emb shift.measurableEmbedding).mp hi,
    fun n => (hm.integrable_comp_emb shift.measurableEmbedding).mp (hiN n),?_⟩
  apply hc.congr'
  exact Eventually.of_forall (fun n => by
    change (∫ w, |Calibration.flux (ν := volume) (pn n) Vs (qn n) w-
      Calibration.flux (ν := volume) ps Vs q w| ∂Ω) =
        ∫ w, |d.wholeSpaceCompletedFlux (C.approximationDensity n) w-
          d.wholeSpaceCompletedFlux C.density w|
          ∂(compactTimeMeasure A.T).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
    rw [← hm.integral_comp' (fun w =>
      |d.wholeSpaceCompletedFlux (C.approximationDensity n) w-d.wholeSpaceCompletedFlux C.density w|)]
    apply integral_congr_ae
    filter_upwards [hP,hN n] with w hw hn
    change |Calibration.flux (ν:=volume) (pn n) Vs (qn n) w-
      Calibration.flux (ν:=volume) ps Vs q w| =
      |Vs w*pn n w/Calibration.completedConditionalMoment (ν:=volume) (pn n) Vs w.1-
        Vs w*ps w/Calibration.completedConditionalMoment (ν:=volume) ps Vs w.1|
    rw [hw,hn])

/-- Limit factor moments on the same every-time marginals, by Portmanteau. -/
theorem logarithmic_factor_moment (C : CommonDensityPathLimit A P μ hpos hprice)
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (r : ℝ) (hr : -P.nu < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : Icc (0 : ℝ) A.T,
      let q := planarPathMarginal A.T A.T_pos.le C.pathLaw t
      Integrable (fun z : ℝ × ℝ => Real.exp (r*z.2)) (q : Measure (ℝ × ℝ)) ∧
      (∫ z,Real.exp (r*z.2) ∂(q : Measure (ℝ × ℝ))) ≤ B := by
  let G := g0_approximation_family A P μ hpos hprice
  let f := fun z : ℝ × ℝ => Real.exp (r*z.2)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have h0 : 0 ≤ f := fun _ => (Real.exp_pos _).le
  have hM := cir_uniform_moments A P μ hpos hprice hpositive hinverse
  obtain ⟨B,hB,h⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (t : Icc (0 : ℝ) A.T),
      Integrable f ((G n).curve.law t : Measure (ℝ × ℝ)) ∧
        (∫ z,f z ∂((G n).curve.law t : Measure (ℝ × ℝ))) ≤ B := by
    rcases lt_trichotomy r 0 with hn|hz|hp
    · obtain ⟨C₀,hC₀,h⟩ := hM.2 (-r) (by linarith) (by linarith)
      refine ⟨C₀,hC₀,?_⟩
      intro n t
      have hh := h n t t.2
      rw [neg_neg] at hh
      exact hh
    · refine ⟨1,zero_le_one,?_⟩
      intro n t
      subst r
      simp [f]
    · obtain ⟨C₀,hC₀,h⟩ := hM.1 r hp
      exact ⟨C₀,hC₀,fun n t => h n t t.2⟩
  refine ⟨B,hB,?_⟩
  intro t
  exact nonnegative_moment_of_narrow_limit _ _ (C.marginal_convergence t) f hc h0 B hB
    (fun n => h (C.index n) t)

end CommonDensityPathLimit

open CommonDensityPathLimit

/-- Factor covariance after undoing the log coordinate in the nth model. -/
def physicalFactorVariance (P : CIRParameters) (n : ℕ) (w : SpaceTime) : ℝ :=
  P.xi^2*(Real.exp w.2.2)^2/(Real.exp w.2.2+epsilon n)

def limitPhysicalFactorVariance (P : CIRParameters) (w : SpaceTime) : ℝ :=
  P.xi^2*Real.exp w.2.2

def physicalFactorDrift (P : CIRParameters) (w : SpaceTime) : ℝ :=
  P.kappa*(P.theta-Real.exp w.2.2)

private theorem CommonDensityPathLimit.effective_flux_L1
    (C : CommonDensityPathLimit A P μ hpos hprice)
    (hV : FluxConvergesL1 A.T
      (fun n w => Real.exp w.2.2*C.approximationDensity n w) (fun w => Real.exp w.2.2*C.density w)) :
    FluxConvergesL1 A.T
      (fun n w => effectiveVariance A P (C.approximationDensity n) w * C.approximationDensity n w)
      (fun w => effectiveVariance A P C.density w * C.density w) := by
  let a := fun w : SpaceTime => A.a (w.1,w.2.1)
  have hm : Measurable a := A.measurable_a.comp (measurable_fst.prodMk measurable_snd.fst)
  have hb : ∀ᵐ w ∂(compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ)), |a w|≤A.amax := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=A.T)))] with w hw
    have hh := A.bounds w.1 hw w.2.1
    change |A.a (w.1,w.2.1)| ≤ A.amax
    rw [abs_of_pos (A.amin_pos.trans_le hh.1)]
    exact hh.2
  have hh := (C.calibrated_flux_L1 hV).mul_bounded (fun _ => a) a A.amax
    (fun _ => hm) hm (fun _ => hb) (ae_of_all _ (fun _ => tendsto_const_nhds))
  have he (f : SpaceTime → ℝ) (w : SpaceTime) :
      a w*(regularized_coefficients A P 0).wholeSpaceCompletedFlux f w =
        effectiveVariance A P f w*f w :=
    (regularized_coefficients A P 0).wholeSpacePriceFlux_eq_density f w
  simp_rw [he] at hh
  exact hh

private theorem factor_flux_L1 (C : CommonDensityPathLimit A P μ hpos hprice)
    (hV : FluxConvergesL1 A.T
      (fun n w => Real.exp w.2.2*C.approximationDensity n w) (fun w => Real.exp w.2.2*C.density w)) :
    FluxConvergesL1 A.T
      (fun n w => physicalFactorVariance P (C.index n) w*C.approximationDensity n w)
      (fun w => limitPhysicalFactorVariance P w*C.density w) := by
  let y := fun w : SpaceTime => Real.exp w.2.2
  let a := fun n w => P.xi^2*y w/(y w+epsilon (C.index n))
  have hM : Measurable y := measurable_snd.snd.exp
  have hm (n : ℕ) : Measurable (a n) := (hM.const_mul _).div (hM.add_const _)
  have hy (w : SpaceTime) : 0 < y w := Real.exp_pos _
  have hb (n : ℕ) (w : SpaceTime) : |a n w| ≤ P.xi^2 := by
    change |P.xi^2*y w/(y w+epsilon (C.index n))| ≤ P.xi^2
    have hden := add_pos (hy w) (epsilon_pos (C.index n))
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (hy w).le) hden.le)]
    exact (div_le_iff₀ hden).2 (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (epsilon_pos _).le) (sq_nonneg _))
  have ha (w : SpaceTime) : Tendsto (fun n => a n w) atTop (𝓝 (P.xi^2)) := by
    have hnum : Tendsto (fun _ : ℕ => P.xi^2*y w) atTop (𝓝 (P.xi^2*y w)) :=
      tendsto_const_nhds
    have hh := hnum.div ((epsilon_tendsto_zero.comp C.strict_index.tendsto_atTop).const_add (y w))
      (show y w+0 ≠ 0 by simpa only [add_zero] using (hy w).ne')
    rw [add_zero,mul_div_cancel_right₀ _ (hy w).ne'] at hh
    exact hh
  have h := hV.mul_bounded a (fun _ => P.xi^2) (P.xi^2) hm measurable_const
    (fun n => ae_of_all _ (hb n)) (ae_of_all _ ha)
  have he (n : ℕ) (w : SpaceTime) :
      a n w*(y w*C.approximationDensity n w) =
        physicalFactorVariance P (C.index n) w*C.approximationDensity n w := by
    dsimp [a,y,physicalFactorVariance]
    ring
  have hf (w : SpaceTime) : P.xi^2*(y w*C.density w)=limitPhysicalFactorVariance P w*C.density w := by
    dsimp [y,limitPhysicalFactorVariance]
    ring
  change FluxConvergesL1 A.T (fun n w => a n w*(y w*C.approximationDensity n w))
    (fun w => P.xi^2*(y w*C.density w)) at h
  simp_rw [he,hf] at h
  exact h

private theorem inverse_diffusion_flux_L1 (C : CommonDensityPathLimit A P μ hpos hprice)
    (hV : FluxConvergesL1 A.T
      (fun n w => Real.exp w.2.2*C.approximationDensity n w) (fun w => Real.exp w.2.2*C.density w)) :
    FluxConvergesL1 A.T
      (fun n w => C.approximationDensity n w/
        ((regularized_coefficients A P (C.index n)).eta (w.1,w.2.2))^2)
      (fun w => Real.exp w.2.2*C.density w/P.xi^2) := by
  have he := C.density_L1.mul_bounded (fun n _ => epsilon (C.index n)) (fun _ => 0) 1
    (fun _ => measurable_const) measurable_const (fun n => ae_of_all _ (fun _ => by
      rw [abs_of_pos (epsilon_pos _)]
      exact epsilon_le_one _))
    (ae_of_all _ (fun _ => epsilon_tendsto_zero.comp C.strict_index.tendsto_atTop))
  have hh := (hV.add he).const_mul (P.xi^2)⁻¹
  have hn (n : ℕ) (w : SpaceTime) :
      (P.xi^2)⁻¹*(Real.exp w.2.2*C.approximationDensity n w+
        epsilon (C.index n)*C.approximationDensity n w) =
      C.approximationDensity n w/((regularized_coefficients A P (C.index n)).eta (w.1,w.2.2))^2 := by
    change _ = C.approximationDensity n w/
      (regularizedEta P.xi (epsilon (C.index n)) (Real.exp w.2.2))^2
    rw [div_eq_mul_inv,
      ← inv_pow (regularizedEta P.xi (epsilon (C.index n)) (Real.exp w.2.2)) 2,
      regularized_inverse_eta_square _ _ _ P.xi_pos (epsilon_pos _) (Real.exp_pos _)]
    rw [div_eq_mul_inv]
    ring
  have hlim (w : SpaceTime) :
      (P.xi^2)⁻¹*(Real.exp w.2.2*C.density w+0*C.density w) =
        Real.exp w.2.2*C.density w/P.xi^2 := by
    rw [zero_mul,add_zero,div_eq_mul_inv,mul_comm]
  simp_rw [hn,hlim] at hh
  exact hh

private theorem factor_drift_flux_L1 (C : CommonDensityPathLimit A P μ hpos hprice)
    (hV : FluxConvergesL1 A.T
      (fun n w => Real.exp w.2.2*C.approximationDensity n w) (fun w => Real.exp w.2.2*C.density w)) :
    FluxConvergesL1 A.T
      (fun n w => physicalFactorDrift P w*C.approximationDensity n w)
      (fun w => physicalFactorDrift P w*C.density w) := by
  have h := (C.density_L1.const_mul (P.kappa*P.theta)).add (hV.const_mul (-P.kappa))
  have he (f : SpaceTime → ℝ) (w : SpaceTime) :
      P.kappa*P.theta*f w+-P.kappa*(Real.exp w.2.2*f w) = physicalFactorDrift P w*f w := by
    unfold physicalFactorDrift
    ring
  have hN : (fun n w => P.kappa*P.theta*C.approximationDensity n w+
        -P.kappa*(Real.exp w.2.2*C.approximationDensity n w)) =
      (fun n w => physicalFactorDrift P w*C.approximationDensity n w) :=
    funext (fun n => funext (he (C.approximationDensity n)))
  have hL : (fun w => P.kappa*P.theta*C.density w+-P.kappa*(Real.exp w.2.2*C.density w)) =
      (fun w => physicalFactorDrift P w*C.density w) := funext (he C.density)
  change FluxConvergesL1 A.T _ _ at h
  exact hN ▸ hL ▸ h

/-- All fluxes required to pass the martingale tests in physical coordinates. -/
structure PhysicalFluxLimits (C : CommonDensityPathLimit A P μ hpos hprice) : Prop where
  factor_weight : FluxConvergesL1 A.T
    (fun n w => Real.exp w.2.2*C.approximationDensity n w) (fun w => Real.exp w.2.2*C.density w)
  price : FluxConvergesL1 A.T
    (fun n w => effectiveVariance A P (C.approximationDensity n) w * C.approximationDensity n w)
    (fun w => effectiveVariance A P C.density w * C.density w)
  factor_drift : FluxConvergesL1 A.T
    (fun n w => physicalFactorDrift P w*C.approximationDensity n w)
    (fun w => physicalFactorDrift P w*C.density w)
  factor_variance : FluxConvergesL1 A.T
    (fun n w => physicalFactorVariance P (C.index n) w*C.approximationDensity n w)
    (fun w => limitPhysicalFactorVariance P w*C.density w)
  mixed : FluxConvergesL1 A.T
    (fun n w => P.rho*Real.sqrt (effectiveVariance A P (C.approximationDensity n) w)*
      Real.sqrt (physicalFactorVariance P (C.index n) w)*C.approximationDensity n w)
    (fun w => P.rho*Real.sqrt (effectiveVariance A P C.density w)*
      Real.sqrt (limitPhysicalFactorVariance P w)*C.density w)
  inverse_log_diffusion : FluxConvergesL1 A.T
    (fun n w => C.approximationDensity n w/
      ((regularized_coefficients A P (C.index n)).eta (w.1,w.2.2))^2)
    (fun w => Real.exp w.2.2*C.density w/P.xi^2)

theorem physical_flux_convergence (C : CommonDensityPathLimit A P μ hpos hprice)
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    PhysicalFluxLimits C := by
  let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
  have hV := C.variance_density_L1 hpositive hinverse
  have hp := C.effective_flux_L1 hV
  have hf := factor_flux_L1 C hV
  refine ⟨hV,hp,factor_drift_flux_L1 C hV,hf,?_,inverse_diffusion_flux_L1 C hV⟩
  let p := C.density
  let pn := C.approximationDensity
  let V := fun w => effectiveVariance A P p w
  let Vn := fun n w => effectiveVariance A P (pn n) w
  let B := limitPhysicalFactorVariance P
  let Bn := fun n => physicalFactorVariance P (C.index n)
  have htime : ∀ᵐ w ∂Ω, w.1∈Icc 0 A.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hV0 (f : SpaceTime → ℝ) (w : SpaceTime) (ht : w.1∈Icc 0 A.T) :
      0 ≤ effectiveVariance A P f w := by
    have ha := A.amin_pos.trans_le (A.bounds w.1 ht w.2.1).1
    exact (div_pos (mul_pos ha (Real.exp_pos _))
      (Calibration.completedConditionalMoment_positive _ _ _)).le
  have hp0 (w : SpaceTime) : 0 ≤ p w := C.nonnegative w
  have hpn0 (n : ℕ) (w : SpaceTime) : 0 ≤ pn n w :=
    (g0_approximation_family A P μ hpos hprice (C.index n)).curve.nonnegative w
  have hB (w : SpaceTime) : 0 ≤ B w := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hBn (n : ℕ) (w : SpaceTime) : 0 ≤ Bn n w :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (add_pos (Real.exp_pos _) (epsilon_pos _)).le
  obtain ⟨hi,hin,hconv⟩ := sqrt_product_L1_tendsto
    (fun n w => Vn n w*pn n w) (fun n w => Bn n w*pn n w) (fun w => V w*p w) (fun w => B w*p w)
    hp.approximants_integrable hf.approximants_integrable hp.integrable hf.integrable
    (fun n => htime.mono (fun w hw => mul_nonneg (hV0 (pn n) w hw) (hpn0 n w)))
    (fun n => ae_of_all _ (fun w => mul_nonneg (hBn n w) (hpn0 n w)))
    (htime.mono (fun w hw => mul_nonneg (hV0 p w hw) (hp0 w)))
    (ae_of_all _ (fun w => mul_nonneg (hB w) (hp0 w))) hp.tendsto hf.tendsto
  have hx : FluxConvergesL1 A.T
      (fun n w => Real.sqrt (Vn n w*pn n w)*Real.sqrt (Bn n w*pn n w))
      (fun w => Real.sqrt (V w*p w)*Real.sqrt (B w*p w)) := ⟨hi,hin,hconv⟩
  have hc := hx.const_mul P.rho
  have he (r v b : ℝ) (hr : 0≤r) :
      P.rho*(Real.sqrt (v*r)*Real.sqrt (b*r)) =
        P.rho*Real.sqrt v*Real.sqrt b*r := by
    rw [Real.sqrt_mul' _ hr,Real.sqrt_mul' _ hr]
    calc
      _ = P.rho*Real.sqrt v*Real.sqrt b*(Real.sqrt r)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hr]
  have hN : (fun n w => P.rho*(Real.sqrt (Vn n w*pn n w)*Real.sqrt (Bn n w*pn n w))) =
      (fun n w => P.rho*Real.sqrt (Vn n w)*Real.sqrt (Bn n w)*pn n w) :=
    funext (fun n => funext (fun w => he _ _ _ (hpn0 n w)))
  have hL : (fun w => P.rho*(Real.sqrt (V w*p w)*Real.sqrt (B w*p w))) =
      (fun w => P.rho*Real.sqrt (V w)*Real.sqrt (B w)*p w) :=
    funext (fun w => he _ _ _ (hp0 w))
  exact hN ▸ hL ▸ hc

end
end LSV.Heston

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Limits.QuantitativeBounds
import LSV.ContinuousLawMomentConvergence
import LSV.LocalizedUnitClockIntegralUniqueness
import LSV.LocalizedVariableBracketFiniteCompensator
import LSV.LocalizedBracketResidualMaximal
import LSV.ClippedIntegralPathTightness
import LSV.TightnessUniformApproximation
import LSV.TightnessPathAssembly
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! Stopped path estimates from bracket energies on the same probability space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV.HestonPreparation
noncomputable section

-- Exact adaptation of unitClock_exists_stopped_piece; the bounded constructor
-- is replaced by the already available unbounded finite-energy constructor.
theorem unitClock_exists_finite_energy_piece
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration μ ℱ=ℱ)
    (W U : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) (hc : ∀ω,Continuous (W · ω))
    (hU : IsStronglyProgressive ℱ U)
    (τ : Ω→Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω=>(τ ω : WithTop (Icc (0:ℝ) d.T))))
    (hE : MemLp (fun w : Ω×ℝ=>d.progressiveRealExtension hT.le U w.2 w.1) 2
      (d.bracketEnergyMeasure μ (d.stoppedBracketDensity (fun _ _=>1) τ))) :
    ∃ B : Ω→C(Icc (0:ℝ) d.T,ℝ),
      d.LocalizedBracketIntegralPiece hT.le μ ℱ W
        (d.progressiveRealExtension hT.le U) (fun _ _=>1) τ B := by
  obtain ⟨hWM,hWsq,hθi,hWQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ W hW hQ hW2 hc τ hτ
  have hθm := d.stoppedBracketDensity_measurable (fun _ _=>1) measurable_const τ
    (d.finite_stoppingTime_measurable ℱ τ hτ)
  have hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),
      0≤d.stoppedBracketDensity (fun _ _=>1) τ w.2 w.1 :=
    ae_of_all _ (fun _=>indicator_nonneg (fun _ _=>by norm_num) _)
  obtain ⟨B,hBm,hBM,hBI,hBQ,hclock⟩ := d.progressive_exists_finiteBracketEnergy_integral_with_actual_energy
    hT μ ℱ (fun t ω=>W (min t (τ ω)) ω) hWM
    (d.stoppedBracketDensity (fun _ _=>1) τ) hθm hθi hθn hWQ hWsq
    (ae_of_all _ (fun ω=>(hc ω).comp (continuous_id.min continuous_const))) U hU hE
  rw [hcomplete] at hBM hBI hBQ
  exact ⟨B,hWM,hWsq,hθi,hWQ,hBm,hBM,hBI,hBQ⟩

-- Stopping at T does not change the Hilbert energy measure, because the
-- reference measure is already restricted to Ioc 0 T.
theorem full_stop_energy_measure (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    d.bracketEnergyMeasure μ
      (d.stoppedBracketDensity (fun _ _=>1) (fun _ : Ω=>⟨d.T,hT.le,le_rfl⟩)) =
      μ.prod (volume.restrict (Ioc 0 d.T)) := by
  unfold OriginalLSVCoefficientValues.bracketEnergyMeasure
  have he : (fun w : Ω×ℝ=>ENNReal.ofReal
      (d.stoppedBracketDensity (fun _ _=>1) (fun _ : Ω=>⟨d.T,hT.le,le_rfl⟩) w.2 w.1))
      =ᵐ[μ.prod (volume.restrict (Ioc 0 d.T))] (fun _=>1) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with w hw
    simp [OriginalLSVCoefficientValues.stoppedBracketDensity,hw.2]
  rw [withDensity_congr_ae he]
  simp

-- Transfer the exact finite-piece estimate to the ORIGINAL local integral.
theorem full_horizon_residual
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration μ ℱ=ℱ)
    (W U V : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) (hc : ∀ω,Continuous (W · ω))
    (hU : IsStronglyProgressive ℱ U) (hV : IsStronglyProgressive ℱ V)
    (hE : MemLp (fun w : Ω×ℝ=>d.progressiveRealExtension hT.le U w.2 w.1) 2
      (μ.prod (volume.restrict (Ioc 0 d.T))))
    (C : ℝ) (hC : 0≤C) (hVb : ∀t ω,|V t ω|≤C)
    (I : Ω→C(Icc (0:ℝ) d.T,ℝ))
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le U) I) :
    ∃ B : Ω→C(Icc (0:ℝ) d.T,ℝ),
      d.LocalizedBracketIntegralPiece hT.le μ ℱ W
        (d.progressiveRealExtension hT.le V) (fun _ _=>1)
        (fun _=>⟨d.T,hT.le,le_rfl⟩) B ∧
      Integrable (fun ω=>‖I ω-B ω‖^2) μ ∧
      (∫ ω,‖I ω-B ω‖^2 ∂μ)≤4*(∫ w : Ω×ℝ,
        (d.progressiveRealExtension hT.le U w.2 w.1-
          d.progressiveRealExtension hT.le V w.2 w.1)^2
          ∂(μ.prod (volume.restrict (Ioc 0 d.T)))) := by
  let τ : Ω→Icc (0:ℝ) d.T := fun _=>⟨d.T,hT.le,le_rfl⟩
  have hτ : IsStoppingTime ℱ (fun ω=>(τ ω : WithTop (Icc (0:ℝ) d.T))) :=
    isStoppingTime_const ℱ _
  have hmeasure : d.bracketEnergyMeasure μ (d.stoppedBracketDensity (fun _ _=>1) τ) =
      μ.prod (volume.restrict (Ioc 0 d.T)) := full_stop_energy_measure d hT μ
  obtain ⟨J,hJ⟩ := unitClock_exists_finite_energy_piece d hT μ ℱ hcomplete W U hW hQ hW2 hc hU τ hτ
    (by rw [hmeasure]; exact hE)
  obtain ⟨B,hB⟩ := d.unitClock_exists_stopped_piece hT μ ℱ hcomplete W V hW hQ hW2 hc hV C hC hVb τ hτ
  have he := hI.eq_stopped_piece (hT:=hT) hJ hτ hW hQ hW2 hc hU
  have he' : I=ᵐ[μ]J := by
    filter_upwards [he] with ω hω
    ext t
    have ht : min t (τ ω)=t := min_eq_left t.2.2
    simpa only [ht] using hω t
  have hr := hJ.residual_maximal_energy (hT:=hT) hB hτ
  rw [hmeasure] at hr
  have hnorm : (fun ω=>‖I ω-B ω‖^2)=ᵐ[μ](fun ω=>‖J ω-B ω‖^2) :=
    he'.mono (fun ω hω => by
      change ‖I ω-B ω‖^2 = ‖J ω-B ω‖^2
      rw [hω])
  exact ⟨B,hB,hr.1.congr hnorm.symm,(integral_congr_ae hnorm).le.trans hr.2⟩

-- A uniform first-power tail pays for clipping the square root of variance.
theorem variance_clip_power_bound (a R s : ℝ) (ha : 0≤a) (hR : 0<R) (hs : 1<s) :
    (Real.sqrt a-Real.sqrt (min a R))^2≤R^(1-s)*a^s := by
  have h := clipped_sqrt_loss a R ha hR.le
  by_cases hab : a≤R
  · rw [min_eq_left hab,sub_self,zero_pow (by decide : (2:ℕ)≠0)]
    positivity
  · have hh : max (a-R) 0≤a := max_le (by linarith) ha
    exact h.trans (hh.trans (first_power_tail a R s hR (le_of_not_ge hab) hs))

theorem signed_clip_power_bound (a R s : ℝ) (hR : 0<R) (hs : 1<s) :
    |a-scalarClip R a|≤R^(1-s)*|a|^s := by
  by_cases h : |a|≤R
  · have hh := abs_le.mp h
    unfold scalarClip
    rw [min_eq_right hh.2,max_eq_right hh.1,sub_self,abs_zero]
    positivity
  · have htail := first_power_tail |a| R s hR (le_of_not_ge h) hs
    apply le_trans _ htail
    rcases le_total a 0 with ha|ha
    · have hmin : a≤R := by linarith
      unfold scalarClip
      rw [min_eq_right hmin,abs_of_nonpos ha]
      by_cases hh : a≤ -R
      · rw [max_eq_left hh,abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_right (le_of_not_ge hh),sub_self,abs_zero]
        linarith
    · unfold scalarClip
      rw [abs_of_nonneg ha]
      have hh : -R≤min R a := le_min (by linarith) (by linarith)
      rw [max_eq_right hh,abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
      linarith [le_min (show 0≤R by linarith) ha]

-- A tight family of approximations with a uniform L² error going to zero
-- implies tightness, regardless of dependence between X and its approximation.
theorem tight_of_uniform_square_approximation {ι Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : ι→ProbabilityMeasure Ω) (X : ι→Ω→E) (hX : ∀ i,Measurable (X i))
    (Y : ℕ→ι→Ω→E) (hY : ∀ n i,Measurable (Y n i))
    (hTight : ∀ n,IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (Y n i))))
    (e : ℕ→ℝ) (he : Tendsto e atTop (𝓝 0))
    (hi : ∀ n i,Integrable (fun ω=>(dist (X i ω) (Y n i ω))^2) (P i:Measure Ω))
    (hb : ∀ n i,(∫ ω,(dist (X i ω) (Y n i ω))^2 ∂(P i:Measure Ω))≤e n) :
    IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (X i))) := by
  apply isTight_of_uniform_approximation_in_probability P X hX
  intro r δ hr hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp he) (δ*r^2) (by positivity))
  refine ⟨Y N,hY N,hTight N,?_⟩
  intro i
  let μ : Measure Ω := P i
  let f : Ω→ℝ≥0∞ := fun ω=>ENNReal.ofReal ((dist (X i ω) (Y N i ω))^2)
  have hf : Measurable f := (((hX i).dist (hY N i)).pow_const 2).ennreal_ofReal
  have hsmall : e N≤δ*r^2 := by
    have hh := hN N le_rfl
    rw [Real.dist_eq,sub_zero] at hh
    exact (le_abs_self _).trans hh.le
  have hne : ENNReal.ofReal (r^2)≠0 := by positivity
  have hnt : ENNReal.ofReal (r^2)≠⊤ := ENNReal.ofReal_ne_top
  have hMarkov := meas_ge_le_lintegral_div (μ:=μ) hf.aemeasurable hne hnt
  have hsub : {ω | r<dist (X i ω) (Y N i ω)}⊆{ω | ENNReal.ofReal (r^2)≤f ω} := by
    intro ω hω
    change r < dist (X i ω) (Y N i ω) at hω
    exact ENNReal.ofReal_le_ofReal (by nlinarith [dist_nonneg (x:=X i ω) (y:=Y N i ω)])
  apply (measure_mono hsub).trans (hMarkov.trans ?_)
  have hlin : (∫⁻ ω,f ω ∂μ)=ENNReal.ofReal (∫ ω,(dist (X i ω) (Y N i ω))^2 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi N i) (ae_of_all _ (fun _=>sq_nonneg _))).symm
  rw [hlin]
  apply (ENNReal.div_le_iff hne hnt).mpr
  rw [←ENNReal.ofReal_mul hδ.le]
  exact ENNReal.ofReal_le_ofReal ((hb N i).trans hsmall)


end
end LSV.HestonPreparation

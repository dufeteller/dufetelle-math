/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantPriceJet
import DufetelleMath.MathematicalFinance.CIRGammaEnergyCutoffs
import DufetelleMath.MathematicalFinance.CIRMeanEnergyProjection

/-! Closed graph membership of price profiles constant in the factor. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

private theorem integral_cirEnergyMeasure_price_prod {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool) (f : ℝ × ℝ → ℝ) :
    (∫ z, f z ∂cirEnergyMeasure ν rate j heavy) =
      ∫ z, f z*(if heavy then 1+z.2 else 1)*gammaPDFReal ν rate z.2
        ∂(volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)).prod volume := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let σ (y : ℝ) := if heavy then 1+y else 1
  have : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  have hσ : Continuous σ := by cases heavy <;> simp [σ] <;> fun_prop
  have hp : Measurable (gammaPDF ν rate) := (measurable_gammaPDFReal ν rate).ennreal_ofReal
  have hD : Measurable (fun y => gammaPDF ν rate y*ENNReal.ofReal (σ y)) := hp.mul hσ.measurable.ennreal_ofReal
  have hEq : cirEnergyMeasure ν rate j heavy = (w.prod volume).withDensity
      (fun z : ℝ × ℝ => gammaPDF ν rate z.2*ENNReal.ofReal (σ z.2)) := by
    rw [cirEnergyMeasure,gammaMeasure,← withDensity_mul _ hp hσ.measurable.ennreal_ofReal]
    exact prod_withDensity_right hD
  have hMeas : Measurable (fun z : ℝ × ℝ => gammaPDF ν rate z.2*ENNReal.ofReal (σ z.2)) :=
    hD.comp measurable_snd
  rw [hEq, integral_withDensity_eq_integral_toReal_smul hMeas
    (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change (ENNReal.ofReal (gammaPDFReal ν rate z.2)*ENNReal.ofReal (σ z.2)).toReal • f z = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hν hr _), smul_eq_mul]
    by_cases hz : 0 ≤ z.2
    · have hs : 0 ≤ σ z.2 := by cases heavy <;> simp [σ]; positivity
      rw [ENNReal.toReal_ofReal hs]
      change gammaPDFReal ν rate z.2*σ z.2*f z = f z*σ z.2*gammaPDFReal ν rate z.2
      ring
    · have hg : gammaPDFReal ν rate z.2 = 0 := by simp [gammaPDFReal,hz]
      simp [hg]

private theorem cirJetLp_norm_sq_components {μ : Measure (ℝ × ℝ)}
    (u : Lp (EuclideanSpace ℝ (Fin 3)) 2 μ) :
    ‖u‖^2 = (∫ z, (u z 0)^2 ∂μ)+(∫ z, (u z 1)^2 ∂μ)+(∫ z, (u z 2)^2 ∂μ) := by
  have i (k : Fin 3) : Integrable (fun z => (u z k)^2) μ := ((Lp.memLp u).eval_piLp k).integrable_sq
  have i01 : Integrable (fun z => (u z 0)^2+(u z 1)^2) μ := (i 0).add (i 1)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_add (i 0) (i 1)]
  change (∫ z, ⟪u z,u z⟫_ℝ ∂μ) = (∫ z, (u z 0)^2+(u z 1)^2 ∂μ)+(∫ z, (u z 2)^2 ∂μ)
  rw [← integral_add i01 (i 2)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change ⟪u z,u z⟫_ℝ = (u z 0)^2+(u z 1)^2+(u z 2)^2
    rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]

/-- A compact price profile that is constant in the factor belongs to
the closed physical energy graph, at both stationary factor weights. -/
theorem cirConstantPriceJet_mem_closedEnergyGraph {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (l : ℝ → ℝ) (hl : ContDiff ℝ ∞ l) (hlC : HasCompactSupport l)
    (hLp : MemLp (cirConstantPriceJet ν rate l (deriv l)) 2 (cirEnergyMeasure ν rate j heavy)) :
    hLp.toLp (cirConstantPriceJet ν rate l (deriv l)) ∈
      cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) := by
  let μ := cirEnergyMeasure ν rate j heavy
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  have : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let U := hLp.toLp (cirConstantPriceJet ν rate l (deriv l))
  let ε (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε⟩
  let η (n : ℕ) := cirCompactCutoff (ε n)
  let ψ (n : ℕ) := cirInteriorTensorTest l (η n) hl hlC (cirCompactCutoff_smooth_support (hε n)).1
    (cirCompactCutoff_smooth_support (hε n)).2.1 (cirCompactCutoff_smooth_support (hε n)).2.2
  let P (n : ℕ) := cirInteriorTestJetLinearMap ν rate μ (ψ n)
  have hP (n : ℕ) : P n ∈ cirClosedEnergyGraph ν rate μ := (cirInteriorTestOnGraph ν rate μ (ψ n)).prop
  let F (n : ℕ) (z : ℝ × ℝ) := (l z.1*(η n z.2-1))^2
  let G (n : ℕ) (z : ℝ × ℝ) := (rate/ν)*z.2*(deriv l z.1*(η n z.2-1))^2
  let K (n : ℕ) (z : ℝ × ℝ) := z.2*(l z.1*deriv (η n) z.2)^2
  have hE (n : ℕ) : ‖P n-U‖^2 = (∫ z, F n z ∂μ)+(∫ z, G n z ∂μ)+(∫ z, K n z ∂μ) := by
    rw [cirJetLp_norm_sq_components]
    have h₀ : (fun z => ((P n-U) z 0)^2) =ᵐ[μ] F n := by
      filter_upwards [Lp.coeFn_sub (P n) U,(memLp_cirEnergyJet ν rate μ (ψ n)).coeFn_toLp,hLp.coeFn_toLp]
        with z hsub hp hu
      change P n z = _ at hp
      change U z = _ at hu
      rw [hsub,Pi.sub_apply,hp,hu]
      change (l z.1*η n z.2-l z.1)^2 = (l z.1*(η n z.2-1))^2
      congr 1
      ring
    have h₁ : (fun z => ((P n-U) z 1)^2) =ᵐ[μ] G n := by
      filter_upwards [Lp.coeFn_sub (P n) U,(memLp_cirEnergyJet ν rate μ (ψ n)).coeFn_toLp,hLp.coeFn_toLp,
        cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy] with z hsub hp hu hz
      change P n z = _ at hp
      change U z = _ at hu
      rw [hsub,Pi.sub_apply,hp,hu]
      change (Real.sqrt (rate*z.2/ν)*fderiv ℝ (ψ n).val z (1,0)-
        Real.sqrt (rate*z.2/ν)*deriv l z.1)^2 = G n z
      rw [(cirInteriorTensorTest_derivatives hl hlC (cirCompactCutoff_smooth_support (hε n)).1
        (cirCompactCutoff_smooth_support (hε n)).2.1 (cirCompactCutoff_smooth_support (hε n)).2.2 z).1]
      have he : Real.sqrt (rate*z.2/ν)*(deriv l z.1*η n z.2)-Real.sqrt (rate*z.2/ν)*deriv l z.1 =
          Real.sqrt (rate*z.2/ν)*(deriv l z.1*(η n z.2-1)) := by ring
      rw [he,mul_pow,Real.sq_sqrt (by positivity)]
      dsimp only [G]
      ring
    have h₂ : (fun z => ((P n-U) z 2)^2) =ᵐ[μ] K n := by
      filter_upwards [Lp.coeFn_sub (P n) U,(memLp_cirEnergyJet ν rate μ (ψ n)).coeFn_toLp,hLp.coeFn_toLp,
        cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy] with z hsub hp hu hz
      change P n z = _ at hp
      change U z = _ at hu
      rw [hsub,Pi.sub_apply,hp,hu]
      change (Real.sqrt z.2*fderiv ℝ (ψ n).val z (0,1)-0)^2 = K n z
      rw [(cirInteriorTensorTest_derivatives hl hlC (cirCompactCutoff_smooth_support (hε n)).1
        (cirCompactCutoff_smooth_support (hε n)).2.1 (cirCompactCutoff_smooth_support (hε n)).2.2 z).2,
        sub_zero,mul_pow,Real.sq_sqrt hz.le]
    rw [integral_congr_ae h₀,integral_congr_ae h₁,integral_congr_ae h₂]
  have hF : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 0) := by
    refine ((tendsto_cirCompactCutoff_tensor_mass_error w l hν hr heavy 0).comp hε₀).congr fun n => ?_
    rw [integral_cirEnergyMeasure_price_prod (by linarith : 0 < ν) hr j heavy]
    simp only [Function.comp_apply,pow_zero,mul_one,F,η]
    rfl
  have hG : Tendsto (fun n => ∫ z, G n z ∂μ) atTop (𝓝 0) := by
    have h := ((tendsto_cirCompactCutoff_tensor_mass_error w (deriv l) hν hr heavy 1).comp hε₀).const_mul (rate/ν)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [integral_cirEnergyMeasure_price_prod (by linarith : 0 < ν) hr j heavy, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by simp only [pow_one,G,η]; ring
  have hK : Tendsto (fun n => ∫ z, K n z ∂μ) atTop (𝓝 0) := by
    refine ((tendsto_cirCompactCutoff_tensor_derivative_energy w l hν hr heavy).comp hε₀).congr fun n => ?_
    rw [integral_cirEnergyMeasure_price_prod (by linarith : 0 < ν) hr j heavy]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by simp only [K,η]; ring
  have hSq : Tendsto (fun n => ‖P n-U‖^2) atTop (𝓝 0) := by
    simpa only [← hE,add_zero] using (hF.add hG).add hK
  have hNorm : Tendsto (fun n => ‖P n-U‖) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
    rw [Real.sqrt_zero] at h
    refine h.congr fun n => ?_
    exact Real.sqrt_sq (norm_nonneg (P n-U))
  have hLim : Tendsto P atTop (𝓝 U) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_eq_norm] using hNorm
  exact (cirInteriorTestJetLinearMap ν rate μ).range.isClosed_topologicalClosure.mem_of_tendsto
    hLim (Eventually.of_forall hP)

end DufetelleMath.MathematicalFinance

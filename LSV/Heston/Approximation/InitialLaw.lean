/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Approximation.CoefficientBounds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace LSV.Heston
noncomputable section
open HestonPreparation

def physicalLog (z : ℝ×ℝ) : ℝ×ℝ := (z.1,Real.log z.2)
def physicalExp (z : ℝ×ℝ) : ℝ×ℝ := (z.1,Real.exp z.2)
def logRadius (n : ℕ) : ℝ := Real.log ((n:ℝ)+1)
def clampInitial (n : ℕ) (z : ℝ×ℝ) : ℝ×ℝ := (z.1,clampLog (logRadius n) z.2)
def logInitialLaw (μ : ProbabilityMeasure (ℝ×ℝ)) : ProbabilityMeasure (ℝ×ℝ) := μ.map physicalLog
def clippedInitialLaw (μ : ProbabilityMeasure (ℝ×ℝ)) (n : ℕ) : ProbabilityMeasure (ℝ×ℝ) :=
  (logInitialLaw μ).map (clampInitial n)

private theorem physicalLog_measurable : Measurable physicalLog := by
  unfold physicalLog
  fun_prop
private theorem clampInitial_measurable (n : ℕ) : Measurable (clampInitial n) := by
  unfold clampInitial clampLog
  fun_prop
private theorem logRadius_nonneg (n : ℕ) : 0≤logRadius n := by
  apply Real.log_nonneg
  have hn : (0:ℝ)≤(n:ℝ) := Nat.cast_nonneg n
  linarith
private theorem logRadius_tendsto : Tendsto logRadius atTop atTop := by
  exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

private theorem clampInitial_eventually (z : ℝ×ℝ) :
    ∀ᶠ n in atTop, clampInitial n z=z := by
  filter_upwards [logRadius_tendsto.eventually (eventually_ge_atTop |z.2|)] with n hn
  have hz := abs_le.mp hn
  simp only [clampInitial,clampLog_eq_of_bounds _ _ hz.1 hz.2,Prod.mk.eta]

private theorem logInitialLaw_exp (μ : ProbabilityMeasure (ℝ×ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ×ℝ)),0<z.2) :
    (logInitialLaw μ).map physicalExp=μ := by
  have hm : Measurable physicalExp := by unfold physicalExp; fun_prop
  apply Subtype.ext
  change Measure.map physicalExp (Measure.map physicalLog (μ : Measure (ℝ×ℝ)))=(μ : Measure (ℝ×ℝ))
  rw [Measure.map_map hm physicalLog_measurable]
  have heq : physicalExp ∘ physicalLog =ᵐ[(μ : Measure (ℝ×ℝ))] id := by
    filter_upwards [hpos] with z hz
    simp [physicalExp,physicalLog,Real.exp_log hz]
  rw [Measure.map_congr heq,Measure.map_id]

private theorem clipped_price (μ : ProbabilityMeasure (ℝ×ℝ)) (n : ℕ) :
    (clippedInitialLaw μ n).map Prod.fst=μ.map Prod.fst := by
  apply Subtype.ext
  change Measure.map Prod.fst (Measure.map (clampInitial n) (Measure.map physicalLog (μ : Measure (ℝ×ℝ)))) = _
  rw [Measure.map_map measurable_fst (clampInitial_measurable n)]
  rw [Measure.map_map (measurable_fst.comp (clampInitial_measurable n)) physicalLog_measurable]
  rfl

private theorem clipped_tendsto (μ : ProbabilityMeasure (ℝ×ℝ)) :
    Tendsto (clippedInitialLaw μ) atTop (𝓝 (logInitialLaw μ)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hlim (z : ℝ×ℝ) : Tendsto (fun n => f (clampInitial n z)) atTop (𝓝 (f z)) := by
    have heq : (fun n => f (clampInitial n z)) =ᶠ[atTop] (fun _ => f z) :=
      (clampInitial_eventually z).mono (fun _ hn => congrArg f hn)
    exact tendsto_const_nhds.congr' heq.symm
  have h := tendsto_integral_of_dominated_convergence (μ := (logInitialLaw μ : Measure (ℝ×ℝ)))
    (fun _ => ‖f‖) (F := fun n z => f (clampInitial n z)) (f := fun z => f z)
    (fun n => (f.continuous.measurable.comp (clampInitial_measurable n)).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ (fun z => f.norm_coe_le_norm _))
    (ae_of_all _ hlim)
  simpa only [clippedInitialLaw,ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable (clampInitial_measurable _) f.continuous.stronglyMeasurable] using h

private theorem exp_clamp_bound (n : ℕ) (p z : ℝ) :
    Real.exp (p*clampLog (logRadius n) z) ≤ 1+Real.exp (p*z) := by
  by_cases hp : 0≤p
  · exact clampLog_exp_upper _ _ _ (logRadius_nonneg n) hp
  · simpa using clampLog_exp_inverse_upper (logRadius n) z (-p) (logRadius_nonneg n) (by linarith)

private theorem clipped_gaussian (μ : ProbabilityMeasure (ℝ×ℝ)) (n : ℕ) (l : ℝ) (hl : 0≤l) :
    Integrable (fun z : ℝ×ℝ => Real.exp (l*z.2^2)) (clippedInitialLaw μ n : Measure (ℝ×ℝ)) := by
  have hf : Measurable (fun z : ℝ×ℝ => Real.exp (l*z.2^2)) := by fun_prop
  change Integrable _ (Measure.map (clampInitial n) (logInitialLaw μ : Measure (ℝ×ℝ)))
  apply (integrable_map_measure hf.aestronglyMeasurable (clampInitial_measurable n).aemeasurable).mpr
  apply (integrable_const (Real.exp (l*(logRadius n)^2))).mono'
    (hf.comp (clampInitial_measurable n)).aestronglyMeasurable
  apply ae_of_all
  intro z
  change |Real.exp (l*(clampInitial n z).2^2)| ≤ Real.exp (l*(logRadius n)^2)
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hb := clampLog_bounds (logRadius n) z.2 (logRadius_nonneg n)
  change l*(clampLog (logRadius n) z.2)^2 ≤ _
  have hs : (clampLog (logRadius n) z.2)^2 ≤ (logRadius n)^2 := by nlinarith [logRadius_nonneg n]
  exact mul_le_mul_of_nonneg_left hs hl

private theorem log_moment (μ : ProbabilityMeasure (ℝ×ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ×ℝ)),0<z.2) (p : ℝ)
    (hi : Integrable (fun z : ℝ×ℝ => z.2^p) (μ : Measure (ℝ×ℝ))) :
    Integrable (fun z : ℝ×ℝ => Real.exp (p*z.2)) (logInitialLaw μ : Measure (ℝ×ℝ)) ∧
    (∫ z,Real.exp (p*z.2) ∂(logInitialLaw μ : Measure (ℝ×ℝ)))=
      ∫ z,z.2^p ∂(μ : Measure (ℝ×ℝ)) := by
  have hf : Measurable (fun z : ℝ×ℝ => Real.exp (p*z.2)) := by fun_prop
  have heq : (fun z : ℝ×ℝ => Real.exp (p*(physicalLog z).2)) =ᵐ[(μ : Measure (ℝ×ℝ))]
      (fun z : ℝ×ℝ => z.2^p) := by
    filter_upwards [hpos] with z hz
    simp only [physicalLog,Real.rpow_def_of_pos hz]
    rw [mul_comm]
  constructor
  · exact (integrable_map_measure hf.aestronglyMeasurable physicalLog_measurable.aemeasurable).mpr
      (hi.congr heq.symm)
  · change (∫ z,Real.exp (p*z.2) ∂Measure.map physicalLog (μ : Measure (ℝ×ℝ)))=_
    rw [integral_map_of_stronglyMeasurable physicalLog_measurable hf.stronglyMeasurable]
    exact integral_congr_ae heq

private theorem clipped_moment (μ : ProbabilityMeasure (ℝ×ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ×ℝ)),0<z.2) (p : ℝ)
    (hi : Integrable (fun z : ℝ×ℝ => z.2^p) (μ : Measure (ℝ×ℝ))) (n : ℕ) :
    Integrable (fun z : ℝ×ℝ => Real.exp (p*z.2)) (clippedInitialLaw μ n : Measure (ℝ×ℝ)) ∧
    (∫ z,Real.exp (p*z.2) ∂(clippedInitialLaw μ n : Measure (ℝ×ℝ)))≤
      1+∫ z,z.2^p ∂(μ : Measure (ℝ×ℝ)) := by
  obtain ⟨hl,heq⟩ := log_moment μ hpos p hi
  have hf : Measurable (fun z : ℝ×ℝ => Real.exp (p*z.2)) := by fun_prop
  have hb : ∀ z : ℝ×ℝ,Real.exp (p*(clampInitial n z).2) ≤ 1+Real.exp (p*z.2) :=
    fun z => exp_clamp_bound n p z.2
  have hdom := (integrable_const (1:ℝ)).add hl
  have hpull : Integrable (fun z => Real.exp (p*(clampInitial n z).2)) (logInitialLaw μ : Measure (ℝ×ℝ)) := by
    apply hdom.mono' (hf.comp (clampInitial_measurable n)).aestronglyMeasurable
    exact ae_of_all _ (fun z => by simpa only [Function.comp_def,Pi.add_apply,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hb z)
  constructor
  · exact (integrable_map_measure hf.aestronglyMeasurable (clampInitial_measurable n).aemeasurable).mpr hpull
  · change (∫ z,Real.exp (p*z.2) ∂Measure.map (clampInitial n) (logInitialLaw μ : Measure (ℝ×ℝ)))≤_
    rw [integral_map_of_stronglyMeasurable (clampInitial_measurable n) hf.stronglyMeasurable]
    have h := integral_mono hpull hdom hb
    simpa [integral_add (integrable_const (1:ℝ)) hl,heq] using h

/-- A concrete joint pushforward; no independence or new initial moment is assumed. -/
structure InitialLogApproximation (μ : ProbabilityMeasure (ℝ×ℝ)) where
  laws : ℕ → ProbabilityMeasure (ℝ×ℝ)
  actual : ∀ n,laws n=clippedInitialLaw μ n
  physical_limit : (logInitialLaw μ).map physicalExp=μ
  price : ∀ n,(laws n).map Prod.fst=μ.map Prod.fst
  narrow : Tendsto laws atTop (𝓝 (logInitialLaw μ))
  gaussian : ∀ n l,0≤l→Integrable (fun z : ℝ×ℝ => Real.exp (l*z.2^2)) (laws n : Measure (ℝ×ℝ))
  moments : ∀ p : ℝ, Integrable (fun z : ℝ×ℝ => z.2^p) (μ : Measure (ℝ×ℝ)) → ∀ n,
    Integrable (fun z : ℝ×ℝ => Real.exp (p*z.2)) (laws n : Measure (ℝ×ℝ)) ∧
    (∫ z,Real.exp (p*z.2) ∂(laws n : Measure (ℝ×ℝ)))≤1+∫ z,z.2^p ∂(μ : Measure (ℝ×ℝ))

def initial_log_approximation (μ : ProbabilityMeasure (ℝ×ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ×ℝ)),0<z.2) : InitialLogApproximation μ where
  laws := clippedInitialLaw μ
  actual := fun _ => rfl
  physical_limit := logInitialLaw_exp μ hpos
  price := clipped_price μ
  narrow := clipped_tendsto μ
  gaussian := clipped_gaussian μ
  moments := clipped_moment μ hpos

private def initialClipScale (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹

/-- The factor on the clipped initial law is bounded below by the
regularisation scale. -/
theorem clippedInitial_factor_ge_epsilon (μ : ProbabilityMeasure (ℝ×ℝ)) (n : ℕ) :
    ∀ᵐ z ∂(clippedInitialLaw μ n : Measure (ℝ×ℝ)), ((n:ℝ)+1)⁻¹ ≤ Real.exp z.2 := by
  change ∀ᵐ z ∂Measure.map (clampInitial n) (logInitialLaw μ : Measure (ℝ×ℝ)), _
  apply (ae_map_iff (clampInitial_measurable n).aemeasurable
    (measurableSet_le measurable_const measurable_snd.exp)).2
  exact ae_of_all _ (fun z => clipped_factor_ge_epsilon n z)
where
  clipped_factor_ge_epsilon (n : ℕ) (z : ℝ×ℝ) :
      initialClipScale n ≤ Real.exp (clampInitial n z).2 := by
    have h := (clampLog_bounds (logRadius n) z.2 (logRadius_nonneg n)).1
    have hn : 0 < (n:ℝ)+1 := by positivity
    change initialClipScale n ≤ Real.exp (clampLog (logRadius n) z.2)
    have hε : Real.exp (-logRadius n) = initialClipScale n := by
      rw [Real.exp_neg,logRadius,Real.exp_log hn]
      rfl
    rw [← hε]
    exact Real.exp_le_exp.mpr h

/-- A positive power of the ratio of the cutoff scale to the clipped
factor converges to zero in expectation for every initial law. -/
theorem clippedInitial_scaled_inverse_tendsto
    (μ : ProbabilityMeasure (ℝ×ℝ)) (a : ℝ) (ha : 0<a) :
    Tendsto (fun n => ∫ z, (((n:ℝ)+1)⁻¹/Real.exp z.2)^a
      ∂(clippedInitialLaw μ n : Measure (ℝ×ℝ))) atTop (𝓝 0) := by
  change Tendsto (fun n => ∫ z, (initialClipScale n/Real.exp z.2)^a
    ∂(clippedInitialLaw μ n : Measure (ℝ×ℝ))) atTop (𝓝 0)
  let m : Measure (ℝ×ℝ) := logInitialLaw μ
  let F (n : ℕ) (z : ℝ×ℝ) := (initialClipScale n/Real.exp (clampInitial n z).2)^a
  have hmeas (n : ℕ) : Measurable (fun z : ℝ×ℝ => (initialClipScale n/Real.exp z.2)^a) :=
    (measurable_const.div measurable_snd.exp).pow_const _
  have hn : Tendsto initialClipScale atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0)
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0))
  have ht (z : ℝ×ℝ) : Tendsto (fun n => F n z) atTop (𝓝 0) := by
    have hh := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp
      (show Tendsto (fun n => initialClipScale n/Real.exp z.2) atTop (𝓝 0) by simpa using hn.div_const (Real.exp z.2))
    have hlim : Tendsto (fun n => (initialClipScale n/Real.exp z.2)^a) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow ha.ne'] using hh
    exact hlim.congr' ((clampInitial_eventually z).mono (fun n hn => by simp only [F,hn]))
  have h := tendsto_integral_of_dominated_convergence (μ := m)
    (fun _ => (1:ℝ)) (F := F) (f := fun _ => 0)
    (fun n => ((hmeas n).comp (clampInitial_measurable n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (fun z => by
      have h₀ : 0 < initialClipScale n := by unfold initialClipScale; positivity
      have hY := Real.exp_pos (clampInitial n z).2
      have hb := clippedInitial_factor_ge_epsilon.clipped_factor_ge_epsilon n z
      have hq : 0 ≤ initialClipScale n/Real.exp (clampInitial n z).2 := div_nonneg h₀.le hY.le
      change ‖(initialClipScale n/Real.exp (clampInitial n z).2)^a‖ ≤ 1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hq _),← Real.one_rpow a]
      exact Real.rpow_le_rpow hq ((div_le_iff₀ hY).2 (by simpa using hb)) ha.le))
    (ae_of_all _ ht)
  simpa only [F,m,clippedInitialLaw,ProbabilityMeasure.toMeasure_map,integral_zero,
    integral_map_of_stronglyMeasurable (clampInitial_measurable _) (hmeas _).stronglyMeasurable] using h

end
end LSV.Heston

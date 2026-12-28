/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.NonnegativeLocalMartingale

/-! Lyapunov exit tests for normalized stopped densities. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- If stopped densities coincide with an integrable density off their
exit events, and their mass on the exits vanishes, then the limiting
density has the same total mass. -/
theorem integral_eq_of_stopped_density_exit_mass
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Integrable X μ) {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, Integrable (Y n) μ) {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n))
    (hEq : ∀ n, ∀ᵐ ω ∂μ, ω ∉ E n → Y n ω = X ω)
    (hExhaust : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ E n)
    (hMass : ∀ n, (∫ ω, Y n ω ∂μ) = 1)
    (hExit : Tendsto (fun n => ∫ ω in E n, Y n ω ∂μ) atTop (𝓝 0)) :
    (∫ ω, X ω ∂μ) = 1 := by
  let f := fun n => (E n)ᶜ.indicator X
  have hLim : Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, X ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => ‖X ω‖)
      (Eventually.of_forall fun n => (hX.indicator (hE n).compl).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ ?_) hX.norm ?_
    · intro ω
      by_cases hw : ω ∈ E n
      · simp only [f, indicator_of_notMem (show ω ∉ (E n)ᶜ from by simpa using hw), norm_zero]
        exact norm_nonneg _
      · simp only [f,indicator_of_mem (show ω ∈ (E n)ᶜ from hw)]
        exact le_rfl
    · filter_upwards [hExhaust] with ω hw
      apply tendsto_const_nhds.congr'
      filter_upwards [hw] with n hn
      simp only [f,indicator_of_mem (show ω ∈ (E n)ᶜ from hn)]
  have he (n : ℕ) : (∫ ω, f n ω ∂μ) = 1-(∫ ω in E n, Y n ω ∂μ) := by
    rw [show (∫ ω, f n ω ∂μ) = ∫ ω in (E n)ᶜ, X ω ∂μ from integral_indicator (hE n).compl]
    have hCong : (∫ ω in (E n)ᶜ, X ω ∂μ) = ∫ ω in (E n)ᶜ, Y n ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [(hEq n).filter_mono ae_restrict_le,ae_restrict_mem (hE n).compl] with ω he hw
      exact (he hw).symm
    rw [hCong, setIntegral_compl (hE n) (hY n),hMass]
  have hOne : Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 1) := by
    simpa only [he,sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hExit
  exact tendsto_nhds_unique hLim hOne

/-- The locally martingale density is a true martingale when stopped
tilted densities lose vanishing mass on the exit events at each time. -/
theorem martingale_of_stopped_density_exit_mass
    {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXi : ∀ t, Integrable (X t) μ)
    (hX₀ : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ X t ω)
    (hX : Locally (fun Z => Martingale Z ℱ μ) ℱ X μ)
    (Y : ι → ℕ → Ω → ℝ) (E : ι → ℕ → Set Ω)
    (hYi : ∀ t n, Integrable (Y t n) μ)
    (hE : ∀ t n, MeasurableSet (E t n))
    (hEq : ∀ t n, ∀ᵐ ω ∂μ, ω ∉ E t n → Y t n ω = X t ω)
    (hExhaust : ∀ t, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ E t n)
    (hMass : ∀ t n, (∫ ω, Y t n ω ∂μ) = 1)
    (hExit : ∀ t, Tendsto (fun n => ∫ ω in E t n, Y t n ω ∂μ) atTop (𝓝 0)) :
    Martingale X ℱ μ := by
  have h (t : ι) : (∫ ω, X t ω ∂μ) = 1 :=
    integral_eq_of_stopped_density_exit_mass (hXi t) (hYi t) (hE t)
      (hEq t) (hExhaust t) (hMass t) (hExit t)
  exact LSV.ae_nonnegative_local_martingale_of_constant_expectation μ ℱ X hXa hXi hX₀ hX
    (fun s t _ => (h t).trans (h s).symm)

/-- A uniform Lyapunov expectation under stopped densities forces their
mass on increasing exit levels to tend to zero. -/
theorem tendsto_stopped_density_exit_mass_of_lyapunov
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y V : ℕ → Ω → ℝ} {E : ℕ → Set Ω} {C : ℝ}
    (hY : ∀ n, Integrable (Y n) μ) (hPosY : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Y n ω)
    (hPosV : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ V n ω)
    (hI : ∀ n, Integrable (fun ω => Y n ω*V n ω) μ)
    (hE : ∀ n, MeasurableSet (E n))
    (hExit : ∀ n, ∀ᵐ ω ∂μ, ω ∈ E n → (n : ℝ)+1 ≤ V n ω)
    (hBound : ∀ n, (∫ ω, Y n ω*V n ω ∂μ) ≤ C) :
    Tendsto (fun n => ∫ ω in E n, Y n ω ∂μ) atTop (𝓝 0) := by
  have hUpper (n : ℕ) : (∫ ω in E n, Y n ω ∂μ) ≤ C/((n:ℝ)+1) := by
    have hc : 0 < (n : ℝ)+1 := by positivity
    apply (le_div_iff₀ hc).2
    rw [mul_comm _ ((n:ℝ)+1),← integral_const_mul]
    have hLE : ∀ᵐ ω ∂μ.restrict (E n), ((n:ℝ)+1)*Y n ω ≤ Y n ω*V n ω := by
      filter_upwards [(hPosY n).filter_mono ae_restrict_le,
        (hExit n).filter_mono ae_restrict_le, ae_restrict_mem (hE n)] with ω hw hV hIn
      rw [mul_comm _ (Y n ω)]
      exact mul_le_mul_of_nonneg_left (hV hIn) hw
    calc
      _ ≤ ∫ ω in E n, Y n ω*V n ω ∂μ :=
        integral_mono_ae ((hY n).integrableOn.const_mul _) (hI n).integrableOn hLE
      _ ≤ ∫ ω, Y n ω*V n ω ∂μ := by
        apply setIntegral_le_integral (hI n)
        filter_upwards [hPosY n,hPosV n] with ω hY hV
        exact mul_nonneg hY hV
      _ ≤ C := hBound n
  have hC : Tendsto (fun n : ℕ => C/((n:ℝ)+1)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := C)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [mul_zero,div_eq_mul_inv,one_mul] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC ?_ hUpper
  intro n
  exact integral_nonneg_of_ae ((hPosY n).filter_mono ae_restrict_le)

/-- A nonnegative local martingale with normalized stopped densities
is a true martingale when a Lyapunov function bounds the tilted exit
mass at each fixed time. -/
theorem martingale_of_stopped_density_lyapunov
    {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXi : ∀ t, Integrable (X t) μ)
    (hX₀ : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ X t ω)
    (hX : Locally (fun Z => Martingale Z ℱ μ) ℱ X μ)
    (Y V : ι → ℕ → Ω → ℝ) (E : ι → ℕ → Set Ω) (C : ι → ℝ)
    (hYi : ∀ t n, Integrable (Y t n) μ)
    (hY₀ : ∀ t n, ∀ᵐ ω ∂μ, 0 ≤ Y t n ω)
    (hV₀ : ∀ t n, ∀ᵐ ω ∂μ, 0 ≤ V t n ω)
    (hV : ∀ t n, Integrable (fun ω => Y t n ω*V t n ω) μ)
    (hE : ∀ t n, MeasurableSet (E t n))
    (hEq : ∀ t n, ∀ᵐ ω ∂μ, ω ∉ E t n → Y t n ω = X t ω)
    (hExhaust : ∀ t, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ E t n)
    (hMass : ∀ t n, (∫ ω, Y t n ω ∂μ) = 1)
    (hExit : ∀ t n, ∀ᵐ ω ∂μ, ω ∈ E t n → (n : ℝ)+1 ≤ V t n ω)
    (hBound : ∀ t n, (∫ ω, Y t n ω*V t n ω ∂μ) ≤ C t) :
    Martingale X ℱ μ :=
  martingale_of_stopped_density_exit_mass μ ℱ X hXa hXi hX₀ hX Y E
    hYi hE hEq hExhaust hMass fun t =>
      tendsto_stopped_density_exit_mass_of_lyapunov (hYi t) (hY₀ t) (hV₀ t)
        (hV t) (hE t) (hExit t) (hBound t)

end DufetelleMath.Probability

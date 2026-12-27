/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passage from exhaustive stopped martingales to a bounded martingale. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- A common bounded envelope and exhausting stops allow dominated
convergence in the martingale identities on each measurable event. -/
theorem martingale_of_ae_bounded_exhausting_stops
    {Ω ι E : Type*} [MeasurableSpace Ω] [LinearOrder ι] [OrderTop ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)}
    {X : ι → Ω → E} (hXa : StronglyAdapted ℱ X) (C : ℝ)
    (hBound : ∀ᵐ w ∂μ, ∀ t, ‖X t w‖ ≤ C)
    (σ : ℕ → Ω → ι)
    (hExh : ∀ᵐ w ∂μ, ∃ N : ℕ, ∀ n ≥ N, σ n w = ⊤)
    (hStop : ∀ n, Martingale (fun t w => X (min t (σ n w)) w) ℱ μ) :
    Martingale X ℱ μ := by
  have hXi (t : ι) : Integrable (X t) μ :=
    (integrable_const C).mono' ((hXa t).mono (ℱ.le t)).aestronglyMeasurable
      (hBound.mono fun _ h => h t)
  refine ⟨hXa,fun s t hst => ?_⟩
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hXi t)
    (fun _ _ _ => (hXi s).integrableOn) ?_ (hXa s).aestronglyMeasurable
  intro A hA _
  let ν := μ.restrict A
  let Xn (t : ι) (n : ℕ) (w : Ω) := X (min t (σ n w)) w
  have hLim (t : ι) : Tendsto (fun n => ∫ w, Xn t n w ∂ν) atTop (𝓝 (∫ w, X t w ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · intro n
      exact ((hStop n).integrable t).restrict.aestronglyMeasurable
    · exact integrable_const C
    · intro n
      exact ae_restrict_of_ae (hBound.mono fun w h => h (min t (σ n w)))
    · filter_upwards [ae_restrict_of_ae hExh] with w hw
      obtain ⟨N,hN⟩ := hw
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [Xn,hN n hn,min_eq_left le_top]
  have he (n : ℕ) : (∫ w, Xn s n w ∂ν) = ∫ w, Xn t n w ∂ν :=
    (hStop n).setIntegral_eq hst hA
  have hS : Tendsto (fun n => ∫ w, Xn t n w ∂ν) atTop (𝓝 (∫ w, X s w ∂ν)) :=
    (hLim s).congr he
  exact tendsto_nhds_unique hS (hLim t)

end DufetelleMath.Probability

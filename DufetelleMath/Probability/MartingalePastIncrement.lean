import Mathlib.Probability.Martingale.Basic

/-! A martingale increment against an integrable past test. -/

open MeasureTheory Set

namespace DufetelleMath.Probability

/-- A past multiplier has zero pairing with a real martingale increment,
provided their product is integrable. -/
theorem martingale_integrable_past_increment_integral_zero
    {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    {μ : Measure Ω} {ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)}
    [SigmaFiniteFiltration μ ℱ]
    {M : ι → Ω → ℝ} (hM : Martingale M ℱ μ) {s t : ι} (hst : s ≤ t)
    {H : Ω → ℝ} (hH : AEStronglyMeasurable[ℱ s] H μ)
    (hi : Integrable (fun u => H u * (M t u - M s u)) μ) :
    (∫ u, H u * (M t u - M s u) ∂μ) = 0 := by
  have hzero : μ[(M t - M s) | ℱ s] =ᵐ[μ] 0 := by
    refine (condExp_sub (hM.integrable t) (hM.integrable s) _).trans ?_
    filter_upwards [hM.condExp_ae_eq hst, hM.condExp_ae_eq (le_refl s)] with u ht hs
    simp [ht, hs]
  calc
    _ = ∫ u, μ[H * (M t - M s) | ℱ s] u ∂μ := (integral_condExp (ℱ.le s)).symm
    _ = ∫ u, H u * μ[M t - M s | ℱ s] u ∂μ :=
      integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left hH hi
        ((hM.integrable t).sub (hM.integrable s)))
    _ = ∫ _ : Ω, (0 : ℝ) ∂μ :=
      integral_congr_ae (hzero.mono fun u hu => by simp [hu])
    _ = 0 := integral_zero Ω ℝ

/-- The pairing also vanishes on an event known at the earlier time.
A bound on the increment and integrability of the multiplier suffice. -/
theorem martingale_integrable_past_setIncrement_zero
    {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    {μ : Measure Ω} {ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)}
    [SigmaFiniteFiltration μ ℱ]
    {M : ι → Ω → ℝ} (hM : Martingale M ℱ μ) {s t : ι} (hst : s ≤ t)
    {E : Set Ω} (hE : MeasurableSet[ℱ s] E)
    {H : Ω → ℝ} (hH : StronglyMeasurable[ℱ s] H) (hiH : Integrable H μ)
    {K : ℝ} (hb : ∀ᵐ u ∂μ, ‖M t u - M s u‖ ≤ K) :
    (∫ u in E, H u * (M t u - M s u) ∂μ) = 0 := by
  have hEa := ℱ.le s E hE
  have hi := (hiH.indicator hEa).mul_bdd
    ((hM.integrable t).sub (hM.integrable s)).aestronglyMeasurable hb
  have he := martingale_integrable_past_increment_integral_zero hM hst
    (hH.indicator hE).aestronglyMeasurable hi
  have hind (u : Ω) : E.indicator H u * (M t u - M s u) =
      E.indicator (fun x => H x * (M t x - M s x)) u := by
    by_cases hu : u ∈ E <;> simp [hu]
  simpa only [hind, integral_indicator hEa] using he

end DufetelleMath.Probability

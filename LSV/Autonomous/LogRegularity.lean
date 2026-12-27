/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.LogConvergence

/-!
# Logarithmic regularity for the selected planar limit (Lemma 3)
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

variable {φ : ℕ → PlaneTest d} {L : ℝ} {M δ K : ℝ} {p : Cylinder → ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {Z : ScalarRealization A μ}

/-- Sectional description of L^r in time with values in W^{1,r} in log price.
Both representatives are jointly Borel and the exact moment is retained a.e. -/
def LogRegular (T : ℝ) (m : ℝ × ℝ → ℝ) (δ K r : ℝ) : Prop :=
  (∫⁻ t in Icc δ T, ∫⁻ x in Icc (-K) K, ENNReal.ofReal |log (m (t,x))| ^ r) ≠ ⊤ ∧
  ∃ f g : ℝ × ℝ → ℝ, Measurable f ∧ Measurable g ∧
    (∀ᵐ t ∂volume.restrict (Icc δ T),
      AbsolutelyContinuousOnInterval (fun x => f (t,x)) (-K) K ∧
      (fun x => log (m (t,x))) =ᵐ[volume.restrict (Icc (-K) K)] (fun x => f (t,x)) ∧
      (fun x => g (t,x)) =ᵐ[volume.restrict (Ioc (-K) K)] deriv (fun x => f (t,x))) ∧
    (∫⁻ t in Icc δ T, ∫⁻ x in Ioc (-K) K, ENNReal.ofReal |g (t,x)| ^ r) ≠ ⊤

private theorem fatou (ν : Measure ℝ) (J : Set ℝ)
    (F : ℕ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) (hm : ∀ n, Measurable (F n))
    (hf : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict J, Tendsto (fun n => F n (t,x)) atTop (𝓝 (f (t,x))))
    (C : ℝ≥0∞) (hC : ∀ n, (∫⁻ t, (∫⁻ x in J, ENNReal.ofReal |F n (t,x)| ^ r) ∂ν) ≤ C) :
    (∫⁻ t, (∫⁻ x in J, ENNReal.ofReal |f (t,x)| ^ r) ∂ν) ≤ C := by
  let e (x : ℝ) := ENNReal.ofReal |x| ^ r
  have he : Continuous e :=
    ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp continuous_abs)
  let E (n : ℕ) (t : ℝ) := ∫⁻ x in J, e (F n (t,x))
  have hE (n : ℕ) : Measurable (E n) :=
    (he.measurable.comp (hm n)).lintegral_prod_right'
  have hu : liminf (fun n => ∫⁻ t, E n t ∂ν) atTop ≤ C :=
    liminf_le_of_frequently_le' (.of_forall hC)
  refine le_trans ?_ ((lintegral_liminf_le (μ := ν) hE).trans hu)
  apply lintegral_mono_ae
  filter_upwards [hf] with t ht
  have hmap : Measurable (fun x : ℝ => (t,x)) := measurable_const.prodMk measurable_id
  refine le_trans (le_of_eq ?_) (lintegral_liminf_le
    (fun n => he.measurable.comp ((hm n).comp hmap)) (μ := volume.restrict J))
  exact lintegral_congr_ae (ht.mono fun _ hx => ((he.tendsto _).comp hx).liminf_eq.symm)

theorem PlaneSequence.log_regular (S : PlaneSequence P μ Z.Q φ L)
    (hr : B.Allows r) (hδ : 0 < δ) (hK : 0 < K) (hz : Z.StripLower)
    (hM : S.Estimates Z.density M) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (H : DensityLimit P (fun n => S.density Z.density (σ n)) p) (hp : Measurable p) :
    LogRegular d.T (d.denominator p) δ K r := by
  let ν := (volume : Measure ℝ).restrict (Icc δ d.T)
  let J := Icc (-K) K
  let g (w : ℝ × ℝ) := log (d.denominator p w)
  have hg : Measurable g := (d.denom_measurable hp).log
  obtain ⟨j,hj,hlim⟩ := S.lm_limit Z.density B hσ H
  obtain ⟨b,hb,hE⟩ := S.strip_budget hr hδ hK hz hM
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((S.starts.comp hj).eventually (gt_mem_nhds hδ))
  let k := fun n => j (n + N)
  have hk (n : ℕ) : (S.W (k n)).τ ≤ δ := (hN (n+N) (Nat.le_add_left _ _)).le
  choose F hF h using S.lm_primitive B
  have hsub : ν ≤ d.clock := Measure.restrict_mono (Icc_subset_Icc hδ.le le_rfl) le_rfl
  have ht : ∀ᵐ t ∂ν, ∀ n, t ∈ Icc (S.W (k n)).τ d.T ∧ B.PriceTime t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_mono hsub B.price_times] with t ht' h'
    exact fun n => ⟨⟨(hk n).trans ht'.1,ht'.2⟩,h'⟩
  have hconv : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict J, Tendsto (fun n => S.lm (k n) (t,x))
      atTop (𝓝 (g (t,x))) :=
    Filter.Eventually.mono (ae_mono hsub hlim) fun _ ht' => ae_restrict_of_ae
      (ht'.mono fun _ hx => hx.comp (tendsto_add_atTop_nat N))
  have hconv' : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict J, Tendsto (fun n => F (k n) (t,x))
      atTop (𝓝 (g (t,x))) := by
    filter_upwards [ht,hconv] with t ht' hc
    have hh := ae_all_iff.mpr (fun n => (h (k n) t (ht' n).1 (ht' n).2).1)
    filter_upwards [hc,ae_restrict_of_ae hh] with x hx he
    exact hx.congr' (.of_forall he)
  have h₀ := zero_le_one.trans hr.1.le
  constructor
  · apply ne_top_of_le_ne_top hb
    refine fatou (r := r) ν J (fun n => S.lm (k n)) g (fun n => S.lm_meas _) hconv b fun n => ?_
    refine le_trans ?_ (hE _ (hk n))
    apply lintegral_mono
    intro t
    apply lintegral_mono
    intro x
    dsimp only [logEnergy]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h₀]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
  have hab : -K < K := by linarith
  have hpr : ∀ᵐ t ∂ν, ∀ n, ∀ x ∈ J,
      F (k n) (t,x) = F (k n) (t,-K) + ∫ z in -K..x, S.ld D (k n) (t,z) :=
    ht.mono fun t ht' n x _ => (h _ _ (ht' n).1 (ht' n).2).2 _ x
  have hder (n : ℕ) :
      (∫⁻ t, (∫⁻ x in Ioc (-K) K, ENNReal.ofReal |S.ld D (k n) (t,x)| ^ r) ^ (1:ℝ) ∂ν) ≤ b := by
    simp only [ENNReal.rpow_one]
    refine le_trans ?_ (hE _ (hk n))
    apply lintegral_mono
    intro t
    refine le_trans (lintegral_mono_set Ioc_subset_Icc_self) ?_
    apply lintegral_mono
    intro x
    dsimp only [logEnergy]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h₀]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))
  obtain ⟨u,v,hu,hv,he,hi⟩ := DufetelleMath.Analysis.mixed_sobolev_primitive_closure ν hab
    hr.1 zero_lt_one (fun n => S.ld D (k n)) (fun n => F (k n)) g hg
    (fun n => S.ld_meas D _) (fun n => hF _) hpr hconv' b hb hder
  simp only [ENNReal.rpow_one] at hi
  exact ⟨u,v,hu,hv,he,ne_top_of_le_ne_top hb hi⟩

end
end LSV.Interval

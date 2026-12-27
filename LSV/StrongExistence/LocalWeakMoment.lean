/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ConditionalMomentSobolev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Local weak moment identities on the interior of an approximating domain. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

set_option autoImplicit false

namespace LSV

/-- The weak scalar identity against tests supported in an open interval. -/
def HasWeakScalarDerivativeOnInterval (f D : ℝ → ℝ) (l r : ℝ) : Prop :=
  LocallyIntegrableOn f (Ioo l r) volume ∧ LocallyIntegrableOn D (Ioo l r) volume ∧
  ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo l r →
    (∫ x, D x * φ x) = -(∫ x, f x * deriv (φ : ℝ → ℝ) x)

private theorem integrable_mul_cutoff
    {f θ : ℝ → ℝ} {U : Set ℝ} (hf : LocallyIntegrableOn f U volume)
    (hθ : Continuous θ) (hK : HasCompactSupport θ) (hsub : tsupport θ ⊆ U) :
    Integrable (fun x => θ x * f x) volume := by
  let K := tsupport θ
  have hi := hf.integrableOn_compact_subset hsub hK
  obtain ⟨C, hC⟩ := (hK.image hθ).isBounded.exists_norm_le
  have hI : IntegrableOn (fun x => θ x * f x) K volume := by
    refine (hi.const_mul C).mono (hθ.measurable.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC _ ⟨x,hx,rfl⟩).trans (le_abs_self C)) (norm_nonneg _)
  have he : K.indicator (fun x => θ x * f x) = fun x => θ x * f x := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  rw [← he]
  exact hI.integrable_indicator hK.measurableSet

/-- An interior cutoff turns the local weak identity into a global weak
identity for the cut-off moment, including the derivative of the cutoff. -/
theorem HasWeakScalarDerivativeOnInterval.cutoff
    {f D : ℝ → ℝ} {l r : ℝ} (h : HasWeakScalarDerivativeOnInterval f D l r)
    (θ : scalarCompactTests) (hθ : tsupport (θ : ℝ → ℝ) ⊆ Ioo l r) :
    HasWeakScalarDerivative (fun x => θ x * f x)
      (fun x => θ x * D x + deriv (θ : ℝ → ℝ) x * f x) := by
  have hθc := θ.property.1.continuous
  have hdc := θ.property.1.continuous_deriv (by simp)
  have hds := tsupport_deriv_subset.trans hθ
  have hfθ := integrable_mul_cutoff h.1 hθc θ.property.2 hθ
  have hDθ := integrable_mul_cutoff h.2.1 hθc θ.property.2 hθ
  have hfd := integrable_mul_cutoff h.1 hdc θ.property.2.deriv hds
  refine ⟨hfθ.locallyIntegrable, (hDθ.add hfd).locallyIntegrable, fun φ => ?_⟩
  let ψ : scalarCompactTests := ⟨fun x => θ x * φ x, θ.property.1.mul φ.property.1, θ.property.2.mul_right⟩
  have htest := h.2.2 ψ (tsupport_mul_subset_left.trans hθ)
  have hd (x : ℝ) : deriv (ψ : ℝ → ℝ) x = deriv (θ : ℝ → ℝ) x * φ x + θ x * deriv (φ : ℝ → ℝ) x := by
    exact (((θ.property.1.differentiable (by simp) x).hasDerivAt).mul
      ((φ.property.1.differentiable (by simp) x).hasDerivAt)).deriv
  have h₁ := hDθ.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    φ.property.1.continuous φ.property.2
  have h₂ := hfd.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    φ.property.1.continuous φ.property.2
  have h₃ := hfθ.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    (φ.property.1.continuous_deriv (by simp)) φ.property.2.deriv
  have h₁' : Integrable (fun x => (θ x * D x) * φ x) := by simpa only [smul_eq_mul, mul_comm _ (φ _)] using h₁
  have h₂' : Integrable (fun x => (deriv (θ : ℝ → ℝ) x * f x) * φ x) := by
    simpa only [smul_eq_mul, mul_comm _ (φ _)] using h₂
  have h₃' : Integrable (fun x => θ x * f x * deriv (φ : ℝ → ℝ) x) := by
    simpa only [smul_eq_mul, mul_comm _ (deriv (φ : ℝ → ℝ) _)] using h₃
  have hL : (∫ x, D x * ψ x) = ∫ x, θ x * D x * φ x := by
    apply integral_congr_ae; exact ae_of_all _ (fun x => by change D x * (θ x * φ x) = _; ring)
  have hR : (∫ x, f x * deriv (ψ : ℝ → ℝ) x) =
      (∫ x, deriv (θ : ℝ → ℝ) x * f x * φ x) + (∫ x, θ x * f x * deriv (φ : ℝ → ℝ) x) := by
    rw [← integral_add h₂' h₃']
    apply integral_congr_ae; exact ae_of_all _ (fun x => by
      change f x * deriv (ψ : ℝ → ℝ) x = _
      rw [hd x]
      dsimp only [Pi.add_apply]
      ring)
  rw [hL, hR] at htest
  simp_rw [add_mul]
  rw [integral_add h₁' h₂']
  linarith only [htest]

private theorem exists_moment_cutoff {a b l r : ℝ} (hab : a < b) (hla : l < a) (hbr : b < r) :
    ∃ θ : scalarCompactTests, (∀ x, 0 ≤ θ x) ∧ tsupport (θ : ℝ → ℝ) ⊆ Ioo l r ∧
      ∀ x ∈ Icc a b, θ x = 1 ∧ deriv (θ : ℝ → ℝ) x = 0 := by
  let c := (a + b) / 2
  let s := (b - a) / 2
  let e := min (a - l) (r - b)
  have he : 0 < e := lt_min (sub_pos.mpr hla) (sub_pos.mpr hbr)
  have hs : 0 < s := by dsimp [s]; linarith
  let bump : ContDiffBump c :=
    { rIn := s + e / 3, rOut := s + 2 * e / 3
      rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  let θ : scalarCompactTests := ⟨bump,bump.contDiff,bump.hasCompactSupport⟩
  refine ⟨θ, fun x => bump.nonneg, ?_, ?_⟩
  · intro x hx
    change x ∈ tsupport (bump : ℝ → ℝ) at hx
    rw [bump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -(s + 2 * e / 3) ≤ x - c ∧ x - c ≤ s + 2 * e / 3 at hx
    have h₁ : e ≤ a - l := min_le_left _ _
    have h₂ : e ≤ r - b := min_le_right _ _
    dsimp [s, c] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    have hx' : x ∈ Metric.ball c bump.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      change -(s + e / 3) < x - c ∧ x - c < s + e / 3
      dsimp [s,c]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h := bump.eventuallyEq_one_of_mem_ball hx'
    change (θ : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 1 at h
    exact ⟨h.eq_of_nhds, h.deriv_eq.trans (deriv_const _ _)⟩

/-- The fibre estimates imply (15.10) on each compact interval inside the
approximation domains. The weak identity is tested only on their interior. -/
theorem conditional_moment_sobolev_of_local_fibre_bounds
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    {l a b r β : ℝ} (hla : l < a) (hab : a < b) (hbr : b < r) (hβ : 1 < β)
    (M m n : ℕ → E × ℝ → ℝ) (Mlim : E × ℝ → ℝ)
    (hM : ∀ j, Measurable (M j)) (hm : ∀ j, Measurable (m j)) (hn : ∀ j, Measurable (n j))
    (hMlim : Measurable Mlim)
    (hweak : ∀ᵐ t ∂ν, ∀ j, HasWeakScalarDerivativeOnInterval (fun x => M j (t,x))
      (fun x => M j (t,x) * (m j (t,x) + n j (t,x))) l r)
    (hpos : ∀ᵐ t ∂ν, ∀ j, ∀ᵐ x ∂volume.restrict (Icc a b), 0 < M j (t,x))
    (hposlim : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc a b), 0 < Mlim (t,x))
    (hlim : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc a b),
      Tendsto (fun j => M j (t,x)) atTop (𝓝 (Mlim (t,x))))
    (q D N P : ℕ → E × ℝ → ℝ≥0∞)
    (hq : ∀ j, Measurable (q j)) (hD : ∀ j, Measurable (D j))
    (hN : ∀ j, Measurable (N j)) (hP : ∀ j, Measurable (P j))
    (c CD CN CP : ℝ≥0∞) (hc₀ : c ≠ 0) (hcfin : c ≠ ⊤)
    (hCD : CD ≠ ⊤) (hCN : CN ≠ ⊤) (hCP : CP ≠ ⊤)
    (hc : ∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Ioc a b), c ≤ q j (t,x)) :
    let μ := volume.restrict (Ioc a b)
    let Q := fun j t => μ.withDensity (fun x => q j (t,x))
    (∀ j, ∀ᵐ t ∂ν, Q j t Set.univ ≤ 1) →
    (∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂Q j t,
      ENNReal.ofReal |m j (t,x) / Real.sqrt (M j (t,x))| ≤
        D j (t,x) ^ (1 / 2 : ℝ) * N j (t,x) ^ (1 / 2 : ℝ)) →
    (∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂Q j t,
      (ENNReal.ofReal |n j (t,x) / Real.sqrt (M j (t,x))|)^2 ≤ P j (t,x)) →
    (∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂Q j t,
      (ENNReal.ofReal |(Real.sqrt (M j (t,x)))⁻¹|)^2 ≤ N j (t,x)) →
    (∀ j, (∫⁻ t, (∫⁻ x, D j (t,x) ∂Q j t) ∂ν) ≤ CD) →
    (∀ j, ∀ᵐ t ∂ν, (∫⁻ x, N j (t,x)^β ∂Q j t) ≤ CN) →
    (∀ j, (∫⁻ t, (∫⁻ x, P j (t,x) ∂Q j t) ∂ν) ≤ CP) →
    let s := 2 * β / (1 + β)
    ∃ F G : E × ℝ → ℝ, Measurable F ∧ Measurable G ∧
      (∀ᵐ t ∂ν, AbsolutelyContinuousOnInterval (fun x => F (t,x)) a b ∧
        (fun x => (Real.sqrt (Mlim (t,x)))⁻¹) =ᵐ[volume.restrict (Icc a b)] (fun x => F (t,x)) ∧
        (fun x => G (t,x)) =ᵐ[μ] deriv (fun x => F (t,x))) ∧
      (∀ᵐ t ∂ν, (∫⁻ x, ENNReal.ofReal |F (t,x)| ^ s ∂μ) ≤ c⁻¹ * (1 + CN)) ∧
      (∫⁻ t, (∫⁻ x, ENNReal.ofReal |G (t,x)| ^ s ∂μ) ^ (2 / s) ∂ν) < ⊤ := by
  intro μ Q hmass hmD hnP hFamp hCDt hCNt hCPt s
  obtain ⟨θ, hθ₀, hθsup, hθJ⟩ := exists_moment_cutoff hab hla hbr
  let M' := fun j (w : E × ℝ) => θ w.2 * M j w
  let m' := fun j (w : E × ℝ) => m j w + deriv (θ : ℝ → ℝ) w.2 / θ w.2
  have hθm := θ.property.1.continuous.measurable
  have hθd := (θ.property.1.continuous_deriv (by simp)).measurable
  have hM' (j : ℕ) : Measurable (M' j) := (hθm.comp measurable_snd).mul (hM j)
  have hm' (j : ℕ) : Measurable (m' j) := (hm j).add
    ((hθd.comp measurable_snd).div (hθm.comp measurable_snd))
  have he (j : ℕ) (t : E) {x : ℝ} (hx : x ∈ Icc a b) :
      M' j (t,x) = M j (t,x) ∧ m' j (t,x) = m j (t,x) := by
    obtain ⟨hθx, hdx⟩ := hθJ x hx
    dsimp [M',m']
    rw [hθx, hdx, one_mul, zero_div, add_zero]
    exact ⟨rfl,rfl⟩
  have hweak' : ∀ᵐ t ∂ν, ∀ j, HasWeakScalarDerivative (fun x => M' j (t,x))
      (fun x => M' j (t,x) * (m' j (t,x) + n j (t,x))) := by
    filter_upwards [hweak] with t ht j
    apply scalar_weak_derivative_congr _ _ _ ((ht j).cutoff θ hθsup)
    apply ae_of_all
    intro x
    change θ x * (M j (t,x) * (m j (t,x) + n j (t,x))) +
      deriv (θ : ℝ → ℝ) x * M j (t,x) =
        (θ x * M j (t,x)) * ((m j (t,x) + deriv (θ : ℝ → ℝ) x / θ x) + n j (t,x))
    by_cases h : θ x = 0
    · have hmin : IsLocalMin (θ : ℝ → ℝ) x := Eventually.of_forall (fun y => by rw [h]; exact hθ₀ y)
      rw [h, hmin.deriv_eq_zero]
      simp
    · field_simp [h]
      <;> ring
  have hpos' : ∀ᵐ t ∂ν, ∀ j, ∀ᵐ x ∂volume.restrict (Icc a b), 0 < M' j (t,x) := by
    filter_upwards [hpos] with t ht j
    filter_upwards [ht j, ae_restrict_mem measurableSet_Icc] with x hx hxJ
    exact (he j t hxJ).1.symm ▸ hx
  have hlim' : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc a b),
      Tendsto (fun j => M' j (t,x)) atTop (𝓝 (Mlim (t,x))) := by
    filter_upwards [hlim] with t ht
    filter_upwards [ht, ae_restrict_mem measurableSet_Icc] with x hx hxJ
    exact hx.congr' (Eventually.of_forall (fun j => (he j t hxJ).1.symm))
  have hQ (j : ℕ) (t : E) : ∀ᵐ x ∂Q j t, x ∈ Icc a b :=
    (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono (fun _ hx => Ioc_subset_Icc_self hx))
  apply conditional_moment_sobolev_of_fibre_bounds ν hab hβ M' m' n Mlim hM' hm' hn hMlim
    hweak' hpos' hposlim hlim' q D N P hq hD hN hP c CD CN CP hc₀ hcfin hCD hCN hCP hc hmass
    _ _ _ hCDt hCNt hCPt
  · intro j
    filter_upwards [hmD j] with t ht
    filter_upwards [ht, hQ j t] with x hx hxJ
    obtain ⟨hM, hm⟩ := he j t hxJ
    rw [hM, hm]
    exact hx
  · intro j
    filter_upwards [hnP j] with t ht
    filter_upwards [ht, hQ j t] with x hx hxJ
    rw [(he j t hxJ).1]
    exact hx
  · intro j
    filter_upwards [hFamp j] with t ht
    filter_upwards [ht, hQ j t] with x hx hxJ
    rw [(he j t hxJ).1]
    exact hx

end LSV

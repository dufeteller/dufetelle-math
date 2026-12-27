/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakDerivativeSections
import Foundations.Analysis.InverseSquareRootSections
import Foundations.Analysis.MixedSobolevPrimitiveClosure
import Foundations.MeasureTheory.ParametricPrimitive
import LSV.ConditionalMomentWeakDerivative

/-! Reconstruction and inverse-square-root chain rule for actual weak
conditional-moment sections. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

namespace LSV

/-- Convert the weak derivative already used by the conditional moment
to the absolutely continuous representative. -/
theorem HasWeakScalarDerivative.has_ac_representative
    {f D : ℝ → ℝ} (h : HasWeakScalarDerivative f D) :
    ∃ c : ℝ, let F := fun x => c + ∫ y in 0..x, D y
      f =ᵐ[volume] F ∧ (∀ a b, AbsolutelyContinuousOnInterval F a b) ∧
        ∀ᵐ x ∂volume, deriv F x = D x := by
  apply weak_derivative_has_ac_representative f D h.1 h.2.1
  exact fun β hs hc => h.2.2 ⟨β, hs, hc⟩

/-- Choose the spatial primitive and its integration constant measurably in
the parameter. The representative and derivative agree on almost every
spatial point of each section on which the weak identity holds. -/
theorem exists_measurable_weak_moment_representative
    {E : Type*} [MeasurableSpace E] (f D : E × ℝ → ℝ)
    (hf : Measurable f) (hD : Measurable D) :
    ∃ F : E × ℝ → ℝ, Measurable F ∧ ∀ t, HasWeakScalarDerivative (fun x => f (t, x))
      (fun x => D (t, x)) →
      (fun x => f (t, x)) =ᵐ[volume] (fun x => F (t, x)) ∧
        (∀ a b, AbsolutelyContinuousOnInterval (fun x => F (t, x)) a b) ∧
        ∀ᵐ x ∂volume, deriv (fun y => F (t, y)) x = D (t, x) := by
  let P := fun (w : E × ℝ) => ∫ y in 0..w.2, D (w.1, y)
  have hP : Measurable P := measurable_parametric_primitive 0 D hD
  let c := fun t => ∫ y in Ioc (0 : ℝ) 1, (f (t, y) - P (t, y))
  have hc : Measurable c := (hf.sub hP).stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨fun w => c w.1 + P w, (hc.comp measurable_fst).add hP, fun t ht => ?_⟩
  obtain ⟨k, hk, hka, hkd⟩ := ht.has_ac_representative
  have hkt : c t = k := by
    have hEq : (fun y => f (t, y) - P (t, y)) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun _ => k := by
      refine (ae_restrict_of_ae hk).mono fun y hy => ?_
      change f (t, y) = k + P (t, y) at hy
      change f (t, y) - P (t, y) = k
      rw [hy, add_sub_cancel_right]
    dsimp only [c]
    rw [integral_congr_ae hEq]
    simp
  simpa only [hkt, P] using And.intro hk (And.intro hka hkd)

private theorem inverse_sqrt_of_ac_moment_representative
    {f D m : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hrep : f =ᵐ[volume] m)
    (hfac : AbsolutelyContinuousOnInterval m a b) (hd : ∀ᵐ x ∂volume, deriv m x = D x)
    (hpos : ∀ᵐ x ∂volume.restrict (Icc a b), 0 < f x)
    (hbudget : IntegrableOn (fun x => -D x / (2 * (Real.sqrt (f x))^3)) (Icc a b)) :
    let F := fun x => (Real.sqrt (m x))⁻¹
    AbsolutelyContinuousOnInterval F a b ∧
      (∀ᵐ x ∂volume.restrict (Icc a b), (Real.sqrt (f x))⁻¹ = F x) ∧
      ∀ᵐ x ∂volume.restrict (Icc a b),
        deriv F x = -D x / (2 * (Real.sqrt (f x))^3) := by
  intro F
  have hmpos : ∀ᵐ x ∂volume.restrict (Icc a b), 0 < m x := by
    filter_upwards [hpos, ae_restrict_of_ae hrep] with x hp hx
    change f x = m x at hx
    exact hx ▸ hp
  have hcont : ContinuousOn m (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hfac.continuousOn
  have heq : m =ᵐ[volume.restrict (Icc a b)] fun x => max (m x) 0 :=
    hmpos.mono (fun _ hx => (max_eq_left hx.le).symm)
  have hn : ∀ x ∈ uIcc a b, 0 ≤ m x := by
    have hmax : ContinuousOn (fun x => max (m x) 0) (Icc a b) :=
      (continuous_id.max continuous_const).comp_continuousOn hcont
    have hh := Measure.eqOn_Icc_of_ae_eq volume hab.ne heq hcont hmax
    intro x hx
    have hx' : x ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using hx
    have he := hh hx'
    rw [he]
    exact le_max_right _ _
  have hE : IntegrableOn (fun x => -deriv m x / (2 * (Real.sqrt (m x))^3)) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    apply hbudget.congr
    filter_upwards [ae_restrict_of_ae hrep, ae_restrict_of_ae hd] with x hx hd'
    change f x = m x at hx
    change deriv m x = D x at hd'
    rw [hx, hd']
  have hmpos' : ∀ᵐ x ∂volume.restrict (uIcc a b), 0 < m x := by
    simpa only [uIcc_of_le hab.le] using hmpos
  obtain ⟨-, hFac, hFd⟩ := inverse_sqrt_absolutelyContinuous_section hab hfac hn hmpos' hE
  refine ⟨hFac, (ae_restrict_of_ae hrep).mono (fun x hx => by
    change (Real.sqrt (f x))⁻¹ = (Real.sqrt (m x))⁻¹
    rw [show f x = m x from hx]), ?_⟩
  rw [uIcc_of_le hab.le] at hFd
  filter_upwards [hFd, ae_restrict_of_ae hrep, ae_restrict_of_ae hd] with x hw hx hd'
  change f x = m x at hx
  change deriv m x = D x at hd'
  rw [hx, ← hd']
  exact hw

/-- On a compact price interval, a positive weak moment with the weighted
derivative budget admits the inverse-square-root representative needed
for the price comparison. -/
theorem HasWeakScalarDerivative.inverse_sqrt_section
    {f D : ℝ → ℝ} {a b : ℝ} (hab : a < b) (h : HasWeakScalarDerivative f D)
    (hpos : ∀ᵐ x ∂volume.restrict (Icc a b), 0 < f x)
    (hbudget : IntegrableOn (fun x => -D x / (2 * (Real.sqrt (f x))^3)) (Icc a b)) :
    ∃ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F a b ∧
      (∀ᵐ x ∂volume.restrict (Icc a b), (Real.sqrt (f x))⁻¹ = F x) ∧
      ∀ᵐ x ∂volume.restrict (Icc a b),
        deriv F x = -D x / (2 * (Real.sqrt (f x))^3) := by
  obtain ⟨c, hrep, hfac, hd⟩ := h.has_ac_representative
  exact ⟨_, inverse_sqrt_of_ac_moment_representative hab hrep (hfac a b) hd hpos hbudget⟩

/-- A single nonnegative measurable inverse-root representative works on
all sections and compact intervals where the weak identities and their
weighted budgets hold. -/
theorem exists_measurable_inverse_sqrt_moment_representative
    {E : Type*} [MeasurableSpace E] (f D : E × ℝ → ℝ)
    (hf : Measurable f) (hD : Measurable D) :
    ∃ F : E × ℝ → ℝ, Measurable F ∧ (∀ w, 0 ≤ F w) ∧
      ∀ t, HasWeakScalarDerivative (fun x => f (t, x)) (fun x => D (t, x)) →
      ∀ a b, a < b → (∀ᵐ x ∂volume.restrict (Icc a b), 0 < f (t, x)) →
      IntegrableOn (fun x => -D (t, x) / (2 * (Real.sqrt (f (t, x)))^3)) (Icc a b) →
      AbsolutelyContinuousOnInterval (fun x => F (t, x)) a b ∧
      (∀ᵐ x ∂volume.restrict (Icc a b), (Real.sqrt (f (t, x)))⁻¹ = F (t, x)) ∧
      ∀ᵐ x ∂volume.restrict (Icc a b),
        deriv (fun y => F (t, y)) x = -D (t, x) / (2 * (Real.sqrt (f (t, x)))^3) := by
  obtain ⟨m, hm, hs⟩ := exists_measurable_weak_moment_representative f D hf hD
  refine ⟨fun w => (Real.sqrt (m w))⁻¹, hm.sqrt.inv, fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _), ?_⟩
  intro t ht a b hab hpos hbudget
  obtain ⟨hrep, hfac, hder⟩ := hs t ht
  exact inverse_sqrt_of_ac_moment_representative hab hrep (hfac a b) hder hpos hbudget

/-- The weak moment identities and the weighted gradient budget of the
inverse roots pass to the almost-everywhere limit of the original moments.
The limit has one measurable representative and derivative on the
space-time cylinder. -/
theorem mixed_inverse_root_closure_of_weak_moments
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    {a b p : ℝ} (hab : a < b) (hp : 1 < p)
    (M D : ℕ → E × ℝ → ℝ) (Mlim : E × ℝ → ℝ)
    (hM : ∀ n, Measurable (M n)) (hD : ∀ n, Measurable (D n)) (hMlim : Measurable Mlim)
    (hweak : ∀ᵐ t ∂ν, ∀ n, HasWeakScalarDerivative (fun x => M n (t,x)) (fun x => D n (t,x)))
    (hpos : ∀ᵐ t ∂ν, ∀ n, ∀ᵐ x ∂volume.restrict (Icc a b), 0 < M n (t,x))
    (hposlim : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc a b), 0 < Mlim (t,x))
    (hlim : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc a b),
      Tendsto (fun n => M n (t,x)) atTop (𝓝 (Mlim (t,x)))) :
    let K := fun n w => -D n w / (2 * (Real.sqrt (M n w))^3)
    ∀ C : ℝ≥0∞, C ≠ ∞ →
      (∀ n, (∫⁻ t, (∫⁻ x in Ioc a b, ENNReal.ofReal |K n (t,x)| ^ p) ^ (2 / p) ∂ν) ≤ C) →
    ∃ F G : E × ℝ → ℝ, Measurable F ∧ Measurable G ∧
      (∀ᵐ t ∂ν, AbsolutelyContinuousOnInterval (fun x => F (t,x)) a b ∧
        (fun x => (Real.sqrt (Mlim (t,x)))⁻¹) =ᵐ[volume.restrict (Icc a b)] (fun x => F (t,x)) ∧
        (fun x => G (t,x)) =ᵐ[volume.restrict (Ioc a b)] deriv (fun x => F (t,x))) ∧
      (∫⁻ t, (∫⁻ x in Ioc a b, ENNReal.ofReal |G (t,x)| ^ p) ^ (2 / p) ∂ν) ≤ C := by
  classical
  intro K C hCfin hC
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hr : 0 < 2 / p := div_pos (by norm_num) hp₀
  have hK (n : ℕ) : Measurable (K n) := (hD n).neg.div (measurable_const.mul (((hM n).sqrt).pow_const 3))
  have hKi : ∀ᵐ t ∂ν, ∀ n, IntegrableOn (fun x => K n (t,x)) (Icc a b) := by
    apply ae_all_iff.2
    intro n
    let e := fun t => ∫⁻ x in Ioc a b, ENNReal.ofReal |K n (t,x)| ^ p
    have hem : Measurable e := (((continuous_abs.measurable.comp (hK n)).ennreal_ofReal).pow_const p).lintegral_prod_right'
    filter_upwards [ae_lt_top (hem.pow_const (2 / p)) (ne_top_of_le_ne_top hCfin (hC n))] with t ht
    have hfin : e t < ∞ := by
      by_contra! htop
      have he := top_le_iff.mp htop
      change e t ^ (2 / p) < ∞ at ht
      rw [he, ENNReal.top_rpow_of_pos hr] at ht
      exact (lt_irrefl ∞ ht)
    have hm : AEStronglyMeasurable (fun x => K n (t,x)) (volume.restrict (Ioc a b)) :=
      ((hK n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hLp : MemLp (fun x => K n (t,x)) (ENNReal.ofReal p) (volume.restrict (Ioc a b)) := by
      rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ENNReal.ofReal_pos.mpr hp₀).ne'
        ENNReal.ofReal_ne_top hm]
      simpa only [ENNReal.toReal_ofReal hp₀.le, Real.enorm_eq_ofReal_abs] using hfin
    have hi := hLp.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)
    change Integrable (fun x => K n (t,x)) (volume.restrict (Icc a b))
    rwa [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume))] at hi
  choose F hFm hFpos hFsec using
    (fun n => exists_measurable_inverse_sqrt_moment_representative (M n) (D n) (hM n) (hD n))
  have hsec : ∀ᵐ t ∂ν, ∀ n, AbsolutelyContinuousOnInterval (fun x => F n (t,x)) a b ∧
      (fun x => (Real.sqrt (M n (t,x)))⁻¹) =ᵐ[volume.restrict (Icc a b)] (fun x => F n (t,x)) ∧
      ∀ᵐ x ∂volume.restrict (Icc a b), deriv (fun y => F n (t,y)) x = K n (t,x) := by
    filter_upwards [hweak, hpos, hKi] with t hw hp hKi n
    exact hFsec n t (hw n) a b hab (hp n) (hKi n)
  have hPrim : ∀ᵐ t ∂ν, ∀ n, ∀ x ∈ Icc a b, F n (t,x) = F n (t,a) + ∫ z in a..x, K n (t,z) := by
    filter_upwards [hsec] with t hsec n x hx
    obtain ⟨hAC, -, hd⟩ := hsec n
    have hAx : AbsolutelyContinuousOnInterval (fun y => F n (t,y)) a x := by
      apply hAC.mono
      rw [uIcc_of_le hx.1, uIcc_of_le hab.le]
      exact Icc_subset_Icc le_rfl hx.2
    have hft := hAx.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hx.1] at hft ⊢
    have he := integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (show Ioc a x ⊆ Icc a b from (Ioc_subset_Ioc le_rfl hx.2).trans Ioc_subset_Icc_self) hd)
    rw [he] at hft
    linarith only [hft]
  have hFlim : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc a b),
      Tendsto (fun n => F n (t,x)) atTop (𝓝 (Real.sqrt (Mlim (t,x)))⁻¹) := by
    filter_upwards [hlim, hposlim, hsec] with t hlim hposlim hsec
    filter_upwards [hlim, hposlim, ae_all_iff.2 (fun n => (hsec n).2.1)] with x hm hp he
    have hc : ContinuousAt (fun m : ℝ => (Real.sqrt m)⁻¹) (Mlim (t,x)) :=
      Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr hp).ne'
    exact (hc.tendsto.comp hm).congr' (Eventually.of_forall he)
  exact DufetelleMath.Analysis.mixed_sobolev_primitive_closure ν hab hp hr K F (fun w => (Real.sqrt (Mlim w))⁻¹)
    hMlim.sqrt.inv hK hFm hPrim hFlim C hCfin hC

end LSV

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PlanarOneSidedUniqueness
import LSV.StrongExistence.FactorFirstPricePrefactor
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Compact coefficient estimates for the price-first equation (15.1). -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace LSV

/-- Uniform compact spatial bounds and a Lipschitz bound, with constants
independent of time. -/
def UniformSpatialCoefficient (T : ℝ) (g : ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      ∀ t ∈ Icc 0 T,
        (∀ z, ‖z‖ ≤ R → |g (t,z)| ≤ B) ∧
        ∀ z z', ‖z‖ ≤ R → ‖z'‖ ≤ R → |g (t,z)-g (t,z')| ≤ C*‖z-z'‖

/-- Local positive lower bounds uniform in time. -/
def UniformSpatialPositive (T : ℝ) (g : ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc 0 T, ∀ z, ‖z‖ ≤ R → m ≤ g (t,z)

/-- The bounds and the time-dependent Lipschitz modulus in (15.3). -/
def LocalLogMomentLipschitz (T : ℝ) (M : ℝ × ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ (m B : ℝ) (k : ℝ → ℝ), 0 < m ∧ MemLp k 2 (volume.restrict (Ioc 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ k t ∧
        (∀ x ∈ Icc (-R) R, M (t,x) ∈ Icc m B) ∧
        ∀ x ∈ Icc (-R) R, ∀ x' ∈ Icc (-R) R,
          |Real.log (M (t,x))-Real.log (M (t,x'))| ≤ k t*|x-x'|

/-- Boundedness and the one-sided drift estimate (15.2) on every factor interval. -/
def LocalOneSidedFactorDrift (T : ℝ) (b : ℝ × ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ (B : ℝ) (ell : ℝ → ℝ), 0 ≤ B ∧ IntegrableOn ell (Ioc 0 T) ∧
      (∀ t ∈ Icc 0 T, ∀ y ∈ Icc (-R) R, |b (t,y)| ≤ B) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ ell t ∧
        ∀ y ∈ Icc (-R) R, ∀ y' ∈ Icc (-R) R,
          (y-y')*(b (t,y)-b (t,y')) ≤ ell t*(y-y')^2

/-- The variance with the specified conditional moment in (15.1). -/
def fixedMomentVariance (a M : ℝ × ℝ → ℝ) (v : ℝ × (ℝ × ℝ) → ℝ)
    (z : ℝ × (ℝ × ℝ)) : ℝ :=
  a (z.1,z.2.1)*v z/M (z.1,z.2.1)

/-- The price row of (15.1). -/
def fixedMomentLogPrice (a M : ℝ × ℝ → ℝ) (v : ℝ × (ℝ × ℝ) → ℝ)
    (ha : Measurable a) (hM : Measurable M) (hv : Measurable v) : TwoDriverScalarCoefficients where
  drift := fun z => -fixedMomentVariance a M v z/2
  diffusion₁ := Real.sqrt ∘ fixedMomentVariance a M v
  diffusion₂ := fun _ => 0
  drift_measurable := by unfold fixedMomentVariance; fun_prop
  diffusion₁_measurable := by unfold fixedMomentVariance; fun_prop
  diffusion₂_measurable := measurable_const

/-- The factor row of (15.1) after rotation to the price-first Brownian pair. -/
def fixedMomentFactor (b η : ℝ × ℝ → ℝ) (ρ : ℝ × (ℝ × ℝ) → ℝ)
    (hb : Measurable b) (hη : Measurable η) (hρ : Measurable ρ) : TwoDriverScalarCoefficients where
  drift := fun z => b (z.1,z.2.2)
  diffusion₁ := fun z => η (z.1,z.2.2)*ρ z
  diffusion₂ := fun z => η (z.1,z.2.2)*Real.sqrt (1-(ρ z)^2)
  drift_measurable := by fun_prop
  diffusion₁_measurable := by fun_prop
  diffusion₂_measurable := by fun_prop

private def bookPriceRow (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  let v := z.1*z.2.1*Real.exp (-z.2.2)
  (-v/2,Real.sqrt v)

private theorem bookPriceRow_compact {a₀ a₁ v₀ v₁ k₀ k₁ : ℝ}
    (ha : 0 < a₀) (hv : 0 < v₀) :
    let S := Icc a₀ a₁ ×ˢ (Icc v₀ v₁ ×ˢ Icc k₀ k₁)
    ∃ (B : ℝ) (C : ℝ≥0), 0 ≤ B ∧ (∀ z ∈ S, ‖bookPriceRow z‖ ≤ B) ∧
      LipschitzOnWith C bookPriceRow S := by
  intro S
  have hc : ContDiffOn ℝ 1 bookPriceRow S := by
    intro z hz
    have hu : ContDiffAt ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
        z.1*z.2.1*Real.exp (-z.2.2)) z := by fun_prop
    have hp : 0 < z.1*z.2.1*Real.exp (-z.2.2) :=
      mul_pos (mul_pos (ha.trans_le hz.1.1) (hv.trans_le hz.2.1.1)) (Real.exp_pos _)
    exact ((hu.neg.div_const 2).prodMk (hu.sqrt hp.ne')).contDiffWithinAt
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc' : Convex ℝ S := (convex_Icc ..).prod ((convex_Icc ..).prod (convex_Icc ..))
  obtain ⟨C,hC⟩ := hc.exists_lipschitzOnWith (by norm_num) hc' hs
  obtain ⟨B,hB⟩ := (hs.image_of_continuousOn hc.continuousOn).isBounded.exists_norm_le
  exact ⟨max B 0,C,le_max_right ..,fun z hz => (hB _ ⟨z,hz,rfl⟩).trans (le_max_left ..),hC⟩

private def bookFactorRow (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1*z.2,z.1*Real.sqrt (1-z.2^2))

private theorem bookFactorRow_compact {B r : ℝ} (hr : r < 1) :
    let S := Icc (-B) B ×ˢ Icc (-r) r
    ∃ (A : ℝ) (C : ℝ≥0), 0 ≤ A ∧ (∀ z ∈ S, ‖bookFactorRow z‖ ≤ A) ∧
      LipschitzOnWith C bookFactorRow S := by
  intro S
  have hc : ContDiffOn ℝ 1 bookFactorRow S := by
    intro z hz
    have h₁ : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => z.1*z.2) z := by fun_prop
    have h₂ : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => 1-z.2^2) z := by fun_prop
    have hlt : |z.2| < 1 := (abs_le.mpr hz.2).trans_lt hr
    have hp : 0 < 1-z.2^2 := by nlinarith only [abs_nonneg z.2, hlt, sq_abs z.2]
    exact (h₁.prodMk (contDiffAt_fst.mul (h₂.sqrt hp.ne'))).contDiffWithinAt
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hc.exists_lipschitzOnWith (by norm_num) ((convex_Icc ..).prod (convex_Icc ..)) hs
  obtain ⟨A,hA⟩ := (hs.image_of_continuousOn hc.continuousOn).isBounded.exists_norm_le
  exact ⟨max A 0,C,le_max_right ..,fun z hz => (hA _ ⟨z,hz,rfl⟩).trans (le_max_left ..),hC⟩

set_option maxHeartbeats 5500000 in
/-- The assumptions (15.2) and (15.3) imply the local comparison bounds
for the coefficients (15.1), with a square-integrable Lipschitz rate. -/
theorem fixedMoment_local_one_sided_bounds {T : ℝ}
    (a M b η : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (ha : Measurable a) (hM : Measurable M) (hb : Measurable b) (hη : Measurable η)
    (hv : Measurable v) (hρ : Measurable ρ)
    (hA : UniformSpatialCoefficient T (fun z => a (z.1,z.2.1)))
    (hV : UniformSpatialCoefficient T v)
    (hEta : UniformSpatialCoefficient T (fun z => η (z.1,z.2.2)))
    (hCorr : UniformSpatialCoefficient T ρ)
    (ha₀ : UniformSpatialPositive T (fun z => a (z.1,z.2.1)))
    (hv₀ : UniformSpatialPositive T v)
    (hlog : LocalLogMomentLipschitz T M)
    (hone : LocalOneSidedFactorDrift T b)
    {r : ℝ} (hr : r < 1) (hgap : ∀ t ∈ Icc 0 T, ∀ z, |ρ (t,z)| ≤ r) :
    PlanarLocalOneSidedBounds T (fixedMomentLogPrice a M v ha hM hv) (fixedMomentFactor b η ρ hb hη hρ) := by
  intro R hR
  obtain ⟨A,La,hA₀,hLa,hA⟩ := hA R hR
  obtain ⟨V,Lv,hV₀,hLv,hV⟩ := hV R hR
  obtain ⟨E,Le,hE₀,hLe,hEta⟩ := hEta R hR
  obtain ⟨C,Lr,hC₀,hLr,hCorr⟩ := hCorr R hR
  obtain ⟨a₀,ha₀,hav⟩ := ha₀ R hR
  obtain ⟨v₀,hv₀,hvv⟩ := hv₀ R hR
  obtain ⟨m,Mmax,k,hm,hk,hkm⟩ := hlog R hR
  obtain ⟨B,ell,hB,hell,hbb,hbL⟩ := hone R hR
  obtain ⟨P,Cp,hP,hPb,hPL⟩ := bookPriceRow_compact (a₁ := A) (v₁ := V)
    (k₀ := Real.log m) (k₁ := Real.log Mmax) ha₀ hv₀
  obtain ⟨F,Cf,hF,hFb,hFL⟩ := bookFactorRow_compact (B := E) hr
  let L (t : ℝ) := 2*((Cp : ℝ)*(La+Lv+k t)+(Cf : ℝ)*(Le+Lr))
  have hL : MemLp L 2 (volume.restrict (Ioc 0 T)) :=
    (((((memLp_const (La+Lv)).add hk).const_mul (Cp : ℝ)).add (memLp_const ((Cf : ℝ)*(Le+Lr)))).const_mul 2)
  refine ⟨max B (max P F),L,ell,(le_max_left ..).trans' hB,hL,hell,?_⟩
  filter_upwards [hkm,hbL,ae_restrict_mem measurableSet_Ioc] with t hmT hbT ht
  have ht' := Ioc_subset_Icc_self ht
  let u := fun z : ℝ × ℝ => (a (t,z.1),v (t,z),Real.log (M (t,z.1)))
  let w := fun z : ℝ × ℝ => (η (t,z.2),ρ (t,z))
  have hloc₁ (z : ℝ × ℝ) (hz : ‖z‖ ≤ R) : z.1 ∈ Icc (-R) R := abs_le.mp ((norm_fst_le z).trans hz)
  have hloc₂ (z : ℝ × ℝ) (hz : ‖z‖ ≤ R) : z.2 ∈ Icc (-R) R := abs_le.mp ((norm_snd_le z).trans hz)
  have hu (z : ℝ × ℝ) (hz : ‖z‖ ≤ R) :
      u z ∈ Icc a₀ A ×ˢ (Icc v₀ V ×ˢ Icc (Real.log m) (Real.log Mmax)) := by
    have hh := hmT.2.1 z.1 (hloc₁ z hz)
    exact ⟨⟨hav t ht' z hz,(le_abs_self _).trans ((hA t ht').1 z hz)⟩,
      ⟨⟨hvv t ht' z hz,(le_abs_self _).trans ((hV t ht').1 z hz)⟩,
        ⟨Real.log_le_log hm hh.1,Real.log_le_log (hm.trans_le hh.1) hh.2⟩⟩⟩
  have hw (z : ℝ × ℝ) (hz : ‖z‖ ≤ R) : w z ∈ Icc (-E) E ×ˢ Icc (-r) r :=
    ⟨abs_le.mp ((hEta t ht').1 z hz),abs_le.mp (hgap t ht' z)⟩
  have he (z : ℝ × ℝ) (hz : ‖z‖ ≤ R) :
      bookPriceRow (u z) = ((fixedMomentLogPrice a M v ha hM hv).drift (t,z),
        (fixedMomentLogPrice a M v ha hM hv).diffusion₁ (t,z)) := by
    have hMP : 0 < M (t,z.1) := hm.trans_le (hmT.2.1 z.1 (hloc₁ z hz)).1
    simp [bookPriceRow,u,fixedMomentLogPrice,fixedMomentVariance,Real.exp_neg,Real.exp_log hMP,div_eq_mul_inv]
  have hₖ : 0 ≤ k t := hmT.1
  have h₁ : 0 ≤ (Cp : ℝ)*(La+Lv+k t) :=
    mul_nonneg (NNReal.coe_nonneg _) (add_nonneg (add_nonneg hLa hLv) hₖ)
  have h₂ : 0 ≤ (Cf : ℝ)*(Le+Lr) :=
    mul_nonneg (NNReal.coe_nonneg _) (add_nonneg hLe hLr)
  have hLt : 0 ≤ L t := mul_nonneg (by norm_num) (add_nonneg h₁ h₂)
  refine ⟨hLt,hbT.1,?_,?_⟩
  · intro z hz
    have hp := hPb (u z) (hu z hz)
    have hf := hFb (w z) (hw z hz)
    rw [he z hz] at hp
    change _ ∧ |b (t,z.2)| ≤ _ ∧ |(bookFactorRow (w z)).1| ≤ _ ∧ |(bookFactorRow (w z)).2| ≤ _
    have hPm : P ≤ max B (max P F) := (le_max_left ..).trans (le_max_right ..)
    have hFm : F ≤ max B (max P F) := (le_max_right ..).trans (le_max_right ..)
    exact ⟨⟨(norm_fst_le _).trans (hp.trans hPm),(norm_snd_le _).trans (hp.trans hPm),
        by simpa only [fixedMomentLogPrice,abs_zero] using (hB.trans (le_max_left B (max P F)))⟩,
      (hbb t ht' z.2 (hloc₂ z hz)).trans (le_max_left ..),
      (norm_fst_le _).trans (hf.trans hFm),(norm_snd_le _).trans (hf.trans hFm)⟩
  · intro z z' hz hz'
    have hrate₁ : La ≤ La+Lv+k t := by linarith
    have hrate₂ : Lv ≤ La+Lv+k t := by linarith
    have hrate₃ : k t ≤ La+Lv+k t := by linarith
    have huGap : ‖u z-u z'‖ ≤ (La+Lv+k t)*‖z-z'‖ := by
      rw [Prod.norm_def,max_le_iff]
      refine ⟨((hA t ht').2 z z' hz hz').trans (mul_le_mul_of_nonneg_right hrate₁ (norm_nonneg _)),?_⟩
      rw [Prod.norm_def,max_le_iff]
      refine ⟨((hV t ht').2 z z' hz hz').trans (mul_le_mul_of_nonneg_right hrate₂ (norm_nonneg _)),?_⟩
      exact (hmT.2.2 z.1 (hloc₁ z hz) z'.1 (hloc₁ z' hz')).trans
        (mul_le_mul hrate₃ (norm_fst_le (z-z')) (abs_nonneg _) (by positivity))
    have hwGap : ‖w z-w z'‖ ≤ (Le+Lr)*‖z-z'‖ := by
      rw [Prod.norm_def,max_le_iff]
      exact ⟨((hEta t ht').2 z z' hz hz').trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
        ((hCorr t ht').2 z z' hz hz').trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩
    have hp₁ := hPL.dist_le_mul (u z) (hu z hz) (u z') (hu z' hz')
    have hf₁ := hFL.dist_le_mul (w z) (hw z hz) (w z') (hw z' hz')
    simp only [dist_eq_norm,he z hz,he z' hz'] at hp₁
    simp only [dist_eq_norm] at hf₁
    have hp₂ := hp₁.trans (mul_le_mul_of_nonneg_left huGap (NNReal.coe_nonneg _))
    have hf₂ := hf₁.trans (mul_le_mul_of_nonneg_left hwGap (NNReal.coe_nonneg _))
    let S := (Cp : ℝ)*(La+Lv+k t)+(Cf : ℝ)*(Le+Lr)
    have hp₃ : (Cp : ℝ)*((La+Lv+k t)*‖z-z'‖) ≤ S*‖z-z'‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂) (norm_nonneg _)
    have hf₃ : (Cf : ℝ)*((Le+Lr)*‖z-z'‖) ≤ S*‖z-z'‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₁) (norm_nonneg _)
    have hp := hp₂.trans hp₃
    have hf := hf₂.trans hf₃
    have hpD := (norm_snd_le _).trans hp
    have hpB := (norm_fst_le _).trans hp
    have hfD₁ := (norm_fst_le _).trans hf
    have hfD₂ := (norm_snd_le _).trans hf
    refine ⟨hpB.trans (mul_le_mul_of_nonneg_right (show S ≤ L t by dsimp [S,L]; linarith) (norm_nonneg _)),
      ?_, hbT.2 z.2 (hloc₂ z hz) z'.2 (hloc₂ z' hz')⟩
    have hsq {x : ℝ} (h : |x| ≤ S*‖z-z'‖) : x^2 ≤ (S*‖z-z'‖)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    have htotal := add_le_add (add_le_add (hsq hpD) (hsq (x := 0)
      (by rw [abs_zero]; exact mul_nonneg (add_nonneg h₁ h₂) (norm_nonneg _))))
      (add_le_add (hsq hfD₁) (hsq hfD₂))
    change _ + ((fixedMomentLogPrice a M v ha hM hv).diffusion₂ (t,z) -
      (fixedMomentLogPrice a M v ha hM hv).diffusion₂ (t,z'))^2 +
      ((bookFactorRow (w z)).1-(bookFactorRow (w z')).1)^2 +
      ((bookFactorRow (w z)).2-(bookFactorRow (w z')).2)^2 ≤ _
    simp only [fixedMomentLogPrice,sub_zero]
    simp only [Prod.snd_sub,Prod.fst_sub,fixedMomentLogPrice] at htotal
    calc
      _ ≤ 4*(S*‖z-z'‖)^2 := by linarith only [htotal]
      _ = (L t)^2*‖z-z'‖^2 := by change _ = (2*S)^2*_; ring

end LSV

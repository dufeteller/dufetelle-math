/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveSourceWitness
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! null sets and local absolute continuity in log coordinates.
The physical exceptional set may be non-Borel; take a measurable null cover.
No differentiability of any parameter is used. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston

/-- The pullback by exp of a null set on the positive half-line is null.
Use the same one-dimensional Jacobian as ExponentialSobolevTransport. -/
theorem positive_ae_exp {p : ℝ → Prop}
    (hp : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), p y) :
    ∀ᵐ z ∂volume, p (Real.exp z) := by
  have h : ∀ᵐ y ∂volume, y ∈ Ioi (0:ℝ) → p y :=
    (ae_restrict_iff' measurableSet_Ioi).mp hp
  have hN : volume {y : ℝ | y ∈ Ioi (0:ℝ) ∧ ¬p y} = 0 := by
    simpa only [not_imp] using ae_iff.mp h
  obtain ⟨N,hsub,hNm,hNzero⟩ := exists_measurable_superset_of_null hN
  let f : ℝ → ℝ := N.indicator (fun _ => 1)
  have hz : f =ᵐ[volume] (fun _ => 0) := by
    have hnot : ∀ᵐ y ∂volume, y ∉ N := by simpa [ae_iff] using hNzero
    filter_upwards [hnot] with y hy
    exact Set.indicator_of_notMem hy _
  have hf : IntegrableOn f (Ioi (0:ℝ)) volume :=
    (integrable_zero _ _ _).congr (ae_restrict_of_ae hz.symm)
  have hI : (∫ y in Ioi (0:ℝ), f y) = 0 := by
    rw [integral_congr_ae (ae_restrict_of_ae hz),integral_zero]
  let g : ℝ → ℝ := fun z => Real.exp z*f (Real.exp z)
  have hg : Integrable g volume := by
    have hh := integrable_comp_exp f
    simpa only [smul_eq_mul,g] using hh.mpr hf
  have hIg : (∫ z, g z) = 0 := by
    have hh := integral_comp_exp f
    simpa only [smul_eq_mul,g,hI] using hh
  have hg0 : ∀ z, 0 ≤ g z := by
    intro z
    apply mul_nonneg (Real.exp_pos _).le
    by_cases hz : Real.exp z ∈ N <;> simp [f,hz]
  have hgz : g =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hg0 hg).mp hIg
  filter_upwards [hgz] with z hz
  by_contra hn
  have hmem : Real.exp z ∈ N := hsub ⟨Real.exp_pos _,hn⟩
  have hh : g z = Real.exp z := by simp [g,f,hmem]
  exact (Real.exp_ne_zero z) (hh.symm.trans hz)

/-- Local Lipschitzness on the positive half-line gives a.e. differentiability
on that half-line. Countably many compact intervals suffice. -/
theorem positive_local_lipschitz_ae_diff (f : ℝ → ℝ) (hf : PositiveLocalLipschitz f) :
    ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), DifferentiableAt ℝ f y := by
  have hinterval (n : ℕ) : ∀ᵐ y ∂volume,
      y ∈ Icc (epsilon n) ((n:ℝ)+1) → DifferentiableAt ℝ f y := by
    have hle : epsilon n ≤ (n:ℝ)+1 := (positive_epsilon_le_one n).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨K,hK⟩ := hf (epsilon n) ((n:ℝ)+1) (epsilon_pos n) hle
    have hK' : LipschitzOnWith K f (uIcc (epsilon n) ((n:ℝ)+1)) := by
      simpa only [uIcc_of_le hle] using hK
    have hA := hK'.absolutelyContinuousOnInterval
    have hD := hA.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    simpa only [uIcc_of_le hle] using hD
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [ae_all_iff.mpr hinterval] with y hy
  intro hpos
  have hypos : 0 < y := hpos
  obtain ⟨n,hn⟩ := exists_nat_gt (max y (1/y))
  have hyhi : y ≤ (n:ℝ)+1 := by linarith [(le_max_left y (1/y)).trans_lt hn]
  have hmul := (div_lt_iff₀ hypos).mp ((le_max_right y (1/y)).trans_lt hn)
  have hylo : epsilon n ≤ y := by
    unfold epsilon
    rw [← one_div]
    apply (div_le_iff₀ (show 0 < (n:ℝ)+1 by positivity)).mpr
    nlinarith only [hmul,hypos]
  exact hy n ⟨hylo,hyhi⟩

/-- A Lipschitz section composed with exp is locally absolutely continuous. -/
theorem positive_log_local_ac (f : ℝ → ℝ) (hf : PositiveLocalLipschitz f)
    (l u : ℝ) (hlu : l < u) :
    AbsolutelyContinuousOnInterval (fun z => f (Real.exp z)) l u := by
  obtain ⟨K,hK⟩ := hf (Real.exp l) (Real.exp u) (Real.exp_pos _) (Real.exp_le_exp.mpr hlu.le)
  have hm : MapsTo Real.exp (uIcc l u) (Icc (Real.exp l) (Real.exp u)) := by
    rw [uIcc_of_le hlu.le]
    exact fun z hz => ⟨Real.exp_le_exp.mpr hz.1,Real.exp_le_exp.mpr hz.2⟩
  exact hK.comp_absolutelyContinuousOnInterval hm
    (Real.contDiff_exp.contDiffOn.absolutelyContinuousOnInterval : AbsolutelyContinuousOnInterval Real.exp l u)

/-- Local absolute continuity for eta, with the strictly positive smooth
reciprocal square root as the second factor. -/
theorem positive_log_eta_local_ac (s : ℝ → ℝ) (hs : PositiveLocalLipschitz s)
    (ε : ℝ) (hε : 0 < ε) (l u : ℝ) (hlu : l < u) :
    AbsolutelyContinuousOnInterval (fun z => positiveLogEta (s (Real.exp z)) ε (Real.exp z)) l u := by
  have hq : ContDiff ℝ 1 (fun z : ℝ => (Real.sqrt (Real.exp z+ε))⁻¹) :=
    ((Real.contDiff_exp.add contDiff_const).sqrt
      (fun z => (add_pos (Real.exp_pos z) hε).ne')).inv
      (fun z => (Real.sqrt_pos.mpr (add_pos (Real.exp_pos z) hε)).ne')
  have hqA := hq.contDiffOn.absolutelyContinuousOnInterval (a := l) (b := u)
  simpa only [positiveLogEta,div_eq_mul_inv] using (positive_log_local_ac s hs l u hlu).fun_mul hqA

/-- The AE log derivative of a physical section, at the admissible points.
The representative is allowed to be clipped outside the book's AE set. -/
theorem positive_section_log_good (P : PositiveParameters) (f : ℝ → ℝ)
    (hf : PositiveLocalLipschitz f)
    (hb : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), |y*deriv f y| ≤ P.L*(1+y^P.d)) :
    ∀ᵐ z ∂volume, HasDerivAt f (deriv f (Real.exp z)) (Real.exp z) ∧
      |Real.exp z*deriv f (Real.exp z)| ≤ P.derivativeEnvelope z := by
  have h := positive_ae_exp ((positive_local_lipschitz_ae_diff f hf).and hb)
  filter_upwards [h] with z hz
  refine ⟨hz.1.hasDerivAt,?_⟩
  simpa only [PositiveParameters.derivativeEnvelope,positive_exp_rpow] using hz.2

/-- Planar integrability from a continuous factor-only envelope. -/
theorem positive_planar_local_of_bound (f : ℝ×ℝ → ℝ) (hf : Measurable f)
    (B : ℝ → ℝ) (hB : Continuous B) (hB0 : ∀ y, 0 ≤ B y)
    (hb : ∀ z, |f z| ≤ B z.2) : LocallyIntegrable f volume := by
  apply (hB.comp continuous_snd).locallyIntegrable.mono hf.aestronglyMeasurable
  exact ae_of_all _ (fun z => by simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hB0 z.2)] using hb z)

end
end LSV.PositiveFactor.Scaffold

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LocalSmileDeformation
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Deterministic spot change of variables and fixed-ATM geometry
for the mixed curve and strike market. -/

open Real Set MeasureTheory Filter Metric
open scoped Topology BigOperators

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A positive spatial Jacobian transfers an arbitrary weighted
price density through the deformation, with the exact Jacobian
divisor and the inverse spot map evaluated at the observed price. -/
theorem integral_smile_deformation_density {F G J : ℝ → ℝ}
    (hInv₁ : Function.LeftInverse G F) (hInv₂ : Function.RightInverse G F)
    (hD : ∀ z, HasDerivAt F (J z) z) (hJ : ∀ z, 0 < J z)
    (p φ : ℝ → ℝ) :
    (∫ z, φ (F z)*p z) = ∫ x, φ x*(p (G x)/J (G x)) := by
  have hImage : F '' (univ : Set ℝ) = univ := by rw [image_univ,range_eq_univ.mpr hInv₂.surjective]
  let q := fun x => φ x*(p (G x)/J (G x))
  have h := integral_image_eq_integral_abs_deriv_smul
    (s := univ) MeasurableSet.univ (fun z _ => (hD z).hasDerivWithinAt)
    hInv₁.injective.injOn q
  rw [hImage,setIntegral_univ,setIntegral_univ] at h
  rw [h]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change φ (F z)*p z = |J z| * (φ (F z)*(p (G (F z))/J (G (F z))))
  rw [abs_of_pos (hJ z),hInv₁ z]
  field_simp [(hJ z).ne']

/-- After averaging over the factor and future homogeneous
increments, evaluate the weighted likelihood at the inverse
deformation shifted by the terminal homogeneous displacement.
The deterministic Jacobian cancels outside the expectation. -/
theorem integral_smile_shifted_mixture_density
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {F G J : ℝ → ℝ} (hInv₁ : Function.LeftInverse G F) (hInv₂ : Function.RightInverse G F)
    (hD : ∀ z, HasDerivAt F (J z) z) (hJ : ∀ z, 0 < J z)
    (Δ : Ω → ℝ) (p : Ω → ℝ → ℝ) (φ : ℝ → ℝ)
    (hI : Integrable (fun a : Ω × ℝ => φ a.2*(p a.1 (G a.2-Δ a.1)/J (G a.2)))
      (μ.prod volume)) :
    (∫ ω, (∫ z, φ (F (z+Δ ω))*p ω z ∂volume) ∂μ) =
      ∫ x, φ x*((∫ ω, p ω (G x-Δ ω) ∂μ)/J (G x)) ∂volume := by
  have hSlice (ω : Ω) :
      (∫ z, φ (F (z+Δ ω))*p ω z) = ∫ x, φ x*(p ω (G x-Δ ω)/J (G x)) := by
    let f := fun z => F (z+Δ ω)
    let g := fun y => G y-Δ ω
    let j := fun z => J (z+Δ ω)
    have hl : Function.LeftInverse g f := by
      intro z
      change G (F (z+Δ ω))-Δ ω = z
      rw [hInv₁,add_sub_cancel_right]
    have hr : Function.RightInverse g f := by
      intro y
      change F (G y-Δ ω+Δ ω) = y
      rw [sub_add_cancel,hInv₂]
    have hd (z : ℝ) : HasDerivAt f (j z) z := by
      have h := (hD (z+Δ ω)).comp z ((hasDerivAt_id z).add_const (Δ ω))
      convert h using 1
      · rfl
      · simp [j]
    have h := integral_smile_deformation_density hl hr hd (fun z => hJ (z+Δ ω)) (p ω) φ
    simpa only [f,g,j,sub_add_cancel] using h
  simp_rw [hSlice]
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (∫ ω, φ x*(p ω (G x-Δ ω)/J (G x)) ∂μ) = _
  rw [integral_const_mul,integral_div]

/-- Evaluating a continuously differentiable integrable-density
profile at a possibly random location is controlled by the L¹
norm of its derivative when the left tail vanishes. -/
theorem abs_profile_le_integral_abs_deriv {f f' : ℝ → ℝ}
    (hD : ∀ x, HasDerivAt f (f' x) x) (hI : Integrable f') (hTail : Tendsto f atBot (𝓝 0))
    (x : ℝ) : |f x| ≤ ∫ y, |f' y| := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (fun z _ => hD z) hI.integrableOn hTail (a := x)
  rw [sub_zero] at h
  calc
    |f x| = |∫ y in Iic x, f' y| := congrArg abs h.symm
    _ ≤ ∫ y in Iic x, |f' y| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume.restrict (Iic x)) f'
    _ ≤ ∫ y, |f' y| := setIntegral_le_integral hI.abs (ae_of_all _ fun _ => abs_nonneg _)

/-- Normalizing all spatial primitives at the ATM coordinate fixes
both the price and the spatial derivative of the deformation there. -/
theorem smileSpotDeformation_fixes_atm_jet {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (e H k : ι → ℝ → ℝ) {x₀ t : ℝ}
    (h0 : ∀ i, H i x₀ = 0) (hk : ∀ i, k i x₀ = 0)
    (hD : ∀ i, HasDerivAt (H i) (k i x₀) x₀) :
    smileSpotDeformation θ e H t x₀ = x₀ ∧
      HasDerivAt (smileSpotDeformation θ e H t) 1 x₀ := by
  refine ⟨by simp [smileSpotDeformation,h0], ?_⟩
  have h := (hasDerivAt_id x₀).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hD i).const_mul (θ i*e i t))
  convert h using 1
  · rfl
  · simp [hk]

/-- Smooth profiles at arbitrary distinct wing strikes, with
disjoint supports which avoid the ATM coordinate. -/
theorem exists_disjoint_wing_profiles {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℝ) (x₀ : ℝ) (hInj : Function.Injective k) (hWing : ∀ i, k i ≠ x₀) :
    ∃ h : ι → ℝ → ℝ, (∀ i, HasCompactSupport (h i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (h i) ∧ range (h i) ⊆ Icc 0 1 ∧ h i x₀ = 0) ∧
      (∀ i j, h i (k j) = if i=j then 1 else 0) ∧
      Pairwise (fun i j => Disjoint (tsupport (h i)) (tsupport (h j))) := by
  classical
  let pairs : Finset (ι × ι) := Finset.univ.filter fun p => p.1 ≠ p.2
  let ds := insert (1:ℝ) ((Finset.univ.image fun i : ι => dist (k i) x₀) ∪
    (pairs.image fun p => dist (k p.1) (k p.2)))
  have hNonempty : ds.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hPos (r : ℝ) (hr : r ∈ ds) : 0 < r := by
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    rcases Finset.mem_union.mp hr' with ha | hb
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact dist_pos.mpr (hWing i)
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
      exact dist_pos.mpr (fun h => (Finset.mem_filter.mp hp).2 (hInj h))
  let δ := ds.min' hNonempty/3
  have hδ : 0 < δ := div_pos (hPos _ (Finset.min'_mem ds hNonempty)) (by norm_num)
  have hW (i : ι) : 3*δ ≤ dist (k i) x₀ := by
    have hh : dist (k i) x₀ ∈ ds := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    dsimp only [δ]
    linarith only [Finset.min'_le ds _ hh]
  have hS (i j : ι) (hij : i ≠ j) : 3*δ ≤ dist (k i) (k j) := by
    have hPair : (i,j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩
    have hh : dist (k i) (k j) ∈ ds := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p : ι × ι => dist (k p.1) (k p.2)) hPair))
    dsimp only [δ]
    linarith only [Finset.min'_le ds _ hh]
  have h (i : ι) := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Metric.ball_mem_nhds (k i) hδ)
  choose f hf using h
  refine ⟨f,?_,?_,?_⟩
  · intro i
    refine ⟨(hf i).2.1,(hf i).2.2.1,(hf i).2.2.2.1,?_⟩
    apply not_not.mp
    intro hn
    have hi := (hf i).1 (subset_closure (show x₀ ∈ Function.support (f i) from hn))
    have hh : dist x₀ (k i) < δ := hi
    rw [dist_comm] at hh
    linarith only [hh,hW i,hδ]
  · intro i j
    by_cases hij : i=j
    · subst j
      simpa using (hf i).2.2.2.2
    · rw [ite_eq_right (fun h => False.elim (hij h))]
      apply not_not.mp
      intro hn
      have hi := (hf i).1 (subset_closure (show k j ∈ Function.support (f i) from hn))
      have hh : dist (k j) (k i) < δ := hi
      rw [dist_comm] at hh
      linarith only [hh,hS i j hij,hδ]
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro y hyi hyj
    have hi : dist y (k i) < δ := (hf i).1 hyi
    have hj : dist y (k j) < δ := (hf j).1 hyj
    have ht := dist_triangle_left (k i) (k j) y
    linarith only [ht,hi,hj,hS i j hij,hδ]

/-- Integrating the compact wing profiles from the ATM coordinate
gives bounded primitives compatible with the global deformation
chart and the identity ATM jet. -/
theorem exists_bounded_wing_primitive (h : ℝ → ℝ) (hC : Continuous h)
    (hSupp : HasCompactSupport h) (x₀ : ℝ) :
    ∃ H : ℝ → ℝ, H x₀ = 0 ∧ (∀ x, HasDerivAt H (h x) x) ∧
      ∀ x, |H x| ≤ ∫ z, |h z| := by
  refine ⟨fun x => ∫ z in x₀..x, h z, by simp, ?_, ?_⟩
  · intro x
    exact intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable _ _)
      hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
  · intro x
    have hI := hC.integrable_of_hasCompactSupport (μ := volume) hSupp
    have hB : |∫ z in x₀..x, h z| ≤ ∫ z in uIoc x₀ x, |h z| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := h) (μ := volume) (a := x₀) (b := x))
    exact hB.trans (setIntegral_le_integral hI.abs (ae_of_all _ fun _ => abs_nonneg _))

end DufetelleMath.MathematicalFinance

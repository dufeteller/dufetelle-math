/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition157Flux
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Dissipation and the time estimate for the periodic two-density equation. -/

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace LSV.CommonMarginal

/-- Young absorption at the two distinct ellipticity scales. -/
theorem absorb_energy_errors {A B C D g U X Y e : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : e ≤ -A*X^2 - B*Y^2 + C*(1+g)*U*X + D*U*Y) :
    e + (min A B / 2)*(X^2 + Y^2) ≤
      (C^2/A + D^2/(2*B))*(1+g^2)*U^2 := by
  have hx : C*(1+g)*U*X ≤ A/2*X^2 + C^2/(2*A)*(1+g)^2*U^2 := by
    field_simp
    nlinarith only [sq_nonneg (A*X - C*(1+g)*U)]
  have hy : D*U*Y ≤ B/2*Y^2 + D^2/(2*B)*U^2 := by
    field_simp
    nlinarith only [sq_nonneg (B*Y - D*U)]
  have hs : C^2/(2*A)*(1+g)^2*U^2 ≤ C^2/A*(1+g^2)*U^2 := by
    field_simp
    nlinarith only [sq_nonneg (C*U*(1-g))]
  have ht : D^2/(2*B)*U^2 ≤ D^2/(2*B)*(1+g^2)*U^2 := by
    field_simp
    nlinarith only [sq_nonneg (D*U*g)]
  have ha := mul_le_mul_of_nonneg_right (min_le_left A B) (sq_nonneg X)
  have hb := mul_le_mul_of_nonneg_right (min_le_right A B) (sq_nonneg Y)
  linarith only [h, hx, hy, hs, ht, ha, hb]

/-- From the divergence-form energy pairing to (15.26), at a fixed time.
The spatial integrals are on the price coordinate; scalar products on each fibre
already integrate in the factor coordinate. -/
theorem energy_estimate_of_pairing {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {L : ℝ} (u X Y J K : S → Fibre L) (A B C D g e : ℝ)
    (hA : 0 < A) (hB : 0 < B)
    (hu : Integrable (fun x => ‖u x‖^2) μ)
    (hx : Integrable (fun x => ‖X x‖^2) μ) (hy : Integrable (fun x => ‖Y x‖^2) μ)
    (hj : Integrable (fun x => ⟪X x,J x⟫_ℝ + ⟪Y x,K x⟫_ℝ) μ)
    (he : e = -(∫ x, ⟪X x,J x⟫_ℝ + ⟪Y x,K x⟫_ℝ ∂μ))
    (hJ : ∀ᵐ x ∂μ, A*‖X x‖^2 - C*(1+g)*‖u x‖*‖X x‖ ≤ ⟪X x,J x⟫_ℝ)
    (hK : ∀ᵐ x ∂μ, B*‖Y x‖^2 - D*‖u x‖*‖Y x‖ ≤ ⟪Y x,K x⟫_ℝ) :
    e + (min A B/2)*((∫ x, ‖X x‖^2 ∂μ) + ∫ x, ‖Y x‖^2 ∂μ) ≤
      (C^2/A+D^2/(2*B))*(1+g^2)*(∫ x, ‖u x‖^2 ∂μ) := by
  have h := integral_mono_ae (hj.neg.add ((hx.add hy).const_mul (min A B/2)))
    (hu.const_mul ((C^2/A+D^2/(2*B))*(1+g^2))) (by
      filter_upwards [hJ,hK] with x h₁ h₂
      exact absorb_energy_errors hA hB (by dsimp; linarith only [h₁,h₂]))
  have hi : Integrable (fun x => ‖X x‖^2 + ‖Y x‖^2) μ := hx.add hy
  have hn : Integrable (fun x => -(⟪X x,J x⟫_ℝ + ⟪Y x,K x⟫_ℝ)) μ := hj.neg
  change (∫ x, -(⟪X x,J x⟫_ℝ + ⟪Y x,K x⟫_ℝ) + (min A B/2)*(‖X x‖^2+‖Y x‖^2) ∂μ) ≤ _ at h
  rw [integral_add hn (hi.const_mul _), integral_neg, integral_const_mul, integral_add hx hy,
    integral_const_mul] at h
  simpa only [he] using h

/-- Quantitative integrating-factor estimate for an absolutely continuous
energy and an integrable time-dependent coefficient. -/
theorem energy_le_of_differential_bound {T : ℝ} (hT : 0 ≤ T)
    (E k : ℝ → ℝ) (hE : AbsolutelyContinuousOnInterval E 0 T)
    (hk : IntervalIntegrable k volume 0 T)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv E t ≤ k t * E t) :
    ∀ t ∈ Icc 0 T, E t ≤ E 0 * Real.exp (∫ s in 0..t, k s) := by
  let I := fun t => ∫ s in 0..t, k s
  have hI : AbsolutelyContinuousOnInterval I 0 T :=
    hk.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  obtain ⟨B,hB⟩ := hI.exists_bound
  obtain ⟨K,hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-B) B) isCompact_Icc
  have hw : AbsolutelyContinuousOnInterval (fun t => Real.exp (-I t)) 0 T := by
    apply hK.comp_absolutelyContinuousOnInterval _ hI.neg
    intro t ht
    have hh := abs_le.mp (hB t ht)
    exact ⟨by dsimp; linarith only [hh.2], by dsimp; linarith only [hh.1]⟩
  let F := fun t => E t * Real.exp (-I t)
  have hF : AbsolutelyContinuousOnInterval F 0 T := hE.fun_mul hw
  have hsign : ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv F t ≤ 0 := by
    filter_upwards [hd, ae_restrict_of_ae hE.ae_differentiableAt,
      ae_restrict_of_ae hk.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_Ioc]
      with t hd he hi ht
    have hm : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨ht.1.le,ht.2⟩
    have hi' : HasDerivAt I (k t) t := hi hm 0 left_mem_uIcc
    have hh := ((he hm).hasDerivAt.mul hi'.neg.exp).deriv
    change deriv F t = _ at hh
    rw [hh]
    simp only [Pi.neg_apply]
    have := mul_le_mul_of_nonneg_right hd (Real.exp_pos (-I t)).le
    linarith only [this]
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  have eqn := (hF.mono hsub).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht.1] at eqn
  have nonpos : (∫ s in Ioc 0 t, deriv F s) ≤ 0 :=
    integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hsign)
  change _ = E t * Real.exp (-I t) - E 0 * Real.exp (-I 0) at eqn
  have hh : E t * Real.exp (-I t) ≤ E 0 := by
    have := eqn ▸ nonpos
    simpa [I] using sub_nonpos.mp this
  have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (I t)).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hh'

/-- An absolutely continuous energy satisfying (15.26) and the zero initial
trace vanishes at every time, including the terminal time. -/
theorem energy_zero_of_differential_bound {T : ℝ} (hT : 0 ≤ T)
    (E k : ℝ → ℝ) (hE : AbsolutelyContinuousOnInterval E 0 T)
    (hk : IntervalIntegrable k volume 0 T) (h₀ : E 0 = 0)
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv E t ≤ k t * E t) :
    ∀ t ∈ Icc 0 T, E t = 0 := by
  intro t ht
  have hh := energy_le_of_differential_bound hT E k hE hk hd t ht
  rw [h₀,zero_mul] at hh
  exact le_antisymm hh (hn t ht)

/-- The factor diffusion is multiplication by a bounded positive function of y. -/
theorem factor_flux_pairing {L B D : ℝ} (s d : Shape L) (u Y : Fibre L)
    (hs : ∀ᵐ y ∂fibreMeasure L, B ≤ s y)
    (hd : ∀ᵐ y ∂fibreMeasure L, |d y| ≤ D) :
    B*‖Y‖^2 - D*‖u‖*‖Y‖ ≤ ⟪Y, varianceMul s Y + varianceMul d u⟫_ℝ := by
  have hm (v : Shape L) (z : Fibre L) :
      varianceMul v z =ᵐ[fibreMeasure L] fun y => v y*z y :=
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder v z
  have hn : ‖varianceMul d u‖ ≤ D*‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hd, hm d u] with y hy he
    rw [he, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have hc := (abs_real_inner_le_norm Y (varianceMul d u)).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg Y))
  have hi := (L2.integrable_inner (𝕜 := ℝ) Y Y).const_mul B
  have hdiff := integral_mono_ae hi (L2.integrable_inner (𝕜 := ℝ) Y (varianceMul s Y)) (by
    filter_upwards [hs, hm s Y] with y hy he
    change B * (Y y * Y y) ≤ (varianceMul s Y) y * Y y
    rw [he]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg (Y y))])
  rw [integral_const_mul, ← L2.inner_def, real_inner_self_eq_norm_sq, ← L2.inner_def] at hdiff
  rw [inner_add_right]
  linarith only [hdiff,(abs_le.mp hc).1]

/-- Price flux in (15.25), with uniform constants independent of both solutions. -/
theorem price_flux_pairing {L δ P q₀ a₀ A A₁ B : ℝ}
    (hL : 0 < L) (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hq₀ : 0 < q₀) (ha₀ : 0 < a₀)
    (hc : 0 < (1-δ)/(1+δ) - (1+δ)*δ*P*Real.sqrt L/(1-δ)^2) :
    let c := (1-δ)/(1+δ) - (1+δ)*δ*P*Real.sqrt L/(1-δ)^2
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Shape L), (∀ᵐ y ∂fibreMeasure L, v y ∈ Icc (1-δ) (1+δ)) →
      ∀ (q Q a a₁ g : ℝ), q₀ ≤ q → |Q/q| ≤ B → a₀ ≤ a → |a| ≤ A → |a₁| ≤ A₁ →
      ∀ π₁ π₂ X Z : Fibre L, IsDensity π₁ → IsDensity π₂ → ‖π₁‖ ≤ P → ‖π₂‖ ≤ P →
      (∫ y, X y ∂fibreMeasure L) = 0 → ‖Z‖ ≤ g →
      let u := q • π₁ - q • π₂
      let H := flux v q (q • π₁) - flux v q (q • π₂)
      let R := (tangent v π₁ - tangent v π₂) Z + (Q/q) • H
      a₀*c*‖X‖^2 - C*(1+g)*‖u‖*‖X‖ ≤ ⟪X, a • tangent v π₁ X + (a • R + a₁ • H)⟫_ℝ := by
  intro c
  obtain ⟨C,hC,hR⟩ := flux_remainder_bound (P := P) hL hδ hδ₁ hq₀
  obtain ⟨_,hJ⟩ := lemma156_comparison (P := P) hL hδ hδ₁ hq₀
  let F := |fluxBound δ P L|
  let N := |A| * C + |A| * |B| * F + |A₁| * F
  refine ⟨N, by dsimp [N,F]; positivity, ?_⟩
  intro v hv q Q a a₁ g hq hQ ha hA hA₁ π₁ π₂ X Z h₁ h₂ hP₁ hP₂ hz hg u H R
  have hf : 0 ≤ F := abs_nonneg _
  have hab := hA.trans (le_abs_self A)
  have hab₁ := hA₁.trans (le_abs_self A₁)
  have hH := (hJ v hv q hq π₁ π₂ h₁ h₂ hP₁ hP₂).2.2.2.1
  have hHF : ‖H‖ ≤ F*‖u‖ := hH.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg u))
  have hRF : ‖R‖ ≤ (C*g + |B| * F)*‖u‖ := by
    refine (hR v hv q Q hq π₁ π₂ Z h₁ h₂ hP₁ hP₂).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
    exact add_le_add (mul_le_mul_of_nonneg_left hg hC)
      ((mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hQ.trans (le_abs_self B)) hf))
  have herr : ‖a • R + a₁ • H‖ ≤ N*(1+g)*‖u‖ := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    have hr := mul_le_mul hab hRF (norm_nonneg R) (abs_nonneg A)
    have hh := mul_le_mul hab₁ hHF (norm_nonneg H) (abs_nonneg A₁)
    have hg₀ := (norm_nonneg Z).trans hg
    dsimp only [N]
    nlinarith only [hr, hh,
      mul_nonneg (mul_nonneg (abs_nonneg A) hC) (norm_nonneg u),
      mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg A) (abs_nonneg B)) hf)
        (mul_nonneg hg₀ (norm_nonneg u)),
      mul_nonneg (mul_nonneg (abs_nonneg A₁) hf) (mul_nonneg hg₀ (norm_nonneg u))]
  have hpert := (abs_real_inner_le_norm X _).trans (mul_le_mul_of_nonneg_left herr (norm_nonneg X))
  have hmain := mul_le_mul ha (DufetelleMath.PartialDifferentialEquations.marginal_preserving_flux_coercivity hL hδ hδ₁ v hv π₁ X h₁ hP₁ hz)
    (mul_nonneg hc.le (sq_nonneg _)) (ha₀.le.trans ha)
  rw [inner_add_right, real_inner_smul_right]
  linarith only [hmain,(abs_le.mp hpert).1]

/-- Gronwall in the precise time class (15.21), from the dissipative inequality. -/
theorem zero_energy_of_1526 {T c C : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c)
    (E G g : ℝ → ℝ) (hac : AbsolutelyContinuousOnInterval E 0 T)
    (hg : MemLp g 2 (volume.restrict (Ioc 0 T))) (h₀ : E 0 = 0)
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hG : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ G t)
    (he : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      deriv E t + c*G t ≤ C*(1+(g t)^2)*E t) :
    ∀ t ∈ Icc 0 T, E t = 0 := by
  apply energy_zero_of_differential_bound hT E (fun t => C*(1+(g t)^2)) hac _ h₀ hn
  · filter_upwards [hG,he] with t ht he
    linarith only [mul_nonneg hc ht, he]
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact ((integrable_const (1 : ℝ)).add hg.integrable_sq).const_mul C


/-- The actual price current in (15.25); X is the gradient of the difference
and Z is the price gradient of the comparison density. -/
def priceCurrent {L : ℝ} (v : Shape L) (q Q a a₁ : ℝ) (π₁ π₂ X Z : Fibre L) : Fibre L :=
  let H := flux v q (q • π₁) - flux v q (q • π₂)
  let R := (tangent v π₁ - tangent v π₂) Z + (Q/q) • H
  a • tangent v π₁ X + (a • R + a₁ • H)

/-- Spatial right hand side of the energy identity for the actual two calibrated
fluxes. The constants work simultaneously for all time sections and all variance shapes. -/
theorem calibrated_dissipation_bound {L δ P q₀ a₀ A A₁ B s₀ D : ℝ}
    (hL : 0 < L) (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hq₀ : 0 < q₀) (ha₀ : 0 < a₀)
    (hs₀ : 0 < s₀)
    (hc : 0 < (1-δ)/(1+δ) - (1+δ)*δ*P*Real.sqrt L/(1-δ)^2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (ν : Measure ℝ) (v s d : Shape L),
      (∀ᵐ y ∂fibreMeasure L, v y ∈ Icc (1-δ) (1+δ)) →
      (∀ᵐ y ∂fibreMeasure L, s₀ ≤ s y) → (∀ᵐ y ∂fibreMeasure L, |d y| ≤ D) →
      ∀ (q Q a a₁ : ℝ → ℝ) (π₁ π₂ X Y Z : ℝ → Fibre L) (g : ℝ),
      (∀ᵐ x ∂ν, q₀ ≤ q x ∧ |Q x/q x| ≤ B ∧ a₀ ≤ a x ∧ |a x| ≤ A ∧ |a₁ x| ≤ A₁ ∧
        IsDensity (π₁ x) ∧ IsDensity (π₂ x) ∧ ‖π₁ x‖ ≤ P ∧ ‖π₂ x‖ ≤ P ∧
        (∫ y, (X x) y ∂fibreMeasure L) = 0 ∧ ‖Z x‖ ≤ g) →
      let u := fun x => q x • π₁ x - q x • π₂ x
      let J := fun x => priceCurrent v (q x) (Q x) (a x) (a₁ x) (π₁ x) (π₂ x) (X x) (Z x)
      let K := fun x => varianceMul s (Y x) + varianceMul d (u x)
      Integrable (fun x => ‖u x‖^2) ν → Integrable (fun x => ‖X x‖^2) ν →
      Integrable (fun x => ‖Y x‖^2) ν →
      Integrable (fun x => ⟪X x,J x⟫_ℝ + ⟪Y x,K x⟫_ℝ) ν →
      -(∫ x, ⟪X x,J x⟫_ℝ + ⟪Y x,K x⟫_ℝ ∂ν) +
        c*((∫ x, ‖X x‖^2 ∂ν) + ∫ x, ‖Y x‖^2 ∂ν) ≤ C*(1+g^2)*(∫ x, ‖u x‖^2 ∂ν) := by
  let α := a₀*((1-δ)/(1+δ) - (1+δ)*δ*P*Real.sqrt L/(1-δ)^2)
  have hα : 0 < α := mul_pos ha₀ hc
  obtain ⟨C,_,hprice⟩ := price_flux_pairing (A := A) (A₁ := A₁) (B := B) hL hδ hδ₁ hq₀ ha₀ hc
  let N := C^2/α+D^2/(2*s₀)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨min α s₀/2, N+1, by positivity, by positivity, ?_⟩
  intro ν v s d hv hs hd q Q a a₁ π₁ π₂ X Y Z g h u J K hu hX hY hJK
  have hb := energy_estimate_of_pairing (μ := ν) u X Y J K α s₀ C D g _ hα hs₀
    hu hX hY hJK rfl
    (h.mono (fun x ⟨hq,hQ,ha,hA,hA₁,h₁,h₂,hP₁,hP₂,hz,hg⟩ =>
      hprice v hv _ _ _ _ _ hq hQ ha hA hA₁ _ _ _ _ h₁ h₂ hP₁ hP₂ hz hg))
    (ae_of_all _ (fun x => factor_flux_pairing s d (u x) (Y x) hs hd))
  apply hb.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp only [N]; linarith : C^2/α+D^2/(2*s₀) ≤ N+1)
      (by positivity)) (integral_nonneg (fun _ => sq_nonneg _))


/-- The non-principal price current is square integrable in space-time with
only g in L² in time and an essential uniform bound on the spatial energy of u. -/
theorem remainder_spacetime_L2 {S Z E : Type*} [MeasurableSpace S] [MeasurableSpace Z]
    [NormedAddCommGroup E] (μ : Measure S) (ν : Measure Z) [IsFiniteMeasure μ] [SFinite ν]
    (R u : S × Z → E) (g : S → ℝ) (C M : ℝ)
    (hRm : AEStronglyMeasurable R (μ.prod ν)) (hu : MemLp u 2 (μ.prod ν)) (hg : MemLp g 2 μ)
    (hU : ∀ᵐ t ∂μ, (∫ x, ‖u (t,x)‖^2 ∂ν) ≤ M)
    (hR : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, ‖R (t,x)‖ ≤ C*(1+g t)*‖u (t,x)‖) : MemLp R 2 (μ.prod ν) := by
  let k := fun t => C*(1+g t)
  have hk : MemLp k 2 μ := ((memLp_const (1 : ℝ)).add hg).const_mul C
  have hbounded : ∀ᵐ t ∂μ, Integrable (fun x => ‖R (t,x)‖^2) ν ∧
      (∫ x, ‖R (t,x)‖^2 ∂ν) ≤ (k t)^2*M := by
    filter_upwards [(hu.integrable_norm_pow (by norm_num)).prod_right_ae,
      hRm.prodMk_left,hU,hR] with t hi hm hU hR
    have hh : ∀ᵐ x ∂ν, ‖R (t,x)‖^2 ≤ (k t)^2*‖u (t,x)‖^2 := hR.mono (fun x hx => by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
    have hright := hi.const_mul ((k t)^2)
    have hleft := hright.mono' (hm.norm.pow 2) (by simpa only [Pi.pow_apply,Real.norm_eq_abs,abs_pow,abs_norm] using hh)
    refine ⟨hleft, (integral_mono_ae hleft hright hh).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hU (sq_nonneg _)
  apply (memLp_two_iff_integrable_sq_norm hRm).mpr
  apply (integrable_prod_iff (hRm.norm.pow 2)).mpr
  refine ⟨hbounded.mono (fun _ h => h.1), ?_⟩
  simp only [Pi.pow_apply,Real.norm_eq_abs,abs_pow,abs_norm]
  apply (hk.integrable_sq.mul_const M).mono' (hRm.norm.pow 2).integral_prod_right'
  filter_upwards [hbounded] with t ht
  change ‖∫ x, ‖R (t,x)‖^2 ∂ν‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact ht.2

end LSV.CommonMarginal

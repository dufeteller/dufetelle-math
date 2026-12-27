/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Lemma156
import LSV.ScalarWeakBridge
import Foundations.Analysis.WeakDerivativeSections

/-! The price derivative of the normalized flux on the periodic lift, tested against
continuous linear functionals on the factor fibre. -/

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace LSV.CommonMarginal

private theorem continuous_of_ac {F : ℝ → ℝ}
    (h : ∀ a b, AbsolutelyContinuousOnInterval F a b) : Continuous F := by
  apply continuous_iff_continuousAt.2
  intro x
  have hn : uIcc (x-1) (x+1) ∈ 𝓝 x := by
    rw [uIcc_of_le (by linarith)]
    exact Icc_mem_nhds (by linarith) (by linarith)
  exact ((h _ _).continuousOn x (mem_of_mem_nhds hn)).continuousAt hn

private theorem ac_rep {f D : ℝ → ℝ} (h : HasWeakScalarDerivative f D) :
    ∃ F, f =ᵐ[volume] F ∧ (∀ a b, AbsolutelyContinuousOnInterval F a b) ∧
      ∀ᵐ x ∂volume, HasDerivAt F (D x) x := by
  obtain ⟨c, he, hac, _⟩ := weak_derivative_has_ac_representative f D h.1 h.2.1
    (fun β hs hc => h.2.2 ⟨β, hs, hc⟩)
  exact ⟨_, he, hac, (LocallyIntegrable.ae_hasDerivAt_integral h.2.1).mono
    (fun _ hx => (hx 0).const_add c)⟩

private theorem weak_of_ac_rep {f D F : ℝ → ℝ} (he : f =ᵐ[volume] F)
    (hac : ∀ a b, AbsolutelyContinuousOnInterval F a b)
    (hd : ∀ᵐ x ∂volume, HasDerivAt F (D x) x) : HasWeakScalarDerivative f D := by
  have hd' := hd.mono (fun _ hx => hx.deriv)
  refine ⟨(continuous_of_ac hac).locallyIntegrable.congr he.symm, ?_, ?_⟩
  · intro x
    refine ⟨Ioc (x-1) (x+1), Ioc_mem_nhds (by linarith) (by linarith), ?_⟩
    exact ((hac (x-1) (x+1)).intervalIntegrable_deriv.1).congr (ae_restrict_of_ae hd')
  · intro β
    rw [ac_weak_derivative_test hac hd' β β.property.1 β.property.2]
    congr 1
    exact integral_congr_ae (he.symm.mono (fun x hx => congrArg (· * deriv (β : ℝ → ℝ) x) hx))

private theorem ac_inv {F : ℝ → ℝ} {a b d : ℝ} (h : AbsolutelyContinuousOnInterval F a b)
    (hd : 0 < d) (hb : ∀ x, d ≤ F x) :
    AbsolutelyContinuousOnInterval (fun x => (F x)⁻¹) a b := by
  obtain ⟨C, hC⟩ := h.exists_bound
  have hs : ContDiffOn ℝ 1 (fun z : ℝ => z⁻¹) (Icc d C) :=
    contDiffOn_id.inv (fun x hx => (hd.trans_le hx.1).ne')
  obtain ⟨K, hK⟩ := hs.exists_lipschitzOnWith (by norm_num) (convex_Icc d C) isCompact_Icc
  apply hK.comp_absolutelyContinuousOnInterval _ h
  exact fun x hx => ⟨hb _, (le_abs_self _).trans (hC x hx)⟩

/-- Weak x derivative on the periodic lift, in duality with the whole L² factor fibre. -/
def HasWeakFibreDerivative {L : ℝ} (p D : ℝ → Fibre L) : Prop :=
  ∀ ℓ : Fibre L →L[ℝ] ℝ, HasWeakScalarDerivative (fun x => ℓ (p x)) (fun x => ℓ (D x))

/-- (15.23). Both scalar factors in the quotient are differentiated on their
absolutely continuous representatives. No x-derivative of the Borel variance occurs. -/
theorem weak_flux_price_derivative {L δ q₀ : ℝ} (v : Shape L)
    (hδ : δ < 1) (hq₀ : 0 < q₀)
    (hv : ∀ᵐ y ∂fibreMeasure L, v y ∈ Icc (1-δ) (1+δ))
    (p D π : ℝ → Fibre L) (q Q : ℝ → ℝ)
    (hp : HasWeakFibreDerivative p D) (hq : HasWeakScalarDerivative q Q)
    (hf : ∀ᵐ x ∂volume, q₀ ≤ q x ∧ IsDensity (π x) ∧ p x = q x • π x) :
    HasWeakFibreDerivative (fun x => flux v (q x) (p x))
      (fun x => tangent v (π x) (D x) + (Q x/q x) • flux v (q x) (p x)) := by
  intro ℓ
  obtain ⟨N, heN, hN, hdN⟩ := ac_rep (hp (ℓ.comp (varianceMul v)))
  obtain ⟨B, heB, hB, hdB⟩ := ac_rep (hp (moment v))
  obtain ⟨S, heS, hS, hdS⟩ := ac_rep hq
  let d := q₀*(1-δ)
  have hd : 0 < d := mul_pos hq₀ (by linarith)
  have hlow : ∀ᵐ x ∂volume, d ≤ B x := by
    filter_upwards [heB, hf] with x hx h
    change moment v (p x) = B x at hx
    rw [← hx, h.2.2, map_smul, smul_eq_mul]
    exact mul_le_mul h.1 (moment_bounds v (π x) h.2.1 hv).1 (by linarith) (hq₀.le.trans h.1)
  have hBc := continuous_of_ac hB
  have hb : ∀ x, d ≤ B x := by
    have hh := Measure.eq_of_ae_eq (μ := volume)
      (hlow.mono (fun x hx => (max_eq_left hx).symm)) hBc (hBc.max continuous_const)
    exact fun x => (congrFun hh x) ▸ le_max_right (B x) d
  apply weak_of_ac_rep (F := fun x => (S x * (B x)⁻¹) * N x)
  · filter_upwards [heS, heB, heN] with x hs hb hn
    simp only [flux, map_smul, smul_eq_mul, div_eq_mul_inv]
    change ℓ (varianceMul v (p x)) = N x at hn
    change moment v (p x) = B x at hb
    change q x = S x at hs
    rw [hs, hb, hn]
  · intro a b
    exact ((hS a b).fun_mul (ac_inv (hB a b) hd hb)).fun_mul (hN a b)
  · filter_upwards [hdS, hdB, hdN, heS, heB, heN, hf] with x hs hB' hn es eb en h
    have hpos := (hd.trans_le (hb x)).ne'
    have hchain := (hs.mul (hB'.inv hpos)).mul hn
    convert hchain using 1
    change q x = S x at es
    change moment v (p x) = B x at eb
    change ℓ (varianceMul v (p x)) = N x at en
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← es, ← eb, ← en, h.2.2]
    have hq' := (hq₀.trans_le h.1).ne'
    have hM : moment v (π x) ≠ 0 :=
      (lt_of_lt_of_le (by linarith : 0 < 1-δ) (moment_bounds v (π x) h.2.1 hv).1).ne'
    simp only [flux, tangent, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_sub, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]
    field_simp
    ring


/-- The two density derivatives split into a principal term and (15.24).
Only the derivative of the second density enters the remainder. -/
theorem weak_flux_difference {L : ℝ} (v : Shape L) (q Q : ℝ → ℝ)
    (p₁ p₂ π₁ π₂ D₁ D₂ : ℝ → Fibre L)
    (h₁ : HasWeakFibreDerivative (fun x => flux v (q x) (p₁ x))
      (fun x => tangent v (π₁ x) (D₁ x) + (Q x/q x) • flux v (q x) (p₁ x)))
    (h₂ : HasWeakFibreDerivative (fun x => flux v (q x) (p₂ x))
      (fun x => tangent v (π₂ x) (D₂ x) + (Q x/q x) • flux v (q x) (p₂ x))) :
    let H := fun x => flux v (q x) (p₁ x) - flux v (q x) (p₂ x)
    HasWeakFibreDerivative H (fun x => tangent v (π₁ x) (D₁ x-D₂ x) +
      ((tangent v (π₁ x)-tangent v (π₂ x)) (D₂ x) + (Q x/q x) • H x)) := by
  intro H ℓ
  obtain ⟨A, heA, ha, hdA⟩ := ac_rep (h₁ ℓ)
  obtain ⟨B, heB, hb, hdB⟩ := ac_rep (h₂ ℓ)
  apply weak_of_ac_rep (F := fun x => A x - B x)
  · filter_upwards [heA, heB] with x hx hy using (map_sub ℓ _ _).trans (congrArg₂ (· - ·) hx hy)
  · exact fun a b => (ha a b).sub (hb a b)
  · filter_upwards [hdA, hdB] with x hx hy
    convert hx.sub hy using 1
    simp only [H, sub_apply, map_add, map_sub, smul_sub]
    abel

/-- Uniform fibre remainder bound with the actual second derivative norm. -/
theorem flux_remainder_bound {L δ P q₀ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ)
    (hδ₁ : δ < 1) (hq₀ : 0 < q₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Shape L),
      (∀ᵐ y ∂fibreMeasure L, v y ∈ Icc (1-δ) (1+δ)) →
      ∀ (q Q : ℝ), q₀ ≤ q → ∀ π₁ π₂ z : Fibre L,
      IsDensity π₁ → IsDensity π₂ → ‖π₁‖ ≤ P → ‖π₂‖ ≤ P →
      let u := q • π₁ - q • π₂
      let H := flux v q (q • π₁) - flux v q (q • π₂)
      ‖(tangent v π₁-tangent v π₂) z + (Q/q) • H‖ ≤
        (C * ‖z‖ + |Q/q| * fluxBound δ P L) * ‖u‖ := by
  obtain ⟨C, hC⟩ := lemma156_comparison (P := P) hL hδ hδ₁ hq₀
  refine ⟨|C|, abs_nonneg _, ?_⟩
  intro v hv q Q hq π₁ π₂ z h₁ h₂ hP₁ hP₂ u H
  obtain ⟨_, _, hT, hH, _⟩ := hC v hv q hq π₁ π₂ h₁ h₂ hP₁ hP₂
  have ht := ((tangent v π₁ - tangent v π₂).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (hT.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (norm_nonneg u))) (norm_nonneg z))
  have hh := mul_le_mul_of_nonneg_left hH (abs_nonneg (Q/q))
  calc
    _ ≤ ‖(tangent v π₁ - tangent v π₂) z‖ + ‖(Q/q) • H‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_smul, Real.norm_eq_abs]; linarith only [ht, hh]


/-- Scalar testing follows from the usual Bochner-valued weak derivative identity. -/
theorem weak_fibre_derivative_of_integral {L : ℝ} (p D : ℝ → Fibre L)
    (hp : LocallyIntegrable p volume) (hD : LocallyIntegrable D volume)
    (hw : ∀ β : scalarCompactTests, (∫ x, β x • D x) =
      -(∫ x, deriv (β : ℝ → ℝ) x • p x)) : HasWeakFibreDerivative p D := by
  intro ℓ
  refine ⟨fun x => ℓ.integrableAtFilter_comp (hp x), fun x => ℓ.integrableAtFilter_comp (hD x), ?_⟩
  intro β
  have he := congrArg ℓ (hw β)
  rw [map_neg, ← ℓ.integral_comp_comm (hD.integrable_smul_left_of_hasCompactSupport
    β.property.1.continuous β.property.2), ← ℓ.integral_comp_comm
    (hp.integrable_smul_left_of_hasCompactSupport (β.property.1.continuous_deriv (by simp))
      β.property.2.deriv)] at he
  simpa only [map_smul, smul_eq_mul, mul_comm] using he

/-- (15.22). Equality of the marginal densities implies equality of their weak
price derivatives after factor integration. -/
theorem derivative_mass_difference_zero {L : ℝ} (p₁ p₂ D₁ D₂ : ℝ → Fibre L)
    (h₁ : HasWeakFibreDerivative p₁ D₁) (h₂ : HasWeakFibreDerivative p₂ D₂)
    (he : ∀ᵐ x ∂volume,
      (∫ y, (p₁ x) y ∂fibreMeasure L) = ∫ y, (p₂ x) y ∂fibreMeasure L) :
    ∀ᵐ x ∂volume, (∫ y, (D₁ x-D₂ x) y ∂fibreMeasure L) = 0 := by
  let ℓ := innerSL ℝ (Lp.const 2 (fibreMeasure L) (1 : ℝ))
  have hm (z : Fibre L) : ℓ z = ∫ y, z y ∂fibreMeasure L := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 (fibreMeasure L) (1 : ℝ)] with y hy
    change z y * (Lp.const 2 (fibreMeasure L) (1 : ℝ)) y = z y
    rw [hy]; exact mul_one _
  obtain ⟨F, heF, hF, hdF⟩ := ac_rep (h₁ ℓ)
  obtain ⟨G, heG, hG, hdG⟩ := ac_rep (h₂ ℓ)
  have heq : F = G := Measure.eq_of_ae_eq (μ := volume) (by
    filter_upwards [heF, heG, he] with x hf hg hh
    exact hf.symm.trans ((hm _).trans (hh.trans ((hm _).symm.trans hg))))
    (continuous_of_ac hF) (continuous_of_ac hG)
  subst G
  filter_upwards [hdF,hdG] with x hf hg
  rw [← hm, map_sub, hf.unique hg, sub_self]

end LSV.CommonMarginal

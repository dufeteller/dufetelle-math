/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRelativeMomentExpansion

/-! The relative price profiles for a perturbed second moment. -/

open Metric

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

private theorem marked_moment_analytic_and_deriv
    {V X Y Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (k : X →L[ℝ] Y) (L : Z →L[ℝ] Y) (B : Z →L[ℝ] X →L[ℝ] Y)
    (M : V →L[ℝ] Z) (U : V →L[ℝ] X) :
    let g (x : V) := k (U x) + (L (M x) + B (M x) (U x))
    AnalyticAt ℝ g 0 ∧ HasFDerivAt g (k.comp U + L.comp M) 0 ∧ g 0 = 0 := by
  intro g
  have ha : AnalyticAt ℝ (fun x => B (M x) (U x)) 0 :=
    (B.analyticAt_bilinear ((M.prod U) 0)).comp ((M.prod U).analyticAt 0)
  have hd : HasFDerivAt (fun x => B (M x) (U x)) (0 : V →L[ℝ] Y) 0 := by
    simpa only [map_zero,ContinuousLinearMap.zero_comp,add_zero] using!
      ((B.comp M).hasFDerivAt (x := 0)).clm_apply U.hasFDerivAt
  refine ⟨((k.comp U).analyticAt 0).add (((L.comp M).analyticAt 0).add ha),?_,by simp [g]⟩
  simpa only [add_zero] using!
    (k.comp U).hasFDerivAt.add ((L.comp M).hasFDerivAt.add hd)

private theorem marked_bounds {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : V → F) (d : V →L[ℝ] F) (c : F) (ha : AnalyticAt ℝ f 0)
    (hd : HasFDerivAt f d 0) (h₀ : f 0 = c) {s : ℝ} (hs : 0 < s) :
    let R (x : V) := f x - c - d x
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ r ≤ s ∧
      (∀ x ∈ ball (0 : V) r, ‖R x‖ ≤ C*‖x‖^2) ∧
      ∀ x ∈ ball (0 : V) r, ∀ y ∈ ball (0 : V) r,
        ‖R x-R y‖ ≤ C*max ‖x‖ ‖y‖*‖x-y‖ := by
  intro R
  obtain ⟨r,C,hr,hC,h⟩ := exists_analytic_taylorRemainder_difference_le f 0 ha
  have hR : ∀ x ∈ ball (0 : V) r, ∀ y ∈ ball (0 : V) r,
      ‖R x-R y‖ ≤ C*max ‖x‖ ‖y‖*‖x-y‖ := by
    simpa only [R,h₀,hd.fderiv,sub_zero] using h
  have hz : R 0 = 0 := by simp [R,h₀]
  have hb : ball (0 : V) (min r s) ⊆ ball 0 r := ball_subset_ball (min_le_left r s)
  refine ⟨min r s,C,lt_min hr hs,hC,min_le_right _ _,?_,fun x hx y hy => hR x (hb hx) y (hb hy)⟩
  intro x hx
  have Hx := hR x (hb hx) 0 (mem_ball_self hr)
  rw [hz,sub_zero,norm_zero,max_eq_left (norm_nonneg x),sub_zero] at Hx
  simpa only [mul_assoc,← pow_two] using Hx

variable {X Y Z Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : PointwiseBanachAlgebraData Y Ω) (p k : X →L[ℝ] Y)
    (L : Z →L[ℝ] Y) (B : Z →L[ℝ] X →L[ℝ] Y) [CompleteSpace Y]

local notation "A" => PointwiseBanachAlgebra D
local notation "E" => (A × Z × X)
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)
local notation "ιY" => PointwiseBanachAlgebra.ofBaseCLM D
local notation "H" => ContinuousLinearMap.fst ℝ A (Z × X)
local notation "M" => (ContinuousLinearMap.fst ℝ Z X).comp (ContinuousLinearMap.snd ℝ A (Z × X))
local notation "U" => (ContinuousLinearMap.snd ℝ Z X).comp (ContinuousLinearMap.snd ℝ A (Z × X))
local notation "P" => (ιY).comp (p.comp U)
local notation "K" => (ιY).comp (k.comp U + L.comp M)
local notation "QH" => ContinuousLinearMap.fst ℝ A (A × A)
local notation "QP" => (ContinuousLinearMap.fst ℝ A A).comp (ContinuousLinearMap.snd ℝ A (A × A))
local notation "QK" => (ContinuousLinearMap.snd ℝ A A).comp (ContinuousLinearMap.snd ℝ A (A × A))

private theorem relative_price_zero [Nonempty Ω] :
    cirRelativeFluxProfiles 0 QH QP QK 0 = (1,1) := by
  have h := (hasCIRRelativePriceExpansion D).2.2.1 0 (by simp)
  apply Prod.ext
  · apply PointwiseBanachAlgebra.ext_eval
    intro t
    simpa using (h t).2.1
  · apply PointwiseBanachAlgebra.ext_eval
    intro t
    simpa using (h t).2.2

private theorem marked_price_pos [Nonempty Ω] (x : A × A × A) (hx : ‖x‖ < 1) (t : Ω) :
    0 < 1 + ev t x.1 ∧ 0 < 1 + ev t x.2.1 ∧ 0 < 1 + ev t x.2.2 := by
  have h₂ := (norm_snd_le x).trans_lt hx
  have pos := (hasPointwiseUnitSeries D).2.2
  exact ⟨(pos _ ((norm_fst_le x).trans_lt hx) t).1,
    (pos _ ((norm_fst_le x.2).trans_lt h₂) t).1,
    (pos _ ((norm_snd_le x.2).trans_lt h₂) t).1⟩

/-- The extra moment combines the first-order change of the mark with its
interaction with the state. The same ball controls all three positive factors
and both remainder estimates in the product norm. -/
def HasCIRMarkedRelativeExpansion : Prop :=
  let g (x : E) := k x.2.2 + (L x.2.1 + B x.2.1 x.2.2)
  let J (x : E) := (x.1, ιY (p x.2.2), ιY (g x))
  let f := cirRelativeFluxProfiles 0 QH QP QK ∘ J
  let S := H + P - K
  let d := S.prod ((1/2 : ℝ) • S)
  let R (x : E) := f x - (1,1) - d x
  AnalyticAt ℝ f 0 ∧ HasFDerivAt f d 0 ∧
  ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
    (∀ x ∈ ball (0 : E) r, ∀ t : Ω,
      let q := (1 + ev t x.1) * (1 + D.eval (p x.2.2) t) / (1 + D.eval (g x) t)
      0 < 1 + ev t x.1 ∧ 0 < 1 + D.eval (p x.2.2) t ∧ 0 < 1 + D.eval (g x) t ∧
      0 < q ∧ ev t (f x).1 = q ∧ ev t (f x).2 = Real.sqrt q) ∧
    (∀ x ∈ ball (0 : E) r, ‖R x‖ ≤ C*‖x‖^2) ∧
    ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball (0 : E) r,
      ‖R x-R y‖ ≤ C*max ‖x‖ ‖y‖*‖x-y‖

/-- Composing the relative profiles with the marked second moment adds only
the linear response of the reference state to the first variation. -/
theorem hasCIRMarkedRelativeExpansion [Nonempty Ω] :
    HasCIRMarkedRelativeExpansion D p k L B := by
  unfold HasCIRMarkedRelativeExpansion
  intro g J f S d R
  let J' : E →L[ℝ] (A × A × A) := ContinuousLinearMap.prod H (ContinuousLinearMap.prod P K)
  obtain ⟨ha,hg,h₀⟩ := marked_moment_analytic_and_deriv k L B M U
  have ha' : AnalyticAt ℝ g 0 := ha
  have hg' : HasFDerivAt g (k.comp U + L.comp M) 0 := hg
  have h₀' : g 0 = 0 := h₀
  have hJ : AnalyticAt ℝ J 0 :=
    ((H).analyticAt 0).prod (((P).analyticAt 0).prod (((ιY).analyticAt (g 0)).comp ha'))
  have hJ' : HasFDerivAt J J' 0 :=
    (H).hasFDerivAt.prodMk ((P).hasFDerivAt.prodMk ((ιY).hasFDerivAt.comp 0 hg'))
  have hJ₀ : J 0 = 0 := by simp [J,h₀']
  have h := hasCIRRelativePriceExpansion D
  have hA := h.1
  have hD := h.2.1
  rw [← hJ₀] at hA hD
  have hfa : AnalyticAt ℝ f 0 := hA.comp hJ
  have hfd : HasFDerivAt f d 0 := hD.comp 0 hJ'
  have hf₀ : f 0 = (1,1) := by
    rw [show f 0 = cirRelativeFluxProfiles 0 QH QP QK (J 0) from rfl, hJ₀]
    exact relative_price_zero D
  obtain ⟨s,hs,hb⟩ := Metric.continuousAt_iff.mp hJ.continuousAt 1 zero_lt_one
  obtain ⟨r,C,hr,hC,hrs,hQ,hR⟩ := marked_bounds f d (1,1) hfa hfd hf₀ hs
  refine ⟨hfa,hfd,r,C,hr,hC,?_,hQ,hR⟩
  intro x hx t
  have hx' : ‖J x‖ < 1 := by
    simpa only [hJ₀,dist_zero_right] using hb ((mem_ball.mp hx).trans_le hrs)
  obtain ⟨h₁,h₂,h₃⟩ := marked_price_pos D (J x) hx' t
  exact ⟨h₁,h₂,h₃,h.2.2.1 (J x) hx' t⟩

end DufetelleMath.MathematicalFinance.BanachLSV

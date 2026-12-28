/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.SmoothVarianceClockConditionalTerminalFlow
import DufetelleMath.MathematicalFinance.GaussianFixingsRecursiveIdentification

/-! Smooth conditional representations of physical Lamperti fixing paths. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

/-- Cell paths satisfying the reserved Lamperti equations on a physical
control segment are represented by a single smooth measurable family of
terminal transports. The same background and reserves serve along the line. -/
theorem exists_smooth_lamperti_fixing_representation
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (μ : Measure Ω) (n : ℕ)
    (ξ : Ω → E) (G : Ω → Fin n → ℝ) (X : ℝ → Ω → Fin n → ℝ)
    (T : ℕ → ℝ) (hT : ∀ j, 0 ≤ T j)
    (u input : (j : ℕ) → ℝ → E × (Fin j → ℝ) → C(Icc (0 : ℝ) (T j),ℝ))
    (q V : (j : ℕ) → E × (Fin j → ℝ) → C(Icc (0 : ℝ) (T j),ℝ))
    (huM : ∀ j, Measurable (Function.uncurry (u j)))
    (hiM : ∀ j, Measurable (Function.uncurry (input j)))
    (hqM : ∀ j, Measurable (q j)) (hVM : ∀ j, Measurable (V j))
    (huC : ∀ j e, ContDiff ℝ 3 (fun t => u j t e))
    (hiC : ∀ j e, ContDiff ℝ 3 (fun t => input j t e))
    {a : ℝ → ℝ} (ha : ContDiff ℝ 3 a)
    {L K B S C lo hi : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hSign : ∀ z, 0 ≤ deriv a z ∧ deriv a z ≤ S)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|)
    (hLip' : ∀ x y, |deriv a x-deriv a y| ≤ K*|x-y|) (hBound : ∀ x, |a x| ≤ B)
    (hu : ∀ j t e r, lo ≤ u j t e r ∧ u j t e r ≤ hi)
    (hq : ∀ j e r, 0 ≤ q j e r) (hV : ∀ j e r, 0 ≤ V j e r)
    (hDamp : ∀ j t e r, (u j t e r)^2*V j e r*S ≤ C*q j e r) :
    let cl := fun j => projIcc 0 (T j) (hT j)
    let A := fun j e => ∫ r in (0 : ℝ)..T j,q j e (cl j r)
    let D := fun j t e (s : Icc (0 : ℝ) (T j)) =>
      (∫ r in (0 : ℝ)..s.val,u j t e (cl j r)*q j e (cl j r))/Real.sqrt (A j e)
    let state := fun t w (i : Fin n) => (ξ w,fun j : Fin i.val => X t w ⟨j.val,j.isLt.trans i.isLt⟩)
    (∀ j e, 0 < A j e) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ w ∂μ, ∀ i : Fin n, ∃ P : C(Icc (0 : ℝ) (T i.val),ℝ),
      X t w i = P ⟨T i.val,hT i.val,le_rfl⟩ ∧
      ∀ s, P s = input i.val t (state t w i) s+G w i*D i.val t (state t w i) s-
        ∫ r in (0 : ℝ)..s.val,(u i.val t (state t w i) (cl i.val r))^2*
          V i.val (state t w i) (cl i.val r)*a (P (cl i.val r))) →
    ∃ (F : ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ ≃o ℝ)
      (J : ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
      (Z : (j : ℕ) → ℝ → E × (Fin j → ℝ) → ℝ → C(Icc (0 : ℝ) (T j),ℝ)),
    (∀ j t e g s, Z j t e g s = input j t e s+g*D j t e s-
      ∫ r in (0 : ℝ)..s.val,(u j t e (cl j r))^2*V j e (cl j r)*a (Z j t e g (cl j r))) ∧
    (∀ t e j x g, F t e j x g = Z j t (e,x) g ⟨T j,hT j,le_rfl⟩ ∧
      HasDerivAt (F t e j x) (J t e j x g) g ∧
      lo*Real.sqrt (A j (e,x))/(1+C*A j (e,x)) ≤ J t e j x g ∧ J t e j x g ≤ hi*Real.sqrt (A j (e,x))) ∧
    (∀ j, Measurable (fun z : (ℝ × E × (Fin j → ℝ)) × ℝ => F z.1.1 z.1.2.1 j z.1.2.2 z.2)) ∧
    (∀ e j x, ContDiff ℝ 3 (fun z : ℝ × ℝ => F z.1 e j x z.2)) ∧
    (∀ j e, ContDiff ℝ 3 (fun z : ℝ × ℝ => Z j z.1 e z.2)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, X t =ᵐ[μ] fun w => gaussianTerminalFixings (F t (ξ w)) n (G w)) := by
  intro cl A D state hA hPath
  have hFamilies (j : ℕ) := exists_smooth_measurable_varianceClock_reserved_terminal_family (hT j)
    (u j) (input j) (q j) (V j) (huM j) (hiM j) (hqM j) (hVM j) (huC j) (hiC j) ha
    hL hK hB hC hlo hhi hSign hLip hLip' hBound (hu j) (hq j) (hV j) (hDamp j) (hA j)
  choose F J Z hZE hJ hZm hFm hJm hZC hFC using hFamilies
  let f := fun t e j x => F j (t,(e,x))
  let jac := fun t e j x => J j (t,(e,x))
  let path := fun j t e g => Z j (t,e) g
  refine ⟨f,jac,path,fun j t e g s => hZE j t e g s,fun t e j x g => hJ j t (e,x) g,
    fun j => hFm j,fun e j x => hFC j (e,x),fun j e => hZC j e,?_⟩
  intro t ht
  filter_upwards [hPath t ht] with w hw
  apply gaussianTerminalFixings_eq_of_recursion
  intro i
  obtain ⟨P,hP,hPE⟩ := hw i
  let e := state t w i
  let b : C(Icc (0 : ℝ) (T i.val),ℝ) := ⟨D i.val t e,by
    have hm : Continuous (fun s => u i.val t e (cl i.val s)*q i.val e (cl i.val s)) :=
      ((((u i.val t e).continuous).comp continuous_projIcc).mul
        (((q i.val e).continuous).comp continuous_projIcc))
    exact ((intervalIntegral.continuous_primitive (fun x y => hm.intervalIntegrable x y) 0).div_const _).comp
      continuous_subtype_val⟩
  let inp := input i.val t e+G w i • b
  let weight := (u i.val t e)^2*V i.val e
  have hDa (z : ℝ) : HasDerivAt a (deriv a z) z := ((ha.differentiable (by norm_num)) z).hasDerivAt
  have he := eq_dissipative_lamperti_paths (hT i.val) inp weight P (path i.val t e (G w i))
    hDa (ha.continuous_deriv (by norm_num)) (fun z => (hSign z).1)
    (fun r => mul_nonneg (sq_nonneg _) (hV i.val e r)) hPE (hZE i.val t e (G w i))
  rw [hP,he]
  exact (hJ i.val t e (G w i)).1.symm

end DufetelleMath.MathematicalFinance

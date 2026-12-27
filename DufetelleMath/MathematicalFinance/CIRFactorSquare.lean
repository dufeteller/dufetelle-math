/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorDirections
import DufetelleMath.MathematicalFinance.CIRFactorDiffusionIncrement
import Foundations.Analysis.ObservedBilinear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

/-! The exact square-volatility substitution on the space of factor directions. -/

open Set
open scoped ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirFactorDirections T : Type)
local notation "E" => cirFactorDirectionE
local notation "B" => cirFactorDirectionB
local notation "D" => cirFactorDirectionD

private noncomputable def factorObs (i : Θ × ℝ) (p : V) : ℝ × ℝ :=
  (E p i.1 i.2, B p i.1 i.2)

private theorem factorObs_linear (i : Θ × ℝ) : IsLinearMap ℝ (factorObs i) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

private theorem factorObs_ext (p q : V) (h : ∀ i, factorObs i p = factorObs i q) : p = q := by
  have he (t : Θ) : E p t = E q t := funext fun y => congrArg Prod.fst (h (t,y))
  apply Subtype.ext
  apply lp.ext
  funext ⟨i,t,y⟩
  fin_cases i
  · exact congrFun (he t) y
  · exact congrArg Prod.snd (h (t,y))
  · change D p t y = D q t y
    rw [cirFactorDirectionD_eq,cirFactorDirectionD_eq,he]

private theorem factorProjection_value (p : V) :
    ∃ q : V, ‖q‖ ≤ 1 * ‖p‖ ∧ ∀ i, factorObs i q = (E p i.1 i.2, 0) := by
  have hp := cirFactorDirections_spec p
  have hz : IsCIRFactorCoefficient (T := T) (fun _ _ => 0) ‖p‖ :=
    (IsCIRFactorCoefficient.const 0).mono (norm_zero.le.trans (norm_nonneg p))
  obtain ⟨q,hq,h⟩ := exists_cirFactorDirection hp.1 hz hp.2.2.1 hp.2.2.2.1
  refine ⟨q,hq.trans_eq (one_mul _).symm,?_⟩
  rintro ⟨t,y⟩
  rcases lt_or_ge 0 y with hy | hy
  · exact Prod.ext (h t y hy).1 (h t y hy).2.1
  · exact Prod.ext ((q.property.2.2.2.2 0 t y hy).trans (p.property.2.2.2.2 0 t y hy).symm)
      (q.property.2.2.2.2 1 t y hy)

private theorem factorE_differentiable (p : V) (t : Θ) (y : ℝ) (hy : 0 < y) :
    DifferentiableAt ℝ (E p t) y :=
  ((((cirFactorDirections_spec p).1.smooth t) y hy).contDiffAt
    (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)

private theorem factorProduct_value (p q : V) :
    ∃ r : V, ‖r‖ ≤ 2*‖p‖*‖q‖ ∧
      ∀ i, factorObs i r = (E p i.1 i.2 * E q i.1 i.2, 0) := by
  obtain ⟨hp,_,hpd,hpc,_⟩ := cirFactorDirections_spec p
  obtain ⟨hq,_,hqd,hqc,_⟩ := cirFactorDirections_spec q
  let f (t : Θ) (y : ℝ) := E p t y * E q t y
  have hd (t : Θ) (y : ℝ) (hy : 0 < y) : y * deriv (f t) y =
      (y * deriv (E p t) y) * E q t y + E p t y * (y * deriv (E q t) y) := by
    unfold f
    rw [deriv_fun_mul (factorE_differentiable p t y hy) (factorE_differentiable q t y hy),
      mul_add,← mul_assoc,mul_left_comm y (E p t y)]
  have he : IsCIRFactorCoefficient f (2*‖p‖*‖q‖) :=
    (hp.mul hq).mono (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (norm_nonneg _) one_le_two) (norm_nonneg _))
  have hz : IsCIRFactorCoefficient (T := T) (fun _ _ => 0) (2*‖p‖*‖q‖) :=
    (IsCIRFactorCoefficient.const 0).mono (norm_zero.le.trans he.nonneg)
  have hb (t : Θ) (y : ℝ) (hy : 0 < y) : ‖y*deriv (f t) y‖ ≤ 2*‖p‖*‖q‖ := by
    rw [hd t y hy,two_mul,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul _ _).le.trans (mul_le_mul (hpd t y hy) (hq.bound t y hy)
        (norm_nonneg _) (norm_nonneg _))
    · exact (norm_mul _ _).le.trans (mul_le_mul (hp.bound t y hy) (hqd t y hy)
        (norm_nonneg _) (norm_nonneg _))
  have hc (y : ℝ) (hy : 0 < y) : Continuous (fun t => y*deriv (f t) y) :=
    (((hpc y hy).mul (hq.time y hy)).add ((hp.time y hy).mul (hqc y hy))).congr
      fun t => (hd t y hy).symm
  obtain ⟨r,hr,h⟩ := exists_cirFactorDirection he hz hb hc
  refine ⟨r,hr,?_⟩
  rintro ⟨t,y⟩
  rcases lt_or_ge 0 y with hy | hy
  · exact Prod.ext (h t y hy).1 (h t y hy).2.1
  · have h₀ : E p t y * E q t y = 0 :=
      (congrArg (· * E q t y) (p.property.2.2.2.2 0 t y hy)).trans (zero_mul _)
    exact Prod.ext ((r.property.2.2.2.2 0 t y hy).trans h₀.symm) (r.property.2.2.2.2 1 t y hy)

private theorem factorPolynomial_analyticAt {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : W →L[ℝ] W) (F : W →L[ℝ] W →L[ℝ] W) (a b : ℝ) (p : W) :
    AnalyticAt ℝ (fun q => q + a • L q + b • F q q) p := by
  let I := ContinuousLinearMap.id ℝ W
  have hf : AnalyticAt ℝ (fun q : W => F q q) p :=
    (F.analyticAt_bilinear ((I.prod I) p)).comp ((I.prod I).analyticAt p)
  exact ((I.analyticAt p).add ((L.analyticAt p).const_smul (c := a))).add
    (hf.const_smul (c := b))

private theorem observedFactorPolynomial {W I : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (o : I → W → ℝ × ℝ) (ho : ∀ i, IsLinearMap ℝ (o i))
    (hExt : ∀ p q, (∀ i, o i p = o i q) → p = q)
    (hL : ∀ p : W, ∃ r : W, ‖r‖ ≤ 1 * ‖p‖ ∧ ∀ i, o i r = ((o i p).1,0))
    (hF : ∀ p q : W, ∃ r : W, ‖r‖ ≤ 2 * ‖p‖ * ‖q‖ ∧
      ∀ i, o i r = ((o i p).1 * (o i q).1,0)) :
    ∃ f : ℝ → W → W, (∀ ξ p, AnalyticAt ℝ (f ξ) p) ∧
      ∀ ξ p i, o i (f ξ p) = (ξ^2 * ((o i p).1 + (o i p).1^2/2), (o i p).2) := by
  let l (i : I) (p : W) : ℝ × ℝ := ((o i p).1,0)
  let m (i : I) (p q : W) : ℝ × ℝ := ((o i p).1 * (o i q).1,0)
  have hl (i : I) : IsLinearMap ℝ (l i) := by
    constructor
    · intro p q
      simp only [l,(ho i).map_add,Prod.fst_add,Prod.mk_add_mk,add_zero]
    · intro c p
      simp only [l,(ho i).map_smul,Prod.smul_fst,Prod.smul_mk,smul_zero]
  have hm₁ (i : I) (q : W) : IsLinearMap ℝ (fun p => m i p q) := by
    constructor
    · intro p p'
      simp only [m,(ho i).map_add,Prod.fst_add,Prod.mk_add_mk,add_zero,add_mul]
    · intro c p
      simp only [m,(ho i).map_smul,Prod.smul_fst,Prod.smul_mk,mul_zero,smul_eq_mul,mul_assoc]
  have hm₂ (i : I) (p : W) : IsLinearMap ℝ (m i p) := by
    constructor
    · intro q q'
      simp only [m,(ho i).map_add,Prod.fst_add,Prod.mk_add_mk,add_zero,mul_add]
    · intro c q
      simp only [m,(ho i).map_smul,Prod.smul_fst,Prod.smul_mk,mul_zero,smul_eq_mul,
        mul_left_comm (o i p).1 c]
  obtain ⟨L,_,h₁⟩ := exists_continuousLinearMap_of_observations o ho hExt l hl zero_le_one hL
  obtain ⟨F,_,h₂⟩ := exists_continuousBilinearMap_of_observations o ho hExt m hm₁ hm₂
    (by norm_num : (0 : ℝ) ≤ 2) hF
  refine ⟨fun ξ p => p + (ξ^2-1) • L p + (ξ^2/2) • F p p,
    fun ξ => factorPolynomial_analyticAt L F _ _,?_⟩
  intro ξ p i
  rw [(ho i).map_add,(ho i).map_add,(ho i).map_smul,(ho i).map_smul,h₁,h₂]
  apply Prod.ext
  · change (o i p).1 + (ξ^2-1) * (o i p).1 + ξ^2/2 * ((o i p).1 * (o i p).1) = _
    ring
  · change (o i p).2 + (ξ^2-1) * 0 + ξ^2/2 * 0 = (o i p).2
    rw [mul_zero,mul_zero,add_zero,add_zero]

private theorem factorSquare_exists :
    ∃ f : ℝ → V → V, (∀ ξ p, AnalyticAt ℝ (f ξ) p) ∧
      ∀ ξ p i, factorObs i (f ξ p) = (ξ^2 * (E p i.1 i.2 + E p i.1 i.2 ^ 2 / 2), B p i.1 i.2) :=
  observedFactorPolynomial (W := V) (I := Θ × ℝ) (factorObs (T := T))
    (factorObs_linear (T := T)) (factorObs_ext (T := T))
    (factorProjection_value (T := T)) (factorProduct_value (T := T))

/-- Half the square-volatility increment in the first component and the
original drift perturbation in the second component. -/
noncomputable def cirFactorSquare (ξ : ℝ) (p : V) : V :=
  (factorSquare_exists (T := T)).choose ξ p

theorem cirFactorSquare_E (ξ : ℝ) (p : V) (t : Θ) (y : ℝ) :
    E (cirFactorSquare ξ p) t y = ξ^2 * (E p t y + (E p t y)^2/2) :=
  congrArg Prod.fst ((factorSquare_exists (T := T)).choose_spec.2 ξ p (t,y))

theorem cirFactorSquare_B (ξ : ℝ) (p : V) (t : Θ) (y : ℝ) :
    B (cirFactorSquare ξ p) t y = B p t y :=
  congrArg Prod.snd ((factorSquare_exists (T := T)).choose_spec.2 ξ p (t,y))

theorem cirFactorSquare_D (ξ : ℝ) (p : V) (t : Θ) (y : ℝ) :
    D (cirFactorSquare ξ p) t y = ξ^2 * ((1+E p t y) * D p t y) := by
  rcases lt_or_ge 0 y with hy | hy
  · have h := (factorE_differentiable p t y hy).hasDerivAt
    have hh := ((h.add ((h.fun_pow 2).div_const 2)).const_mul (ξ^2)).deriv
    rw [cirFactorDirectionD_eq,cirFactorDirectionD_eq,funext (cirFactorSquare_E ξ p t)]
    simp only [Pi.add_apply] at hh
    rw [hh]
    ring
  · have hD (q : V) : D q t y = 0 := q.property.2.2.2.2 2 t y hy
    rw [hD,hD,mul_zero,mul_zero]

theorem cirFactorSquare_zero (ξ : ℝ) : cirFactorSquare ξ (0 : V) = 0 := by
  apply factorObs_ext
  rintro ⟨t,y⟩
  apply Prod.ext
  · change E (cirFactorSquare ξ (0 : V)) t y = E (0 : V) t y
    rw [cirFactorSquare_E,(cirFactorDirectionE_linear t y).map_zero]
    ring
  · exact cirFactorSquare_B ξ 0 t y

/-- The odd part at unit volatility recovers the original direction. -/
theorem cirFactorSquare_odd (p : V) :
    (2 : ℝ)⁻¹ • (cirFactorSquare 1 p - cirFactorSquare 1 (-p)) = p := by
  apply factorObs_ext
  rintro ⟨t,y⟩
  rw [(factorObs_linear (t,y)).map_smul,(factorObs_linear (t,y)).map_sub]
  apply Prod.ext
  · change (2 : ℝ)⁻¹ * (E (cirFactorSquare 1 p) t y - E (cirFactorSquare 1 (-p)) t y) = E p t y
    rw [cirFactorSquare_E,cirFactorSquare_E,(cirFactorDirectionE_linear t y).map_neg]
    ring
  · change (2 : ℝ)⁻¹ * (B (cirFactorSquare 1 p) t y - B (cirFactorSquare 1 (-p)) t y) = B p t y
    rw [cirFactorSquare_B,cirFactorSquare_B,(cirFactorDirectionB_linear t y).map_neg]
    ring

/-- Analyticity on the full direction space, with no completion required. -/
theorem cirFactorSquare_analyticAt (ξ : ℝ) (p : V) :
    AnalyticAt ℝ (cirFactorSquare ξ) p :=
  (factorSquare_exists (T := T)).choose_spec.1 ξ p

end DufetelleMath.MathematicalFinance

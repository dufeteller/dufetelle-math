/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotActionEquation
import Foundations.Analysis.TimeContinuousImageGraphUniqueness
import Foundations.Analysis.PivotActionTrace

/-! Restarting a pivot propagation on a translated subinterval. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {T D s : ℝ}

local notation "τ[" d "]" => volume.restrict (Ioc (0 : ℝ) d)

private theorem pivotAction_shift_preserving (s D : ℝ) :
    MeasurePreserving (fun t => s + t) τ[D] (volume.restrict (Ioc s (s+D))) := by
  have hm : MeasurePreserving (fun t => s + t) volume volume := measurePreserving_add_left volume s
  have he : (fun t => s + t) ⁻¹' Ioc s (s+D) = Ioc (0 : ℝ) D := by
    ext t
    simp [mem_Ioc]
  rw [← he]
  exact hm.restrict_preimage measurableSet_Ioc

private theorem pivotAction_shift_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : 0 ≤ s) (he : s+D ≤ T) (t : Icc (0 : ℝ) D)
    (w : Lp E 2 τ[T]) (w' : Lp E 2 τ[D]) (hw : ∀ᵐ r ∂τ[D], w' r = w (s+r)) :
    (∫ r in (0 : ℝ)..s+t.val, w r) = (∫ r in (0 : ℝ)..s, w r) + ∫ r in (0 : ℝ)..t.val, w' r := by
  have hi : IntegrableOn w (Ioc 0 T) volume := (Lp.memLp w).integrable (by norm_num)
  have ht : s+t.val ≤ T := (add_le_add_right t.prop.2 s).trans he
  have h₁ : IntervalIntegrable w volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr
      (hi.mono_set (Ioc_subset_Ioc_right ((le_add_of_nonneg_right t.prop.1).trans ht)))
  have h₂ : IntervalIntegrable w volume s (s+t.val) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_add_of_nonneg_right t.prop.1)).mpr
      (hi.mono_set (Ioc_subset_Ioc hs ht))
  have heq : (∫ r in (0 : ℝ)..t.val, w' r) = ∫ r in (0 : ℝ)..t.val, w (s+r) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le t.prop.1]
    exact ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right t.prop.2)) hw
  rw [heq,intervalIntegral.integral_comp_add_left,add_zero,
    intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "Y" => (V →L[ℝ] ℝ)
local notation "U[" d "]" => (Lp V 2 τ[d] : Type _)
local notation "F[" d "]" => (Lp Y 2 τ[d] : Type _)
local notation "B[" d "]" => (U[d] →L[ℝ] F[d])
local notation "P[" d "]" => C(Icc (0 : ℝ) d,H)

variable {hT : 0 ≤ T} {hD : 0 ≤ D} {S : V →L[ℝ] H}

private theorem pivotActionSolution_of_trace_primitive {L' : B[D]} {q : H} {r : P[D]} {x : U[D]}
    (hx : (r,x) ∈ timeContinuousImageGraph hD S)
    (he : ∀ t : Icc (0 : ℝ) D, initialPivotDual S (r t) =
      initialPivotDual S q + ∫ u in (0 : ℝ)..t.val, (-(L' x)) u) :
    IsPivotActionSolution S L' q x := by
  let J := hilbertPivotMass S
  let c := Lp.const 2 τ[D] (initialPivotDual S q)
  have hg := (mem_timeContinuousImageGraph_iff hD S r x).mp hx
  apply Lp.ext
  filter_upwards [hg,ae_restrict_mem measurableSet_Ioc,J.coeFn_compLpL x,
    Lp.coeFn_const 2 τ[D] (initialPivotDual S q),Lp.coeFn_sub (J.compLpL 2 τ[D] x) c,
    timePrimitiveLp_coe 0 (-(L' x))] with t hr ht hj hc hd hm
  change c t = initialPivotDual S q at hc
  change r (clampTimeInterval hD t) = S (x t) at hr
  rw [clampTimeInterval_apply_of_mem hD (Ioc_subset_Icc_self ht)] at hr
  have hp := he ⟨t,Ioc_subset_Icc_self ht⟩
  rw [hr] at hp
  change (J.compLpL 2 τ[D] x - c) t = timePrimitiveLp 0 (-(L' x)) t
  rw [hd,Pi.sub_apply,hj,hc,hm,intervalIntegral.integral_of_le ht.1.le,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right ht.2),← intervalIntegral.integral_of_le ht.1.le]
  exact sub_eq_iff_eq_add'.mpr hp

private theorem pivotAction_shift_state {L : B[T]} {L' : B[D]} {a a' : ℝ → V →L[ℝ] Y}
    (ha : RepresentsPivotAction L a)
    (ha' : RepresentsPivotAction L' a') (hs : 0 ≤ s) (he : s+D ≤ T)
    (heq : ∀ᵐ t ∂τ[D], a' t = a (s+t)) (x : U[T]) :
    ∃ y : U[D], (∀ᵐ t ∂τ[D], y t = x (s+t)) ∧
      (∀ᵐ t ∂τ[D], (-(L' y)) t = (-(L x)) (s+t)) := by
  have hsub := Measure.restrict_mono_set volume (Ioc_subset_Ioc hs he)
  have hm := pivotAction_shift_preserving s D
  have hy : MemLp (fun t => x (s+t)) 2 τ[D] :=
    ((Lp.memLp x).mono_measure hsub).comp_measurePreserving hm
  let y := hy.toLp _
  have hy' : ∀ᵐ t ∂τ[D], y t = x (s+t) := hy.coeFn_toLp
  refine ⟨y,hy',?_⟩
  have hL := hm.quasiMeasurePreserving.ae (ae_mono hsub ((ha x).and (Lp.coeFn_neg (L x))))
  filter_upwards [hy',heq,ha' y,Lp.coeFn_neg (L' y),hL] with t h₁ h₂ h₃ h₄ h₅
  rw [h₄,h₅.2,Pi.neg_apply,Pi.neg_apply,h₃,h₅.1,h₁,h₂]

/-- Restarting from the continuous pivot value at time s gives the original
trajectory on the whole translated subinterval, including both endpoints. -/
theorem IsPivotActionPropagation.restrict
    {L : B[T]} {R : H →L[ℝ] P[T]} {X : H →L[ℝ] U[T]}
    {L' : B[D]} {R' : H →L[ℝ] P[D]} {X' : H →L[ℝ] U[D]}
    {a a' : ℝ → V →L[ℝ] Y}
    (h : IsPivotActionPropagation hT S L R X)
    (h' : IsPivotActionPropagation hD S L' R' X') (ha : RepresentsPivotAction L a)
    (ha' : RepresentsPivotAction L' a') (hs : 0 ≤ s) (he : s+D ≤ T)
    (heq : ∀ᵐ t ∂τ[D], a' t = a (s+t)) (p : H) (t : Icc (0 : ℝ) D) :
    R' (R p ⟨s,hs,(le_add_of_nonneg_right hD).trans he⟩) t =
      R p ⟨s+t.val,add_nonneg hs t.prop.1,(add_le_add_right t.prop.2 s).trans he⟩ := by
  let q := R p ⟨s,hs,(le_add_of_nonneg_right hD).trans he⟩
  let shift : C(Icc (0 : ℝ) D,Icc (0 : ℝ) T) :=
    ⟨fun u => ⟨s+u.val,add_nonneg hs u.prop.1,(add_le_add_right u.prop.2 s).trans he⟩,
      (continuous_const.add continuous_subtype_val).subtype_mk _⟩
  let r : P[D] := (R p).comp shift
  obtain ⟨y,hy,hw⟩ := pivotAction_shift_state ha ha' hs he heq (X p)
  have hr : (r,y) ∈ timeContinuousImageGraph hD S := by
    apply (mem_timeContinuousImageGraph_iff hD S _ _).mpr
    have hg := (mem_timeContinuousImageGraph_iff hT S _ _).mp (h.2.1 p)
    have hm := pivotAction_shift_preserving s D
    have hsub := Measure.restrict_mono_set volume (Ioc_subset_Ioc hs he)
    have hx := hm.quasiMeasurePreserving.ae (ae_mono hsub hg)
    filter_upwards [hx,hy,ae_restrict_mem measurableSet_Ioc] with u hu hy' hi
    change R p (clampTimeInterval hT (s+u)) = S (X p (s+u)) at hu
    change r (clampTimeInterval hD u) = S (y u)
    rw [hy',← hu,clampTimeInterval_apply_of_mem hD (Ioc_subset_Icc_self hi),
      clampTimeInterval_apply_of_mem hT (show s+u ∈ Icc 0 T from
        ⟨add_nonneg hs hi.1.le,(add_le_add_right hi.2 s).trans he⟩)]
    rfl
  have hsol : IsPivotActionSolution S L' q y := by
    apply pivotActionSolution_of_trace_primitive hr
    intro u
    unfold q
    change initialPivotDual S (R p (shift u)) = _
    rw [h.dual_primitive p (shift u),h.dual_primitive p ⟨s,hs,(le_add_of_nonneg_right hD).trans he⟩,add_assoc]
    exact congrArg (initialPivotDual S p + ·)
      (pivotAction_shift_primitive hs he u (-(L (X p))) (-(L' y)) hw)
  have hy' := (h'.2.2 q y).mp hsol
  have h₀ : R' q ⟨0,le_rfl,hD⟩ = r ⟨0,le_rfl,hD⟩ := by
    rw [h'.1 q]
    exact congrArg (R p) (Subtype.ext (add_zero s).symm)
  have hext := timeContinuousImageGraph_eq_of_energy_initial hD S
    ⟨(R' q,X' q),h'.2.1 q⟩ ⟨(r,y),hr⟩ hy'.symm h₀
  exact congrArg (fun g : timeContinuousImageGraph hD S => g.val.1 t) hext

end DufetelleMath.Analysis

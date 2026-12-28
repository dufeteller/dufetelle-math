/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotActionPropagation
import Foundations.Analysis.PivotConservation

/-! Dual primitive of a propagated pivot state at every date. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval RealInnerProductSpace ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "U" => (Lp V 2 τ : Type _)
local notation "B" => (U →L[ℝ] F)
local notation "P" => C(Icc (0 : ℝ) T,H)

/-- No energy regularity of the initial datum is needed, including
when the propagation interval degenerates to a single date. -/
theorem IsPivotActionPropagation.dual_primitive {hT : 0 ≤ T}
    {S: V →L[ℝ] H} {L : B} {R : H →L[ℝ] P} {X : H →L[ℝ] U}
    (h : IsPivotActionPropagation hT S L R X) (p : H) (t : Θ) :
    initialPivotDual S (R p t) = initialPivotDual S p + ∫ s in (0 : ℝ)..t.val, (-(L (X p))) s := by
  rcases hT.eq_or_lt with h₀ | hpos
  · have he : t = ⟨0,le_rfl,hT⟩ := Subtype.ext (le_antisymm (t.prop.2.trans_eq h₀.symm) t.prop.1)
    rw [he,h.1 p,intervalIntegral.integral_same,add_zero]
  let w := -(L (X p))
  let a (s : ℝ) := initialPivotDual S p + ∫ r in (0 : ℝ)..s, w r
  let b (s : ℝ) := initialPivotDual S (R p (clampTimeInterval hT s))
  have hw : IntervalIntegrable (fun s => w s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ((Lp.memLp w).integrable (by norm_num))
  have hb : ContinuousOn b Θ := ((initialPivotDual S).continuous.comp
    ((R p).continuous.comp (clampTimeInterval hT).continuous)).continuousOn
  have ha : ContinuousOn a Θ := by
    rw [← uIcc_of_le hT]
    exact continuousOn_const.add (absolutelyContinuousOnInterval_vectorPrimitive hT _ hw).continuousOn
  let J := hilbertPivotMass S
  let c := Lp.const 2 τ (initialPivotDual S p)
  have he : J.compLpL 2 τ (X p) - c = timePrimitiveLp 0 w := (h.2.2 p _).mpr rfl
  have hg := (mem_timeContinuousImageGraph_iff hT S (R p) (X p)).mp (h.2.1 p)
  have heq : b =ᵐ[volume.restrict (Ioo 0 T)] a := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hg,ae_restrict_mem measurableSet_Ioc,J.coeFn_compLpL (X p),
      Lp.coeFn_const 2 τ (initialPivotDual S p),Lp.coeFn_sub (J.compLpL 2 τ (X p)) c,
      timePrimitiveLp_coe 0 w] with s hs hi hj hc hd hm
    have hh := (congrArg (fun u : F => u s) he).trans hm
    change c s = _ at hc
    change R p (clampTimeInterval hT s) = S (X p s) at hs
    rw [hd,Pi.sub_apply,hj,hc,intervalIntegral.integral_of_le hi.1.le,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hi.2)] at hh
    unfold b a
    rw [hs,intervalIntegral.integral_of_le hi.1.le,add_comm]
    exact sub_eq_iff_eq_add.mp hh
  have ho := Measure.eqOn_Ioo_of_ae_eq volume heq (hb.mono Ioo_subset_Icc_self) (ha.mono Ioo_subset_Icc_self)
  have hi := ho.of_subset_closure hb ha Ioo_subset_Icc_self (by rw [closure_Ioo hpos.ne]) t.prop
  unfold b at hi
  rw [clampTimeInterval_apply_of_mem hT t.prop] at hi
  exact hi

end DufetelleMath.Analysis

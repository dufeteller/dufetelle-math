/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.WeightedVarianceClock
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-! Global fixed point for a positive clock with a square-integral causal budget. -/

open Function Set NNReal
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Multiply a continuous curve on a compact horizon by a time exponential. -/
noncomputable def varianceCurveExpScale {T : ℝ} (rate : ℝ)
    (u : C(Icc (0:ℝ) T, ℝ)) : C(Icc (0:ℝ) T, ℝ) :=
  ⟨fun t => Real.exp (rate*(t:ℝ))*u t,
    ((continuous_const.mul continuous_subtype_val).rexp).mul u.continuous⟩

theorem varianceCurveExpScale_apply {T : ℝ} (rate : ℝ)
    (u : C(Icc (0:ℝ) T, ℝ)) (t : Icc (0:ℝ) T) :
    varianceCurveExpScale rate u t = Real.exp (rate*(t:ℝ))*u t := rfl

theorem continuous_varianceCurveExpScale {T : ℝ} (rate : ℝ) :
    Continuous (varianceCurveExpScale (T := T) rate) := by
  let factor : C(Icc (0:ℝ) T, ℝ) :=
    ⟨fun t => Real.exp (rate*(t:ℝ)), (continuous_const.mul continuous_subtype_val).rexp⟩
  change Continuous (fun u => factor*u)
  exact continuous_const.mul continuous_id

theorem varianceCurveExpScale_cancel {T : ℝ} (rate : ℝ)
    (u : C(Icc (0:ℝ) T, ℝ)) :
    varianceCurveExpScale rate (varianceCurveExpScale (-rate) u) = u := by
  ext t
  simp only [varianceCurveExpScale_apply,← mul_assoc,← Real.exp_add]
  rw [show rate*(t:ℝ)+(-rate)*(t:ℝ) = 0 by ring,Real.exp_zero,one_mul]

/-- A causal map with prefix square-integral dependence contracts in the
exponential norm with coefficient `K / sqrt (2 * rate)`. -/
theorem norm_varianceCurveExpScale_sub_le {T : ℝ} (hT : 0 ≤ T)
    {K rate : ℝ} (hK : 0 ≤ K) (hRate : 0 < rate)
    {u v f g : C(Icc (0:ℝ) T, ℝ)}
    (hCausal : ∀ t : Icc (0:ℝ) T, |f t-g t| ≤ K*
      Real.sqrt (∫ s in (0:ℝ)..(t:ℝ),
        (u (projIcc 0 T hT s)-v (projIcc 0 T hT s))^2)) :
    ‖varianceCurveExpScale (-rate) f-varianceCurveExpScale (-rate) g‖ ≤
      (K/Real.sqrt (2*rate))*‖varianceCurveExpScale (-rate) u-varianceCurveExpScale (-rate) v‖ := by
  let extend := fun s => u (projIcc 0 T hT s)-v (projIcc 0 T hT s)
  let D := ‖varianceCurveExpScale (-rate) u-varianceCurveExpScale (-rate) v‖
  have hD : 0 ≤ D := norm_nonneg _
  have hInt (t : ℝ) : IntervalIntegrable (fun s => (extend s)^2) MeasureTheory.volume 0 t :=
    (((u.continuous.comp continuous_projIcc).sub (v.continuous.comp continuous_projIcc)).pow 2).intervalIntegrable _ _
  apply (ContinuousMap.norm_le _ (mul_nonneg (div_nonneg hK (Real.sqrt_nonneg _)) hD)).mpr
  intro t
  have hPoint (s : ℝ) (hs : s ∈ Icc (0:ℝ) ↑t) :
      Real.exp (-rate*s)*|extend s| ≤ D := by
    have hsT : s ∈ Icc (0:ℝ) T := ⟨hs.1,hs.2.trans t.2.2⟩
    have hEval := (varianceCurveExpScale (-rate) u-varianceCurveExpScale (-rate) v).norm_coe_le_norm
      (projIcc 0 T hT s)
    simp only [ContinuousMap.sub_apply,varianceCurveExpScale_apply,← mul_sub,
      Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _),projIcc_of_mem hT hsT] at hEval
    simpa only [extend,D,projIcc_of_mem hT hsT] using hEval
  have hBound := weightedVarianceClock_causal_norm_le extend t.2.1 hRate hD (hInt t) hPoint
  simp only [ContinuousMap.sub_apply,varianceCurveExpScale_apply,← mul_sub,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (-rate*↑t)*(K*Real.sqrt (∫ s in (0:ℝ)..(t:ℝ), (extend s)^2)) :=
      mul_le_mul_of_nonneg_left (hCausal t) (Real.exp_nonneg _)
    _ = K*(Real.exp (-rate*↑t)*Real.sqrt (∫ s in (0:ℝ)..(t:ℝ), (extend s)^2)) := by ring
    _ ≤ K*(D/Real.sqrt (2*rate)) := mul_le_mul_of_nonneg_left hBound hK
    _ = _ := by ring

/-- Banach's theorem on the whole horizon for a closed invariant class
and a causal square-integral modulus. It also gives the discounted
distance to the solution in terms of the residual of any admissible trial. -/
theorem exists_causal_varianceCurve_fixedPoint {T : ℝ} (hT : 0 ≤ T)
    {K rate : ℝ} (hK : 0 ≤ K) (hRate : 0 < rate) (hSmall : K/Real.sqrt (2*rate) < 1)
    {S : Set C(Icc (0:ℝ) T, ℝ)} (hClosed : IsClosed S) (hNonempty : S.Nonempty)
    (F : C(Icc (0:ℝ) T, ℝ) → C(Icc (0:ℝ) T, ℝ)) (hMap : MapsTo F S S)
    (hCausal : ∀ u ∈ S, ∀ v ∈ S, ∀ t : Icc (0:ℝ) T,
      |F u t-F v t| ≤ K*Real.sqrt (∫ s in (0:ℝ)..(t:ℝ),
        (u (projIcc 0 T hT s)-v (projIcc 0 T hT s))^2)) :
    ∃ u ∈ S, F u = u ∧ (∀ v ∈ S, F v = v → v = u) ∧
      ∀ v ∈ S, ‖varianceCurveExpScale (-rate) v-varianceCurveExpScale (-rate) u‖ ≤
        ‖varianceCurveExpScale (-rate) v-varianceCurveExpScale (-rate) (F v)‖/
          (1-K/Real.sqrt (2*rate)) := by
  let S' := varianceCurveExpScale rate ⁻¹' S
  have hCancel (x : C(Icc (0:ℝ) T, ℝ)) :
      varianceCurveExpScale (-rate) (varianceCurveExpScale rate x) = x := by
    simpa only [neg_neg] using varianceCurveExpScale_cancel (-rate) x
  have hIn (x : C(Icc (0:ℝ) T, ℝ)) (hx : x ∈ S) : varianceCurveExpScale (-rate) x ∈ S' := by
    change varianceCurveExpScale rate (varianceCurveExpScale (-rate) x) ∈ S
    rwa [varianceCurveExpScale_cancel]
  have hClosed' : IsClosed S' := hClosed.preimage (continuous_varianceCurveExpScale rate)
  let _ : CompleteSpace S' := hClosed'.completeSpace_coe
  obtain ⟨x,hx⟩ := hNonempty
  let _ : Nonempty S' := ⟨⟨varianceCurveExpScale (-rate) x,hIn x hx⟩⟩
  let G : S' → S' := fun z => ⟨varianceCurveExpScale (-rate) (F (varianceCurveExpScale rate z.val)),
    hIn _ (hMap z.property)⟩
  let q : ℝ≥0 := ⟨K/Real.sqrt (2*rate), div_nonneg hK (Real.sqrt_nonneg _)⟩
  have hContract : ContractingWith q G := by
    refine ⟨by exact_mod_cast hSmall, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    change dist ((G z : S') : C(Icc (0:ℝ) T, ℝ)) (G w).val ≤ (q:ℝ)*dist z.val w.val
    rw [dist_eq_norm,dist_eq_norm]
    have h := norm_varianceCurveExpScale_sub_le hT hK hRate
      (hCausal (varianceCurveExpScale rate z.val) z.property
        (varianceCurveExpScale rate w.val) w.property)
    rwa [hCancel,hCancel] at h
  let z := hContract.fixedPoint G
  let u := varianceCurveExpScale rate z.val
  have hu : u ∈ S := z.property
  have hZ : (G z).val = z.val := congrArg Subtype.val hContract.fixedPoint_isFixedPt
  have hU : F u = u := by
    have h := congrArg (varianceCurveExpScale rate) hZ
    simpa only [G,varianceCurveExpScale_cancel,u] using h
  refine ⟨u,hu,hU,?_,?_⟩
  · intro v hv hFix
    let w : S' := ⟨varianceCurveExpScale (-rate) v,hIn v hv⟩
    have hW : IsFixedPt G w := by
      apply Subtype.ext
      change varianceCurveExpScale (-rate) (F (varianceCurveExpScale rate
        (varianceCurveExpScale (-rate) v))) = varianceCurveExpScale (-rate) v
      rw [varianceCurveExpScale_cancel,hFix]
    have hEq := congrArg (fun r : S' => varianceCurveExpScale rate r.val)
      (hContract.fixedPoint_unique hW)
    simpa only [u,z,w,varianceCurveExpScale_cancel] using hEq
  · intro v hv
    let w : S' := ⟨varianceCurveExpScale (-rate) v,hIn v hv⟩
    have h := hContract.dist_fixedPoint_le w
    change dist w.val z.val ≤ dist w.val (G w).val/(1-(q:ℝ)) at h
    rw [dist_eq_norm,dist_eq_norm] at h
    have hQ : (q:ℝ) = K/Real.sqrt (2*rate) := rfl
    rw [hQ] at h
    simpa only [u,hCancel,w,G,varianceCurveExpScale_cancel] using h

/-- The square-root update in §50 is Lipschitz in the occupation above
a strictly positive occupation floor. -/
theorem abs_weightedVarianceClock_update_sub_le {g G a b m : ℝ}
    (hg : 0 ≤ g) (hG : g ≤ G) (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.sqrt (g/a)-Real.sqrt (g/b)| ≤
      (Real.sqrt G/(2*m*Real.sqrt m))*|a-b| := by
  have hA := Real.sqrt_pos.mpr (hm.trans_le ha)
  have hB := Real.sqrt_pos.mpr (hm.trans_le hb)
  have hM := Real.sqrt_pos.mpr hm
  have hDen : 0 < (Real.sqrt a+Real.sqrt b)*Real.sqrt a*Real.sqrt b := by positivity
  have hLe : 2*m*Real.sqrt m ≤ (Real.sqrt a+Real.sqrt b)*Real.sqrt a*Real.sqrt b := by
    have h₁ := Real.sqrt_le_sqrt ha
    have h₂ := Real.sqrt_le_sqrt hb
    have h := mul_le_mul
      (mul_le_mul (show 2*Real.sqrt m ≤ Real.sqrt a+Real.sqrt b by linarith only [h₁,h₂])
        h₁ hM.le (by positivity))
      h₂ hM.le (by positivity)
    rwa [show 2*Real.sqrt m*Real.sqrt m = 2*(Real.sqrt m*Real.sqrt m) by ring,
      Real.mul_self_sqrt hm.le] at h
  have hDiv : (Real.sqrt (g/a)-Real.sqrt (g/b))*
      ((Real.sqrt a+Real.sqrt b)*Real.sqrt a*Real.sqrt b) = Real.sqrt g*(b-a) := by
    rw [Real.sqrt_div hg,Real.sqrt_div hg]
    calc
      _ = Real.sqrt g*((Real.sqrt b)^2-(Real.sqrt a)^2) := by
        field_simp [hA.ne',hB.ne']
        ring
      _ = _ := by rw [Real.sq_sqrt (hm.trans_le hb).le,Real.sq_sqrt (hm.trans_le ha).le]
  have hEq := congrArg abs hDiv
  rw [abs_mul,abs_of_pos hDen,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_sub_comm b a] at hEq
  have hEnd : |Real.sqrt (g/a)-Real.sqrt (g/b)| * (2*m*Real.sqrt m) ≤
      Real.sqrt G*|a-b| := calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hLe (abs_nonneg _)
    _ = _ := hEq
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hG) (abs_nonneg _)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity)).mpr hEnd

/-- A positive continuous market has a unique positive continuous
calibration on the full horizon, given a continuous occupation curve
for each trial and the declared square-integral causal occupation bound. -/
theorem existsUnique_weightedVarianceCurve_calibration {T : ℝ} (hT : 0 ≤ T)
    (g : C(Icc (0:ℝ) T, ℝ))
    (moment : C(Icc (0:ℝ) T, ℝ) → C(Icc (0:ℝ) T, ℝ))
    {gmin gmax mmin mmax K : ℝ} (hg₀ : 0 < gmin) (hm₀ : 0 < mmin)
    (hMM : mmin ≤ mmax) (hK : 0 ≤ K)
    (hg : ∀ t, g t ∈ Icc gmin gmax)
    (hMoment : ∀ u : C(Icc (0:ℝ) T, ℝ), (∀ t, 0 < u t) →
      ∀ t, moment u t ∈ Icc mmin mmax)
    (hCausal : ∀ u v : C(Icc (0:ℝ) T, ℝ),
      (∀ t, u t ∈ Icc (Real.sqrt (gmin/mmax)) (Real.sqrt (gmax/mmin))) →
      (∀ t, v t ∈ Icc (Real.sqrt (gmin/mmax)) (Real.sqrt (gmax/mmin))) →
      ∀ t : Icc (0:ℝ) T, |moment u t-moment v t| ≤ K*
        Real.sqrt (∫ s in (0:ℝ)..(t:ℝ), (u (projIcc 0 T hT s)-v (projIcc 0 T hT s))^2)) :
    ∃! u : C(Icc (0:ℝ) T, ℝ), (∀ t, 0 < u t) ∧ ∀ t, (u t)^2*moment u t = g t := by
  let lower := Real.sqrt (gmin/mmax)
  let upper := Real.sqrt (gmax/mmin)
  have hL : 0 < lower := Real.sqrt_pos.mpr (div_pos hg₀ (hm₀.trans_le hMM))
  let start : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  have hG₀ : 0 < gmax := hg₀.trans_le ((hg start).1.trans (hg start).2)
  have hLU : lower ≤ upper := by
    have h := weightedVarianceClock_sqrt_bounds hg₀ hm₀ (hg start).1 (hg start).2 le_rfl hMM
    exact h.1.trans h.2
  let S : Set C(Icc (0:ℝ) T, ℝ) := {u | ∀ t, u t ∈ Icc lower upper}
  have hClosed : IsClosed S := by
    have hEq : S = ⋂ t : Icc (0:ℝ) T, (fun u : C(Icc (0:ℝ) T, ℝ) => u t) ⁻¹' Icc lower upper := by
      ext u; simp [S]
    rw [hEq]
    exact isClosed_iInter fun t => isClosed_Icc.preimage (continuous_eval_const t)
  have hNonempty : S.Nonempty := ⟨ContinuousMap.const _ lower,fun _ => ⟨le_rfl,hLU⟩⟩
  have hPositive (u : C(Icc (0:ℝ) T, ℝ)) (hu : u ∈ S) (t : Icc (0:ℝ) T) : 0 < u t :=
    hL.trans_le (hu t).1
  let F (u : C(Icc (0:ℝ) T, ℝ)) : C(Icc (0:ℝ) T, ℝ) :=
    ⟨fun t => Real.sqrt (g t/max mmin (moment u t)),
      Real.continuous_sqrt.comp (g.continuous.div (continuous_const.max (moment u).continuous)
        (fun t => (hm₀.trans_le (le_max_left mmin (moment u t))).ne'))⟩
  have hF (u : C(Icc (0:ℝ) T, ℝ)) (hu : ∀ t, 0 < u t) (t : Icc (0:ℝ) T) :
      F u t = Real.sqrt (g t/moment u t) := by
    change Real.sqrt (g t/max mmin (moment u t)) = _
    rw [max_eq_right (hMoment u hu t).1]
  have hMap : MapsTo F S S := by
    intro u hu t
    rw [hF u (hPositive u hu) t]
    exact weightedVarianceClock_sqrt_bounds hg₀ hm₀ (hg t).1 (hg t).2
      (hMoment u (hPositive u hu) t).1 (hMoment u (hPositive u hu) t).2
  let C := Real.sqrt gmax/(2*mmin*Real.sqrt mmin)*K
  have hC : 0 ≤ C := mul_nonneg (by positivity) hK
  let rate := C^2+1
  have hRate : 0 < rate := by dsimp only [rate]; positivity
  have hSmall : C/Real.sqrt (2*rate) < 1 := by
    have hR : 0 < Real.sqrt (2*rate) := by positivity
    apply (div_lt_iff₀ hR).mpr
    rw [one_mul]
    have hSq : C^2 < 2*rate := by dsimp only [rate]; nlinarith only [sq_nonneg C]
    have hEq := Real.sq_sqrt (show 0 ≤ 2*rate by positivity)
    by_contra! hNot
    have hLe := pow_le_pow_left₀ hR.le hNot 2
    linarith only [hSq,hEq,hLe]
  obtain ⟨u,hu,hFixed,hUnique,_⟩ := exists_causal_varianceCurve_fixedPoint hT hC hRate
    hSmall hClosed hNonempty F hMap (fun a ha b hb t => by
      rw [hF a (hPositive a ha),hF b (hPositive b hb)]
      have h := abs_weightedVarianceClock_update_sub_le (hg₀.le.trans (hg t).1) (hg t).2 hm₀
        (hMoment a (hPositive a ha) t).1 (hMoment b (hPositive b hb) t).1
      exact h.trans ((mul_le_mul_of_nonneg_left (hCausal a b ha hb t) (by positivity)).trans_eq
        (by dsimp only [C]; ring)))
  refine ⟨u,⟨hPositive u hu,?_⟩,?_⟩
  · intro t
    have hEq := congrArg (fun f : C(Icc (0:ℝ) T, ℝ) => f t) hFixed
    change F u t = u t at hEq
    rw [hF u (hPositive u hu)] at hEq
    rw [← hEq,Real.sq_sqrt (div_nonneg (hg₀.le.trans (hg t).1)
      (hm₀.le.trans (hMoment u (hPositive u hu) t).1)),
      div_mul_cancel₀ _ (hm₀.trans_le (hMoment u (hPositive u hu) t).1).ne']
  · intro v hv
    have hvEq (t : Icc (0:ℝ) T) : F v t = v t := by
      rw [hF v hv.1,← hv.2 t,mul_div_cancel_right₀ _ (hm₀.trans_le (hMoment v hv.1 t).1).ne',
        Real.sqrt_sq (hv.1 t).le]
    apply hUnique v (fun t => ?_) (ContinuousMap.ext hvEq)
    rw [← hvEq t,hF v hv.1]
    exact weightedVarianceClock_sqrt_bounds hg₀ hm₀ (hg t).1 (hg t).2
      (hMoment v hv.1 t).1 (hMoment v hv.1 t).2

end DufetelleMath.MathematicalFinance

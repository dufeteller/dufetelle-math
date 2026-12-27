/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LampertiIntegralFlow
import LSV.ScalarNaturalPathFiltration

/-! Continuous dependence and causality of the dissipative Lamperti flow. -/

open LSV MeasureTheory ProbabilityTheory Set Filter
open scoped Interval Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- For each nonnegative continuous time weight, the dissipative
Lamperti flow is causal in its input and jointly continuous with
respect to both the input and the weight. -/
theorem exists_dissipativeLampertiFlow_continuous {T : ℝ} (hT : 0 ≤ T)
    {a a' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z)
    (hCa' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hBound : ∀ x, |a x| ≤ B) :
    let P := C(Icc (0 : ℝ) T, ℝ)
    let S := {c : P // ∀ t, 0 ≤ c t}
    ∃ flow : P × S → P, Continuous flow ∧
      (∀ p t, flow p t = p.1 t -
        ∫ r in (0 : ℝ)..(t : ℝ),
          p.2.1 (projIcc 0 T hT r)*a (flow p (projIcc 0 T hT r))) ∧
      (∀ p q, ‖flow p-flow q‖ ≤ 2*(‖p.1-q.1‖+T*B*‖p.2.1-q.2.1‖)) ∧
      ∀ p q (t : Icc (0 : ℝ) T),
        (∀ s ≤ t, p.1 s = q.1 s ∧ p.2.1 s = q.2.1 s) → flow p t = flow q t := by
  intro P S
  have hCa : Continuous a := continuous_iff_continuousAt.mpr (fun z => (hDa z).continuousAt)
  let d : P × S → ℝ → ℝ → ℝ := fun p s z => -(p.2.1 (projIcc 0 T hT s)*a z)
  have hd (p : P × S) : Continuous (Function.uncurry (d p)) :=
    (((p.2.1.continuous.comp continuous_projIcc).comp continuous_fst).mul
      (hCa.comp continuous_snd)).neg
  have hD (p : P × S) (s : ℝ) (_hs : s ∈ Icc 0 T) (x y : ℝ) :
      |d p s x-d p s y| ≤ (‖p.2.1‖*L)*|x-y| := by
    have hC : |p.2.1 (projIcc 0 T hT s)| ≤ ‖p.2.1‖ :=
      (p.2.1).norm_coe_le_norm _
    dsimp only [d]
    rw [show -(p.2.1 (projIcc 0 T hT s)*a x) - -(p.2.1 (projIcc 0 T hT s)*a y) =
      -(p.2.1 (projIcc 0 T hT s)*(a x-a y)) by ring,abs_neg,abs_mul,mul_assoc]
    exact mul_le_mul hC (hLip x y) (abs_nonneg _) (norm_nonneg _)
  have hExists (p : P × S) :=
    (existsUnique_continuous_lampertiIntegralFlow hT (mul_nonneg (norm_nonneg (p.2.1 : P)) hL)
      p.1 (d p) (hd p) (hD p)).exists
  choose flow hFlow using hExists
  have hEq (p : P × S) (t : Icc (0 : ℝ) T) :
      flow p t = p.1 t -
        ∫ r in (0 : ℝ)..(t : ℝ),
          p.2.1 (projIcc 0 T hT r)*a (flow p (projIcc 0 T hT r)) := by
    rw [hFlow p t]
    dsimp only [d]
    rw [intervalIntegral.integral_neg,sub_eq_add_neg]
  have hLocal (p q : P × S) (t : Icc (0 : ℝ) T) {b : ℝ}
      (hInput : ∀ s ∈ Icc (0 : ℝ) t.1, |p.1 (projIcc 0 T hT s)-q.1 (projIcc 0 T hT s) -
        (∫ r in (0 : ℝ)..s, (p.2.1 (projIcc 0 T hT r)-q.2.1 (projIcc 0 T hT r))*
          a (flow q (projIcc 0 T hT r)))| ≤ b) :
      |flow p t-flow q t| ≤ 2*b := by
    let c := fun (p : P × S) s => p.2.1 (projIcc 0 T hT s)
    let extension := fun (u : P) s => u (projIcc 0 T hT s)
    have hExt (u : P) : Continuous (extension u) := u.continuous.comp continuous_projIcc
    have hPath (b : P × S) (s : ℝ) (hs : s ∈ Icc 0 t.1) :
        extension (flow b) s = extension b.1 s -
          ∫ r in (0 : ℝ)..s, c b r*a (extension (flow b) r) := by
      have hS : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans t.2.2⟩
      simpa only [extension,c,projIcc_of_mem hT hS] using hEq b ⟨s,hS⟩
    have h := abs_sub_lampertiPaths_le_on hDa hCa' (hExt (flow p)) (hExt (flow q))
      (hExt p.2.1) (hExt q.2.1) (hExt p.1) (hExt q.1) hSign
      (fun s => p.2.2 (projIcc 0 T hT s)) t.2.1 (hPath p) (hPath q) hInput
    simpa only [extension,projIcc_val] using h
  have hGlobal (p q : P × S) : ‖flow p-flow q‖ ≤ 2*(‖p.1-q.1‖+T*B*‖p.2.1-q.2.1‖) := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    simp only [ContinuousMap.sub_apply,Real.norm_eq_abs]
    apply hLocal p q t
    intro s hs
    let i := fun r => projIcc 0 T hT r
    let f := fun r => (p.2.1 (i r)-q.2.1 (i r))*a (flow q (i r))
    have hF (r : ℝ) : ‖f r‖ ≤ B*‖p.2.1-q.2.1‖ := by
      have hControls : |p.2.1 (i r)-q.2.1 (i r)| ≤ ‖p.2.1-q.2.1‖ :=
        (p.2.1-q.2.1 : P).norm_coe_le_norm _
      rw [Real.norm_eq_abs]
      dsimp only [f]
      rw [abs_mul,mul_comm B]
      exact mul_le_mul hControls (hBound _) (abs_nonneg _) (norm_nonneg _)
    have hIntegral : |∫ r in (0 : ℝ)..s, f r| ≤ T*B*‖p.2.1-q.2.1‖ := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (fun r _ => hF r)
      simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs.1] at h
      calc
        _ ≤ (B*‖p.2.1-q.2.1‖)*s := h
        _ ≤ (B*‖p.2.1-q.2.1‖)*T :=
          mul_le_mul_of_nonneg_left (hs.2.trans t.2.2) (by positivity)
        _ = _ := by ring
    have hInput₀ : |p.1 (i s)-q.1 (i s)| ≤ ‖p.1-q.1‖ :=
      (p.1-q.1 : P).norm_coe_le_norm _
    exact (abs_sub _ _).trans (add_le_add hInput₀ hIntegral)
  refine ⟨flow, ?_, hEq, hGlobal, fun p q t hAgree => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro p
    let bound := fun q : P × S => 2*(‖q.1-p.1‖+T*B*‖q.2.1-p.2.1‖)
    have hContinuous : Continuous bound :=
      continuous_const.mul ((continuous_fst.sub continuous_const).norm.add
        (continuous_const.mul ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm))
    have hZero : bound p = 0 := by simp [bound]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hNear : ∀ᶠ q in 𝓝 p, bound q < ε :=
      hContinuous.continuousAt.eventually_lt continuousAt_const (by rw [hZero]; exact hε)
    filter_upwards [hNear] with q hq
    rw [dist_eq_norm]
    exact (hGlobal q p).trans_lt hq
  · have hBoundZero : |flow p t-flow q t| ≤ 2*0 := by
      apply hLocal p q t
      intro s hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans t.2.2⟩
      have hst : projIcc 0 T hT s ≤ t := by
        rw [projIcc_of_mem hT hs']
        exact hs.2
      rw [(hAgree _ hst).1,sub_self]
      have hInt : (∫ r in (0 : ℝ)..s, (p.2.1 (projIcc 0 T hT r)-q.2.1 (projIcc 0 T hT r))*
          a (flow q (projIcc 0 T hT r))) = 0 := by
        calc
          _ = ∫ r in (0 : ℝ)..s, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro r hr
            have hr' : r ∈ Icc (0 : ℝ) s := by rwa [uIcc_of_le hs.1] at hr
            have hrT : r ∈ Icc 0 T := ⟨hr'.1,hr'.2.trans hs'.2⟩
            have hrt : projIcc 0 T hT r ≤ t := by
              rw [projIcc_of_mem hT hrT]
              exact hr'.2.trans hs.2
            change (p.2.1 (projIcc 0 T hT r)-q.2.1 (projIcc 0 T hT r))*
              a (flow q (projIcc 0 T hT r)) = 0
            rw [(hAgree _ hrt).2,sub_self,zero_mul]
          _ = _ := intervalIntegral.integral_zero
      simp [hInt]
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa using hBoundZero) (abs_nonneg _)))

/-- Adapted continuous input and weight paths give an adapted
continuous solution. Measurability at a time follows by stopping
both inputs at that time and using causality of the solution map. -/
theorem exists_adapted_dissipativeLampertiFlow {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (hT : 0 ≤ T)
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (J c : Ω → C(Icc (0 : ℝ) T, ℝ)) (hJm : Measurable J) (hcm : Measurable c)
    (hJ : StronglyAdapted ℱ (fun t ω => J ω t)) (hc : StronglyAdapted ℱ (fun t ω => c ω t))
    (hc₀ : ∀ ω t, 0 ≤ c ω t) {a a' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z)
    (hCa' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hBound : ∀ x, |a x| ≤ B) :
    ∃ Z : Ω → C(Icc (0 : ℝ) T, ℝ), Measurable Z ∧
      StronglyAdapted ℱ (fun t ω => Z ω t) ∧
      ∀ ω t, Z ω t = J ω t - ∫ r in (0 : ℝ)..(t : ℝ),
        c ω (projIcc 0 T hT r)*a (Z ω (projIcc 0 T hT r)) := by
  obtain ⟨flow, hFlowC, hFlow, _, hCausal⟩ :=
    exists_dissipativeLampertiFlow_continuous hT hDa hCa' hSign hL hB hLip hBound
  let P := C(Icc (0 : ℝ) T, ℝ)
  let S : Type := {f : P // ∀ t, 0 ≤ f t}
  let input : Ω → P × S := fun ω => (J ω, ⟨c ω,hc₀ ω⟩)
  let Z := fun ω => flow (input ω)
  have hInput : Measurable input := hJm.prodMk (hcm.subtype_mk)
  refine ⟨Z,hFlowC.measurable.comp hInput,fun t => ?_,fun ω t => hFlow (input ω) t⟩
  have hPast (F : Ω → C(Icc (0 : ℝ) T, ℝ)) (hF : StronglyAdapted ℱ (fun s ω => F ω s)) :
      Measurable[ℱ t] (fun ω => scalarStoppedPath t (F ω)) := by
    let _ : MeasurableSpace Ω := ℱ t
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact ((hF (min s t)).mono (ℱ.mono (min_le_right s t))).measurable
  let stopInput : Ω → P × S := fun ω =>
    (scalarStoppedPath t (J ω), ⟨scalarStoppedPath t (c ω),fun s => hc₀ ω (min s t)⟩)
  have hStop : Measurable[ℱ t] stopInput :=
    (hPast J hJ).prodMk ((hPast c hc).subtype_mk)
  have hStoppedValue : Measurable[ℱ t] (fun ω => flow (stopInput ω) t) :=
    (ContinuousMap.measurable_eval t).comp (hFlowC.measurable.comp hStop)
  have hSame (ω : Ω) : flow (stopInput ω) t = Z ω t := by
    apply hCausal
    intro s hs
    simp [stopInput,input,scalarStoppedPath_apply,min_eq_left hs]
  have hSameFun : (fun ω => flow (stopInput ω) t) = fun ω => Z ω t := funext hSame
  exact (hSameFun ▸ hStoppedValue).stronglyMeasurable

/-- The dissipative Lamperti path with given input and weight is unique. -/
theorem eq_dissipative_lamperti_paths
    {T : ℝ} (hT : 0 ≤ T) (input w X Y : C(Icc (0 : ℝ) T,ℝ))
    {a a' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z) (ha' : Continuous a')
    (hSign : ∀ z, 0 ≤ a' z) (hw : ∀ t, 0 ≤ w t)
    (hX : ∀ t, X t = input t-∫ s in (0 : ℝ)..t.val,w (projIcc 0 T hT s)*a (X (projIcc 0 T hT s)))
    (hY : ∀ t, Y t = input t-∫ s in (0 : ℝ)..t.val,w (projIcc 0 T hT s)*a (Y (projIcc 0 T hT s))) :
    X = Y := by
  ext t
  let cl := projIcc (0 : ℝ) T hT
  let c := fun s => w (cl s)
  let p := fun s => input (cl s)
  have hc : Continuous c := w.continuous.comp continuous_projIcc
  have hp : Continuous p := input.continuous.comp continuous_projIcc
  have hEq (V : C(Icc (0 : ℝ) T,ℝ))
      (hV : ∀ t, V t = input t-∫ s in (0 : ℝ)..t.val,w (cl s)*a (V (cl s)))
      (s : ℝ) (hs : s ∈ Icc 0 t.val) :
      V (cl s) = p s-∫ r in (0:ℝ)..s,c r*a (V (cl r)) := by
    have hz : (cl s).val = s :=
      congrArg Subtype.val (projIcc_of_mem hT ⟨hs.1,hs.2.trans t.2.2⟩)
    simpa only [hz] using hV (cl s)
  have h := abs_sub_lampertiPaths_le_on hDa ha'
    (X.continuous.comp continuous_projIcc) (Y.continuous.comp continuous_projIcc)
    hc hc hp hp hSign (fun s => hw (cl s)) t.2.1 (hEq X hX) (hEq Y hY)
    (B := 0) (fun s _ => by simp only [sub_self,zero_mul,intervalIntegral.integral_zero,abs_zero,le_refl])
  have hcl : cl t.val = t := projIcc_val hT t
  change |X (cl t.val)-Y (cl t.val)| ≤ 2*0 at h
  rw [hcl,mul_zero,abs_le] at h
  linarith only [h.1,h.2]

end DufetelleMath.MathematicalFinance

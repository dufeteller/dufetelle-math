/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! A smooth Borel extension in time with a compactly supported spatial parameter. -/

open Filter Function Metric Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.Analysis

private theorem timeSlice_iteratedDeriv_apply (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (t x : ℝ) :
    iteratedDeriv k (fun h => f (h,x)) t =
      iteratedFDeriv ℝ k f (t,x) (fun _ => (1,0)) := by
  let L := ContinuousLinearMap.inl ℝ ℝ ℝ
  let g := fun p : ℝ × ℝ => f (p+(0,x))
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have h := congrArg (fun d : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ =>
      d (fun _ => 1)) (L.iteratedFDeriv_comp_right hg t (show (k : ℕ∞ω) ≤ ∞ by simp))
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at h
  simpa only [Finset.prod_const_one,one_smul,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    L,ContinuousLinearMap.inl_apply,g,iteratedFDeriv_comp_add_right,Prod.mk_add_mk,add_zero,zero_add,
    ← show (fun h : ℝ => f (h,x)) = g ∘ L from by ext h; simp [g,L]] using h



/-- Uniformly summable bounds on all derivatives preserve each prescribed
time jet when the individual terms are diagonal in the jet order. -/
theorem smooth_timeJets_of_summable_series
    (f : ℕ → ℝ × ℝ → ℝ) (jet : ℕ → ℝ → ℝ) (b : ℕ → ℕ → ℝ)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hb : ∀ k, Summable (b k))
    (hB : ∀ k j p, ‖iteratedFDeriv ℝ k (f j) p‖ ≤ b k j)
    (hJet : ∀ k j x, iteratedDeriv k (fun h => f j (h,x)) 0 =
      if k = j then jet k x else 0) :
    let g := fun p => ∑' j, f j p
    ContDiff ℝ ∞ g ∧ (∀ k, ∃ C, ∀ p, ‖iteratedFDeriv ℝ k g p‖ ≤ C) ∧
      ∀ k x, iteratedDeriv k (fun h => g (h,x)) 0 = jet k x := by
  intro g
  have hg : ContDiff ℝ ∞ g :=
    contDiff_tsum hf (fun k _ => hb k) (fun k j p _ => hB k j p)
  have hSum (k : ℕ) (p : ℝ × ℝ) :
      iteratedFDeriv ℝ k g p = ∑' j, iteratedFDeriv ℝ k (f j) p :=
    iteratedFDeriv_tsum_apply hf (fun k _ => hb k) (fun k j p _ => hB k j p) (by simp) p
  refine ⟨hg, fun k => ⟨∑' j, b k j, fun p => ?_⟩, fun k x => ?_⟩
  · rw [hSum]
    have hN : Summable (fun j => ‖iteratedFDeriv ℝ k (f j) p‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hB k j p) (hb k)
    exact (norm_tsum_le_tsum_norm hN).trans (hN.tsum_le_tsum (fun j => hB k j p) (hb k))
  rw [timeSlice_iteratedDeriv_apply g hg,hSum]
  have hSm : Summable (fun j => iteratedFDeriv ℝ k (f j) (0,x)) :=
    Summable.of_norm_bounded (hb k) (fun j => hB k j (0,x))
  let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ
    (fun _ => (1,0))
  change E (∑' j, iteratedFDeriv ℝ k (f j) (0,x)) = _
  rw [E.map_tsum hSm]
  simp only [E,ContinuousMultilinearMap.apply_apply,← timeSlice_iteratedDeriv_apply _ (hf _),hJet]
  rw [tsum_eq_single k (fun j hj => ite_eq_right (Ne.symm hj)),ite_eq_left rfl]

private noncomputable def timeInverseScale (a : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem timeInverseScale_apply (a : ℝ) (p : ℝ × ℝ) :
    timeInverseScale a p = (a⁻¹*p.1,p.2) := rfl

private theorem norm_timeInverseScale_le {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ‖timeInverseScale a‖ ≤ a⁻¹ := by
  have haInv : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hInv : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr ha₁
  apply ContinuousLinearMap.opNorm_le_bound _ haInv
  intro p
  rw [timeInverseScale_apply,Prod.norm_def,Prod.norm_def,max_le_iff,Real.norm_eq_abs (a⁻¹*p.1),
    abs_mul,abs_of_nonneg haInv]
  exact ⟨mul_le_mul_of_nonneg_left (le_max_left ‖p.1‖ ‖p.2‖) haInv,
    (le_max_right ‖p.1‖ ‖p.2‖).trans (le_mul_of_one_le_left (by positivity) hInv)⟩

private theorem iteratedFDeriv_timeScaled_le (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (j k : ℕ) (hk : k ≤ j) (hB : ∀ p, ‖iteratedFDeriv ℝ k f p‖ ≤ C) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (a^j • (f ∘ timeInverseScale a)) p‖ ≤ a^(j-k)*C := by
  have hS : ContDiff ℝ ∞ (f ∘ timeInverseScale a) := hf.comp (timeInverseScale a).contDiff
  rw [iteratedFDeriv_const_smul_apply (hS.of_le (by simp)).contDiffAt,
    (timeInverseScale a).iteratedFDeriv_comp_right hf p (by simp),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ha.le _)]
  refine (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (pow_nonneg ha.le _)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ a^j*(C*(a⁻¹)^k) := by
      gcongr
      · exact hB _
      · exact norm_timeInverseScale_le ha ha₁
    _ = _ := by rw [inv_pow,pow_sub₀ a ha.ne' hk]; ring

/-- A family of smooth spatial jets supported in one compact set has a
smooth time extension, also supported in that compact in space.
All mixed derivatives are bounded on the full time-space plane. -/
theorem exists_smooth_compact_timeJet_extension
    (w : ℕ → ℝ → ℝ) {K : Set ℝ} (hK : IsCompact K)
    (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (hwK : ∀ j x, x ∉ K → w j x = 0) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ k, ∃ C, ∀ p, ‖iteratedFDeriv ℝ k g p‖ ≤ C) ∧
      (∀ p, p ∉ Icc (-1) 1 ×ˢ K → g p = 0) ∧
      ∀ k x, iteratedDeriv k (fun h => g (h,x)) 0 = w k x := by
  let η : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  have hη₁ : (η : ℝ → ℝ) =ᶠ[𝓝 0] fun _ => 1 :=
    η.eventuallyEq_one_of_mem_ball (by simp [η])
  have hη₀ (x : ℝ) (hx : x ∉ Icc (-1) 1) : η x = 0 := by
    apply η.zero_of_le_dist
    rw [Real.dist_eq,sub_zero]
    by_contra! hn
    exact hx (by
      have h := abs_lt.mp (show |x| < 1 from hn)
      exact ⟨h.1.le,h.2.le⟩)
  let F := fun j (p : ℝ × ℝ) => (w j p.2/(j.factorial : ℝ))*p.1^j*η p.1
  have hF (j : ℕ) : ContDiff ℝ ∞ (F j) :=
    ((((hw j).comp contDiff_snd).div_const _).mul (contDiff_fst.pow j)).mul
      (η.contDiff.comp contDiff_fst)
  have hCompact : IsCompact (Icc (-1 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  have hsupp (j : ℕ) : HasCompactSupport (F j) := by
    refine hCompact.of_isClosed_subset isClosed_closure (closure_minimal ?_ hCompact.isClosed)
    intro p hp
    by_contra! hn
    apply hp
    by_cases hx : p.2 ∈ K
    · have ht : p.1 ∉ Icc (-1) 1 := fun ht => hn ⟨ht,hx⟩
      simp [F,hη₀ _ ht]
    · simp [F,hwK _ _ hx]
  choose C hC hBound using fun j => (hsupp j).exists_bound_iteratedFDeriv (hF j) (j/2)
  let a : ℕ → ℝ := fun j => (1/2) ^ j/(1 + C j)
  have hPos (j : ℕ) : 0 < a j :=
    div_pos (pow_pos (by norm_num) _) (by linarith only [hC j])
  have hSmall (j : ℕ) : a j ≤ (1/2:ℝ)^j := by
    apply div_le_self (by positivity)
    linarith only [hC j]
  have hOne (j : ℕ) : a j ≤ 1 := (hSmall j).trans (pow_le_one₀ (by norm_num) (by norm_num))
  let f := fun j => a j^j • (F j ∘ timeInverseScale (a j))
  have hFormula (j : ℕ) (p : ℝ × ℝ) :
      f j p = (w j p.2/(j.factorial : ℝ))*p.1^j*η ((a j)⁻¹*p.1) := by
    simp only [f,Pi.smul_apply,smul_eq_mul,Function.comp_apply,timeInverseScale_apply,F,mul_pow]
    have hCancel : a j^j*((a j)⁻¹)^j = 1 := by
      rw [← mul_pow,mul_inv_cancel₀ (hPos j).ne',one_pow]
    calc
      _ = (a j^j*((a j)⁻¹)^j)*
          ((w j p.2/(j.factorial : ℝ))*p.1^j*η ((a j)⁻¹*p.1)) := by ring
      _ = _ := by rw [hCancel,one_mul]
  have hZero (j : ℕ) (p : ℝ × ℝ) (hp : p ∉ Icc (-1) 1 ×ˢ K) : f j p = 0 := by
    rw [hFormula]
    by_cases hx : p.2 ∈ K
    · have ht : p.1 ∉ Icc (-1) 1 := fun ht => hp ⟨ht,hx⟩
      have hOut : (a j)⁻¹*p.1 ∉ Icc (-1) 1 := by
        intro h
        apply ht
        have hLo := mul_le_mul_of_nonneg_left h.1 (hPos j).le
        have hHi := mul_le_mul_of_nonneg_left h.2 (hPos j).le
        rw [← mul_assoc,mul_inv_cancel₀ (hPos j).ne',one_mul] at hLo hHi
        exact ⟨by linarith only [hOne j,hLo],by linarith only [hOne j,hHi]⟩
      rw [hη₀ _ hOut,mul_zero]
    · simp [hwK _ _ hx]
  have hSmooth (j : ℕ) : ContDiff ℝ ∞ (f j) := by
    change ContDiff ℝ ∞ (fun p => a j^j • F j (timeInverseScale (a j) p))
    exact ContDiff.const_smul (a j^j) ((hF j).comp (timeInverseScale (a j)).contDiff)
  have hSupp (j : ℕ) : HasCompactSupport (f j) :=
    hCompact.of_isClosed_subset isClosed_closure
      (closure_minimal (fun p hp => not_not.mp fun h => hp (hZero j p h)) hCompact.isClosed)
  choose B _ hLocal using fun k j => (hSupp j).exists_bound_iteratedFDeriv (hSmooth j) k
  let b := fun k j : ℕ => if 0 < j ∧ k ≤ j/2 then (1/2:ℝ)^j else B k j
  have hBudget (k j : ℕ) (p : ℝ × ℝ) : ‖iteratedFDeriv ℝ k (f j) p‖ ≤ b k j := by
    by_cases h : 0 < j ∧ k ≤ j/2
    · have hkj : k < j := by omega
      have hPow : a j^(j-k) ≤ a j := by
        obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show j-k ≠ 0 by omega)
        rw [hm,pow_succ]
        exact mul_le_of_le_one_left (hPos j).le (pow_le_one₀ (hPos j).le (hOne j))
      rw [show b k j = (1/2:ℝ)^j from ite_eq_left h]
      calc
        _ ≤ a j^(j-k)*C j := iteratedFDeriv_timeScaled_le (F j) (hF j)
          (hPos j) (hOne j) (hC j) j k hkj.le (hBound j k h.2) p
        _ ≤ a j*(1 + C j) := mul_le_mul hPow (by linarith) (hC j) (hPos j).le
        _ = _ := div_mul_cancel₀ _ (by linarith only [hC j])
    · exact (hLocal k j k le_rfl p).trans_eq (ite_eq_right h).symm
  have hSummable (k : ℕ) : Summable (b k) := by
    apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (2*k+2)] with j hj
    have h : 0 < j ∧ k ≤ j/2 := by omega
    rw [show b k j = (1/2:ℝ)^j from ite_eq_left h,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hJet (k j : ℕ) (x : ℝ) :
      iteratedDeriv k (fun h => f j (h,x)) 0 = if k = j then w k x else 0 := by
    have hT : Tendsto (fun h : ℝ => (a j)⁻¹*h) (𝓝 0) (𝓝 0) := by
      have hCont : Continuous (fun h : ℝ => (a j)⁻¹*h) := by fun_prop
      simpa only [ContinuousAt,mul_zero] using hCont.continuousAt (x := (0:ℝ))
    have hEq : (fun h => f j (h,x)) =ᶠ[𝓝 0] fun h => (w j x/(j.factorial:ℝ))*h^j := by
      filter_upwards [hη₁.comp_tendsto hT] with h hh
      rw [hFormula,show η ((a j)⁻¹*h) = 1 from hh,mul_one]
    rw [hEq.iteratedDeriv_eq k,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
    split_ifs with hk
    · subst k
      exact div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero j)
    · simp
  obtain ⟨hG,hGlobal,hExact⟩ := smooth_timeJets_of_summable_series f w b
    hSmooth hSummable hBudget hJet
  refine ⟨fun p => ∑' j, f j p,hG,hGlobal,fun p hp => ?_,hExact⟩
  simp [hZero _ p hp]

/-- A single smooth positive leverage realizes all prescribed time jets
of its log square. It equals one outside the compact spatial band. -/
theorem exists_smooth_positive_leverage_of_logTimeJets
    (w : ℕ → ℝ → ℝ) {K : Set ℝ} (hK : IsCompact K)
    (hw : ∀ j, ContDiff ℝ ∞ (w j)) (hwK : ∀ j x, x ∉ K → w j x = 0) :
    ∃ L : ℝ × ℝ → ℝ, ContDiff ℝ ∞ L ∧
      (∃ C : ℝ, 0 < C ∧ ∀ p, C ≤ L p ∧ L p ≤ C⁻¹) ∧
      (∀ k, ∃ C, ∀ p, ‖iteratedFDeriv ℝ k (fun q => L q-1) p‖ ≤ C) ∧
      (∀ p, p ∉ Icc (-1) 1 ×ˢ K → L p = 1) ∧
      (∀ k x, iteratedDeriv k (fun h => Real.log ((L (h,x))^2)) 0 = w k x) ∧
      ∀ x, w 0 x = 0 → L (0,x) = 1 := by
  obtain ⟨g,hg,hBounds,hOutside,hJet⟩ :=
    exists_smooth_compact_timeJet_extension w hK hw hwK
  let L := fun p => Real.exp (g p/2)
  have hL : ContDiff ℝ ∞ L := Real.contDiff_exp.comp (hg.div_const _)
  have hL₁ (p : ℝ × ℝ) (hp : p ∉ Icc (-1) 1 ×ˢ K) : L p = 1 := by
    simp [L,hOutside p hp]
  refine ⟨L,hL,?_,?_,hL₁,?_,?_⟩
  · obtain ⟨C,hC⟩ := hBounds 0
    refine ⟨Real.exp (-C/2),Real.exp_pos _,fun p => ?_⟩
    have hGp : |g p| ≤ C := by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hC p
    rw [← Real.exp_neg,neg_div,neg_neg]
    exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp hGp).1]),
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hGp).2])⟩
  · have hCompact : IsCompact (Icc (-1 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
    have hS : HasCompactSupport (fun p => L p-1) := by
      refine hCompact.of_isClosed_subset isClosed_closure (closure_minimal ?_ hCompact.isClosed)
      intro p hp
      by_contra! h
      exact hp (by change L p - 1 = 0; rw [hL₁ p h,sub_self])
    intro k
    obtain ⟨C,_,hC⟩ := hS.exists_bound_iteratedFDeriv (hL.sub contDiff_const) k
    exact ⟨C,hC k le_rfl⟩
  · intro k x
    have he : (fun h => Real.log ((L (h,x))^2)) = fun h => g (h,x) := by
      funext h
      simp only [L,pow_two,← Real.exp_add,Real.log_exp]
      ring
    rw [he,hJet]
  · intro x hx
    have hz : g (0,x) = 0 := by simpa only [iteratedDeriv_zero,hx] using hJet 0 x
    simp [L,hz]

/-- A compact set inside an open spatial band has a smooth cutoff equal
to one on a neighborhood, with compact support inside the open band. -/
theorem exists_compact_cutoff_one_near_compact
    {D U : Set ℝ} (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ (χ : ℝ → ℝ) (K : Set ℝ), IsCompact K ∧ K ⊆ U ∧ ContDiff ℝ ∞ χ ∧
      (∀ x ∉ K, χ x = 0) ∧ ∀ x ∈ D, χ =ᶠ[𝓝 x] 1 := by
  classical
  choose r hr hBall using fun x : D => Metric.isOpen_iff.mp hU x.1 (hDU x.2)
  let bump := fun x : D => (⟨r x/4,r x/2,div_pos (hr x) (by norm_num),by linarith [hr x]⟩ : ContDiffBump x.1)
  let V := fun x : D => ball x.1 (r x/4)
  have hCover : D ⊆ ⋃ x : D, V x := fun x hx =>
    mem_iUnion.2 ⟨⟨x,hx⟩,mem_ball_self (by
      have h := hr ⟨x,hx⟩
      positivity)⟩
  obtain ⟨s,hs⟩ := hD.elim_finite_subcover V (fun _ => isOpen_ball) hCover
  let K := ⋃ x ∈ s, closedBall x.1 (r x/2)
  let χ := fun y => 1 - ∏ x ∈ s, (1-bump x y)
  have hK : IsCompact K := s.isCompact_biUnion (fun _ _ => isCompact_closedBall _ _)
  have hKU : K ⊆ U := fun y hy => by
    obtain ⟨x,_,hxy⟩ := mem_iUnion₂.1 hy
    apply hBall x
    exact (mem_closedBall.1 hxy).trans_lt (half_lt_self (hr x))
  have hχ : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (contDiff_prod fun x _ => contDiff_const.sub (bump x).contDiff)
  refine ⟨χ,K,hK,hKU,hχ,?_,?_⟩
  · intro y hy
    have h : ∀ x ∈ s, bump x y = 0 := fun x hx =>
      (bump x).zero_of_le_dist (by
        exact le_of_not_ge (fun h => hy (mem_iUnion₂.2 ⟨x,hx,mem_closedBall.2 h⟩)))
    change 1 - (∏ x ∈ s, (1-bump x y)) = 0
    rw [Finset.prod_eq_one (fun x hx => by rw [h x hx,sub_zero]),sub_self]
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.1 (hs hy)
    filter_upwards [(bump x).eventuallyEq_one_of_mem_ball hxy] with z hz
    change 1 - (∏ i ∈ s, (1-bump i z)) = 1
    rw [Finset.prod_eq_zero hx (by rw [show bump x z = 1 from hz,sub_self]),sub_zero]

/-- Local logarithmic jets on an open neighborhood of the observation
set admit one globally smooth positive leverage extension. -/
theorem exists_smooth_positive_leverage_of_local_logTimeJets
    (w : ℕ → ℝ → ℝ) {D U : Set ℝ} (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hw : ∀ j, ContDiffOn ℝ ∞ (w j) U) :
    ∃ (L : ℝ × ℝ → ℝ) (K : Set ℝ), IsCompact K ∧ K ⊆ U ∧ ContDiff ℝ ∞ L ∧
      (∃ C : ℝ, 0 < C ∧ ∀ p, C ≤ L p ∧ L p ≤ C⁻¹) ∧
      (∀ k, ∃ C, ∀ p, ‖iteratedFDeriv ℝ k (fun q => L q-1) p‖ ≤ C) ∧
      (∀ p, p ∉ Icc (-1) 1 ×ˢ K → L p = 1) ∧
      (∀ k x, x ∈ D → iteratedDeriv k (fun h => Real.log ((L (h,x))^2)) 0 = w k x) ∧
      ((∀ x ∈ U, w 0 x = 0) → ∀ x, L (0,x) = 1) := by
  obtain ⟨χ,K,hK,hKU,hχ,hOutside,hOne⟩ := exists_compact_cutoff_one_near_compact hD hU hDU
  let W := fun j x => χ x * w j x
  have hW (j : ℕ) : ContDiff ℝ ∞ (W j) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul (hw j x hx |>.contDiffAt (hU.mem_nhds hx))
    · have hn : x ∈ Kᶜ := fun hxK => hx (hKU hxK)
      have hEq : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 x] W j := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with y hy
        simp [W,hOutside y hy]
      exact contDiffAt_const.congr_of_eventuallyEq hEq.symm
  have hWK (j : ℕ) (x : ℝ) (hx : x ∉ K) : W j x = 0 := by simp [W,hOutside x hx]
  obtain ⟨L,hL,hB,hDerivs,hL₁,hJets,hInit⟩ :=
    exists_smooth_positive_leverage_of_logTimeJets W hK hW hWK
  refine ⟨L,K,hK,hKU,hL,hB,hDerivs,hL₁,?_,?_⟩
  · intro k x hx
    have hχx : χ x = 1 := (hOne x hx).eq_of_nhds
    simpa [W,hχx] using hJets k x
  · intro h₀ x
    apply hInit
    by_cases hx : x ∈ U
    · simp [W,h₀ x hx]
    · exact hWK 0 x (fun h => hx (hKU h))

/-- Vanishing time jets through degree n imply uniform order n+1 contact
on a compact spatial band. The constant uses one bound for the next
normal derivative on the time-space rectangle. -/
theorem uniform_timeJet_contact
    (f g : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {K : Set ℝ} (hK : IsCompact K) {b : ℝ} (hb : 0 < b) (n : ℕ)
    (hJet : ∀ k ≤ n, ∀ x ∈ K, iteratedDeriv k (fun h => f (h,x)) 0 =
      iteratedDeriv k (fun h => g (h,x)) 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 b, ∀ x ∈ K, |f (t,x)-g (t,x)| ≤ C*t^(n+1) := by
  let δ := f-g
  have hδ : ContDiff ℝ ∞ δ := hf.sub hg
  let N := fun p => ‖iteratedFDeriv ℝ (n+1) δ p‖
  have hN : Continuous N := (hδ.continuous_iteratedFDeriv (by simp)).norm
  have hc : IsCompact (Icc 0 b ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨C,hC⟩ := hc.bddAbove_image hN.continuousOn
  have hCN (t x : ℝ) (ht : t ∈ Icc 0 b) (hx : x ∈ K) : N (t,x) ≤ max 0 C :=
    (hC (mem_image_of_mem _ (show (t,x) ∈ Icc 0 b ×ˢ K from ⟨ht,hx⟩))).trans (le_max_right _ _)
  have hF : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  refine ⟨max 0 C/(n.factorial : ℝ),div_nonneg (le_max_left _ _) hF.le,?_⟩
  intro t ht x hx
  let s := fun u => δ (u,x)
  have hPair : ContDiff ℝ ∞ (fun u : ℝ => (u,x)) := contDiff_id.prodMk contDiff_const
  have hS : ContDiff ℝ ∞ s := hδ.comp hPair
  have hNext (u : ℝ) (hu : u ∈ Icc 0 b) :
      ‖iteratedDerivWithin (n+1) s (Icc 0 b) u‖ ≤ max 0 C := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb)
      ((hS.of_le (by simp)).contDiffAt) hu, timeSlice_iteratedDeriv_apply δ hδ]
    have h := (iteratedFDeriv ℝ (n+1) δ (u,x)).le_opNorm (fun _ => ((1:ℝ),(0:ℝ)))
    simp only [Prod.norm_def,norm_one,norm_zero,max_eq_left zero_le_one,
      Finset.prod_const_one,mul_one] at h
    exact h.trans (hCN u x hu hx)
  have hSJet (k : ℕ) (hk : k ≤ n) : iteratedDerivWithin k s (Icc 0 b) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb)
      ((hS.of_le (by simp)).contDiffAt) ⟨le_rfl,hb.le⟩]
    change iteratedDeriv k (fun u => f (u,x)-g (u,x)) 0 = 0
    have hf' : ContDiffAt ℝ (k:ℕ∞ω) (fun u => f (u,x)) 0 :=
      ((hf.comp hPair).of_le (by simp)).contDiffAt
    have hg' : ContDiffAt ℝ (k:ℕ∞ω) (fun u => g (u,x)) 0 :=
      ((hg.comp hPair).of_le (by simp)).contDiffAt
    rw [iteratedDeriv_fun_sub hf' hg',hJet k hk x hx,sub_self]
  have hT : taylorWithinEval s n (Icc 0 b) 0 t = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hSJet k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),smul_zero]
  have hsN : ContDiffOn ℝ (n+1) s (Icc 0 b) := (hS.of_le (by simp)).contDiffOn
  have h := taylor_mean_remainder_bound hb.le hsN ht hNext
  rw [hT,sub_zero,sub_zero,← div_mul_eq_mul_div₀] at h
  exact h

/-- The smooth one-sided exponential has every derivative zero on the nonpositive half-line. -/
theorem iteratedDeriv_expNegInvGlue_eq_zero_of_nonpos (k : ℕ) (x : ℝ) (hx : x ≤ 0) :
    iteratedDeriv k expNegInvGlue x = 0 := by
  induction k generalizing x with
  | zero => simpa using expNegInvGlue.zero_of_nonpos hx
  | succ k ih =>
    have hOn : EqOn (iteratedDeriv (k+1) expNegInvGlue) (fun _ => 0) (Iio 0) := by
      intro y hy
      rw [iteratedDeriv_succ]
      have hG : iteratedDeriv k expNegInvGlue =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hy] with z hz
        exact ih z hz.le
      rw [hG.deriv_eq,deriv_const]
    have hCont : Continuous (iteratedDeriv (k+1) expNegInvGlue) :=
      ContDiff.continuous_iteratedDeriv (n := ∞) (k+1) expNegInvGlue.contDiff (by simp)
    exact hOn.closure hCont continuous_const (by rwa [closure_Iio])

/-- Localized flat perturbations preserve every initial time jet.
At a spatial point where the profile is nonzero they change the extension
at some positive time in every neighborhood of the initial slice. -/
theorem exists_distinct_flat_timeJet_perturbation
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {K : Set ℝ}
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφK : ∀ x ∉ K, φ x = 0)
    {x₀ : ℝ} (hx₀ : φ x₀ ≠ 0) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ p, p ∉ Icc 0 1 ×ˢ K → g p = f p) ∧
      (∀ k x, iteratedDeriv k (fun h => g (h,x)) 0 = iteratedDeriv k (fun h => f (h,x)) 0) ∧
      ∀ ε > 0, ∃ t ∈ Ioo 0 ε, g (t,x₀) ≠ f (t,x₀) := by
  let η : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let R := fun p : ℝ × ℝ => φ p.2 * (expNegInvGlue p.1 * η p.1)
  let g := f+R
  have hR : ContDiff ℝ ∞ R :=
    (hφ.comp contDiff_snd).mul ((expNegInvGlue.contDiff.mul η.contDiff).comp contDiff_fst)
  refine ⟨g,hf.add hR,?_,?_,?_⟩
  · intro p hp
    change f p + R p = f p
    have hr : R p = 0 := by
      by_cases hx : p.2 ∈ K
      · have ht : p.1 ∉ Icc 0 1 := fun ht => hp ⟨ht,hx⟩
        by_cases hn : p.1 ≤ 0
        · simp [R,expNegInvGlue.zero_of_nonpos hn]
        · have h1 : 1 ≤ p.1 := by
            by_contra! h
            exact ht ⟨(le_of_not_ge hn),(le_of_lt h)⟩
          have hη : η p.1 = 0 := η.zero_of_le_dist (by
            simpa only [η,Real.dist_eq,sub_zero,abs_of_nonneg (zero_le_one.trans h1)] using h1)
          simp [R,hη]
      · simp [R,hφK _ hx]
    rw [hr,add_zero]
  · intro k x
    have hLine : ContDiff ℝ ∞ (fun t : ℝ => (t,x)) := contDiff_id.prodMk contDiff_const
    have hF : ContDiffAt ℝ (k:ℕ∞ω) (fun t => f (t,x)) 0 :=
      ((hf.comp hLine).of_le (by simp)).contDiffAt
    have hRR : ContDiffAt ℝ (k:ℕ∞ω) (fun t => R (t,x)) 0 :=
      ((hR.comp hLine).of_le (by simp)).contDiffAt
    rw [show (fun t => g (t,x)) = (fun t => f (t,x)) + (fun t => R (t,x)) from rfl,
      iteratedDeriv_add hF hRR]
    have hNear : (η : ℝ → ℝ) =ᶠ[𝓝 0] fun _ => 1 :=
      η.eventuallyEq_one_of_mem_ball (by simp [η])
    have hEq : (fun t => R (t,x)) =ᶠ[𝓝 0] fun t => φ x * expNegInvGlue t := by
      filter_upwards [hNear] with t ht
      change φ x * (expNegInvGlue t * η t) = _
      rw [show η t = 1 from ht,mul_one]
    rw [hEq.iteratedDeriv_eq k,iteratedDeriv_const_mul_field,iteratedDeriv_expNegInvGlue_eq_zero_of_nonpos k 0 le_rfl,
      mul_zero,add_zero]
  · intro ε hε
    let t := min (ε/2) (1/4:ℝ)
    have ht : 0 < t := lt_min (half_pos hε) (by norm_num)
    have htε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have ht' : t ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
    refine ⟨t,⟨ht,htε⟩,?_⟩
    have hη : η t = 1 := η.one_of_mem_closedBall (by
      simpa only [mem_closedBall,η,Real.dist_eq,sub_zero,abs_of_nonneg ht.le] using ht')
    have hr : R (t,x₀) ≠ 0 := by
      simp only [R,hη,mul_one]
      exact mul_ne_zero hx₀ (expNegInvGlue.pos_of_pos ht).ne'
    intro heq
    exact hr (by change f (t,x₀) + R (t,x₀) = f (t,x₀) at heq; linarith)

end DufetelleMath.Analysis

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A smooth Borel extension in time with a compactly supported spatial parameter. -/

open Filter Function Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.Analysis

private theorem timeSlice_iteratedDeriv (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun h => f (h,x)) 0 =
      iteratedFDeriv ℝ k f (0,x) (fun _ => (1,0)) := by
  let L := ContinuousLinearMap.inl ℝ ℝ ℝ
  let g := fun p : ℝ × ℝ => f (p+(0,x))
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have h := congrArg (fun d : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ =>
      d (fun _ => 1)) (L.iteratedFDeriv_comp_right hg 0 (show (k : ℕ∞ω) ≤ ∞ by simp))
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at h
  simpa only [Finset.prod_const_one,one_smul,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    L,ContinuousLinearMap.inl_apply,g,iteratedFDeriv_comp_add_right,Prod.mk_add_mk,zero_add,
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
  rw [timeSlice_iteratedDeriv g hg,hSum]
  have hSm : Summable (fun j => iteratedFDeriv ℝ k (f j) (0,x)) :=
    Summable.of_norm_bounded (hb k) (fun j => hB k j (0,x))
  let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ
    (fun _ => (1,0))
  change E (∑' j, iteratedFDeriv ℝ k (f j) (0,x)) = _
  rw [E.map_tsum hSm]
  simp only [E,ContinuousMultilinearMap.apply_apply,← timeSlice_iteratedDeriv _ (hf _),hJet]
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

end DufetelleMath.Analysis

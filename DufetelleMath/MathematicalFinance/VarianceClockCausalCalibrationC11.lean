/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ContractiveFixedPointC11
import DufetelleMath.MathematicalFinance.VarianceClockRootCurveDerivative
import DufetelleMath.MathematicalFinance.VarianceClockExponentialFeedback

/-! Locally Lipschitz derivatives of exact variance-clock calibration branches. -/

open Set Filter
open scoped Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DufetelleMath.MathematicalFinance

/-- A causal calibration branch with a uniform root-update remainder
has a locally Lipschitz derivative in the usual uniform norm. -/
theorem fderiv_varianceClock_causalCalibration_local_lipschitz
    {T : ℝ} (hT : 0 ≤ T) :
    let P := C(Icc (0 : ℝ) T,ℝ)
    ∀ (Φ : P × P → P) (u : P → P) (DΦ : P → P × P →L[ℝ] P)
      (g₀ : P) (U : Set P) {R K rate L M : ℝ},
      0 < R → 0 ≤ K → 0 < rate → K/Real.sqrt (2*rate) < 1 → 0 ≤ L → 0 ≤ M →
      (∀ g ∈ Metric.ball g₀ R, U ∈ 𝓝 (u g)) →
      (∀ g ∈ Metric.ball g₀ R, Φ (g,u g) = u g) →
      (∀ g ∈ Metric.ball g₀ R, HasFDerivAt Φ (DΦ g) (g,u g)) →
      (∀ g ∈ Metric.ball g₀ R, ∀ v ∈ U, ∀ w ∈ U, ∀ t : Icc (0 : ℝ) T,
        |Φ (g,v) t-Φ (g,w) t| ≤ K*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),
          (v (projIcc 0 T hT s)-w (projIcc 0 T hT s))^2)) →
      (∀ g ∈ Metric.ball g₀ R, ∀ g' ∈ Metric.ball g₀ R, ∀ v ∈ U,
        ‖varianceCurveExpScale (-rate) (Φ (g',v))-varianceCurveExpScale (-rate) (Φ (g,v))‖ ≤ L*‖g'-g‖) →
      (∀ g ∈ Metric.ball g₀ R, ∀ g' ∈ Metric.ball g₀ R,
        ‖Φ (g',u g')-Φ (g,u g)-DΦ g (g'-g,u g'-u g)‖ ≤ M*‖(g'-g,u g'-u g)‖^2) →
      (∀ g ∈ Metric.ball g₀ R, HasFDerivAt u (fderiv ℝ u g) g) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ Metric.closedBall g₀ (R/4), ∀ g' ∈ Metric.closedBall g₀ (R/4),
        ‖fderiv ℝ u g'-fderiv ℝ u g‖ ≤ C*‖g'-g‖ := by
  intro P Φ u DΦ g₀ U R K rate L M hR hK hRate hη hL hM hInterior hFixed hDeriv hCausal hParameter hRem
  let S := (varianceCurveExpScaleEquiv (T := T) (-rate)).toContinuousLinearMap
  let B := (varianceCurveExpScaleEquiv (T := T) rate).toContinuousLinearMap
  let η := K/Real.sqrt (2*rate)
  let A := (ContinuousLinearMap.fst ℝ P P).prod (B.comp (ContinuousLinearMap.snd ℝ P P))
  let branch := fun g : P => S (u g)
  let update := fun p : P × P => S (Φ (p.1,B p.2))
  let DUpdate := fun g : P => S.comp ((DΦ g).comp A)
  have hBS (f : P) : B (S f) = f := by
    change varianceCurveExpScale rate (varianceCurveExpScale (-rate) f) = f
    exact varianceCurveExpScale_cancel rate f
  have hη₀ : 0 ≤ η := div_nonneg hK (Real.sqrt_nonneg _)
  have hη₁ : 0 < 1-η := sub_pos.mpr hη
  have hClosedFixed (g : P) (hg : g ∈ Metric.ball g₀ R) : update (g,branch g) = branch g := by
    change S (Φ (g,B (S (u g)))) = S (u g)
    rw [hBS,hFixed g hg]
  have hBelong (g : P) (hg : g ∈ Metric.ball g₀ R) : u g ∈ U := mem_of_mem_nhds (hInterior g hg)
  let C₀ := L/(1-η)
  have hC₀ : 0 ≤ C₀ := div_nonneg hL hη₁.le
  have hBranchLip (g : P) (hg : g ∈ Metric.ball g₀ R) (g' : P) (hg' : g' ∈ Metric.ball g₀ R) :
      ‖branch g'-branch g‖ ≤ C₀*‖g'-g‖ := by
    have hState := norm_varianceCurveExpScale_sub_le hT hK hRate
      (hCausal g' hg' (u g') (hBelong g' hg') (u g) (hBelong g hg))
    change ‖S (Φ (g',u g'))-S (Φ (g',u g))‖ ≤ η*‖branch g'-branch g‖ at hState
    have hData := hParameter g hg g' hg' (u g) (hBelong g hg)
    change ‖S (Φ (g',u g))-S (Φ (g,u g))‖ ≤ L*‖g'-g‖ at hData
    have hNorm : ‖branch g'-branch g‖ ≤ η*‖branch g'-branch g‖+L*‖g'-g‖ := by
      calc
        _ = ‖S (Φ (g',u g'))-S (Φ (g,u g))‖ := by rw [hFixed g' hg',hFixed g hg]
        _ ≤ _ := (norm_sub_le_norm_sub_add_norm_sub _ (S (Φ (g',u g))) _).trans (add_le_add hState hData)
    dsimp only [C₀]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hη₁).mpr
    linarith only [hNorm]
  have hFeed (g : P) (hg : g ∈ Metric.ball g₀ R) :
      ‖(DUpdate g).comp (ContinuousLinearMap.inr ℝ P P)‖ ≤ η := by
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hInterior g hg)
    have h := norm_varianceClock_weighted_feedback_le hT Φ g (u g) (DΦ g) (hDeriv g hg) hK hRate hr
      (fun v hv => hCausal g hg v (hBall (by rw [Metric.mem_ball,dist_eq_norm]; exact hv)) (u g) (hBelong g hg))
    have he : A.comp (ContinuousLinearMap.inr ℝ P P) = (ContinuousLinearMap.inr ℝ P P).comp B := by
      ext v <;> simp [A]
    unfold DUpdate
    rw [ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc,he]
    exact h
  let M₀ := ‖S‖*M*(max 1 ‖B‖)^2
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hRemainder (g : P) (hg : g ∈ Metric.ball g₀ R) (g' : P) (hg' : g' ∈ Metric.ball g₀ R) :
      ‖update (g',branch g')-update (g,branch g)-DUpdate g (g'-g,branch g'-branch g)‖ ≤
        M₀*‖(g'-g,branch g'-branch g)‖^2 := by
    have hInc : B (branch g'-branch g) = u g'-u g := by
      change B (S (u g')-S (u g)) = _
      rw [map_sub,hBS,hBS]
    have hA : A (g'-g,branch g'-branch g) = (g'-g,u g'-u g) := by
      change (g'-g,B (branch g'-branch g)) = _
      rw [hInc]
    change ‖S (Φ (g',B (S (u g'))))-S (Φ (g,B (S (u g))))-
        S (DΦ g (A (g'-g,branch g'-branch g)))‖ ≤ _
    rw [hBS,hBS,hA,← map_sub,← map_sub]
    have hNorm : ‖(g'-g,u g'-u g)‖ ≤ max 1 ‖B‖*‖(g'-g,branch g'-branch g)‖ := by
      let δg := g'-g
      let δu := branch g'-branch g
      change max ‖δg‖ ‖u g'-u g‖ ≤ max 1 ‖B‖*max ‖δg‖ ‖δu‖
      have hMg := le_max_left ‖δg‖ ‖δu‖
      have hMu := le_max_right ‖δg‖ ‖δu‖
      apply max_le
      · exact (one_mul ‖δg‖).symm.le.trans (mul_le_mul (le_max_left _ _) hMg (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))
      · rw [← hInc]
        exact (B.le_opNorm _).trans (mul_le_mul (le_max_right _ _) hMu (norm_nonneg _) (by positivity))
    refine (S.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hRem g hg g' hg') (norm_nonneg _)).trans ?_)
    calc
      _ ≤ ‖S‖*(M*(max 1 ‖B‖*‖(g'-g,branch g'-branch g)‖)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hNorm 2) hM) (norm_nonneg S)
      _ = _ := by dsimp only [M₀]; ring
  obtain ⟨hD,_,hDL⟩ := Analysis.fderiv_fixedPoint_local_lipschitz_of_uniform_remainder
    update branch DUpdate g₀ hR hη hM₀ hClosedFixed hBranchLip hFeed hRemainder
  have hAt (g : P) (hg : g ∈ Metric.ball g₀ R) : HasFDerivAt u (B.comp (fderiv ℝ branch g)) g := by
    have he := B.hasFDerivAt.comp g (hD g hg)
    have hEq : B ∘ branch = u := funext (fun k => hBS (u k))
    rwa [hEq] at he
  refine ⟨fun g hg => by rw [(hAt g hg).fderiv]; exact hAt g hg,
    ‖B‖*(6*((1-η)⁻¹*M₀*(max 1 C₀)^2)),by positivity,?_⟩
  intro g hg g' hg'
  have hIn (x : P) (hx : x ∈ Metric.closedBall g₀ (R/4)) : x ∈ Metric.ball g₀ R := by
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    linarith only [hx,hR]
  rw [(hAt g (hIn g hg)).fderiv,(hAt g' (hIn g' hg')).fderiv,← ContinuousLinearMap.comp_sub]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (hDL g hg g' hg') (norm_nonneg _))).trans_eq (by ring)

/-- The positive variance-clock calibration is differentiable with a
locally Lipschitz derivative when the occupation curve has a uniform
quadratic expansion on the control band. -/
theorem exists_weightedVarianceCurve_calibration_localC11 {T : ℝ} (hT : 0 ≤ T) :
    let P := C(Icc (0 : ℝ) T,ℝ)
    ∀ (moment : P → P) (g₀ : P) (U : Set P) {R gmin gmax mmin mmax K L C : ℝ},
      0 < R → 0 < gmin → 0 < mmin → mmin ≤ mmax → 0 ≤ K → 0 ≤ L → 0 ≤ C →
      (∀ g ∈ Metric.ball g₀ R, ∀ t, g t ∈ Icc gmin gmax) →
      (∀ v : P, (∀ t, 0 < v t) → ∀ t, moment v t ∈ Icc mmin mmax) →
      (∀ v : P, (∀ t, v t ∈ Icc (Real.sqrt (gmin/mmax)) (Real.sqrt (gmax/mmin))) → U ∈ 𝓝 v) →
      (∀ v ∈ U, ∀ t, 0 < v t) →
      (∀ v ∈ U, ∀ w ∈ U, ∀ t : Icc (0 : ℝ) T, |moment v t-moment w t| ≤ K*
        Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (v (projIcc 0 T hT s)-w (projIcc 0 T hT s))^2)) →
      (∀ v ∈ U, ∃ DM : P →L[ℝ] P, ∀ w ∈ U,
        ‖moment w-moment v‖ ≤ L*‖w-v‖ ∧ ‖moment w-moment v-DM (w-v)‖ ≤ C*‖w-v‖^2) →
      ∃ u : P → P, (∀ g ∈ Metric.ball g₀ R, (∀ t, 0 < u g t) ∧
          (∀ t, (u g t)^2*moment (u g) t = g t) ∧
          ∀ v, (∀ t, 0 < v t) → (∀ t, (v t)^2*moment v t = g t) → v = u g) ∧
        (∀ g ∈ Metric.ball g₀ R, HasFDerivAt u (fderiv ℝ u g) g) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ Metric.closedBall g₀ (R/4), ∀ g' ∈ Metric.closedBall g₀ (R/4),
          ‖fderiv ℝ u g'-fderiv ℝ u g‖ ≤ B*‖g'-g‖ := by
  classical
  intro P moment g₀ U R gmin gmax mmin mmax K L C hR hgmin hm hMM hK hL hC hTarget
    hMoment hInterior hPos hCausal hQuadratic
  let lower := Real.sqrt (gmin/mmax)
  let upper := Real.sqrt (gmax/mmin)
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  have hMarketBase : g₀ ∈ Metric.ball g₀ R := by simpa only [Metric.mem_ball,dist_self] using hR
  have hgmax : 0 < gmax := hgmin.trans_le ((hTarget g₀ hMarketBase t₀).1.trans (hTarget g₀ hMarketBase t₀).2)
  have hLower : 0 < lower := Real.sqrt_pos.mpr (div_pos hgmin (hm.trans_le hMM))
  have hU : 0 ≤ upper := Real.sqrt_nonneg _
  let Φ : P × P → P := fun p =>
    ⟨fun t => Real.sqrt (p.1 t/max mmin (moment p.2 t)),
      Real.continuous_sqrt.comp (p.1.continuous.div (continuous_const.max (moment p.2).continuous)
        (fun t => (hm.trans_le (le_max_left mmin (moment p.2 t))).ne'))⟩
  have hΦ (g v : P) (hv : ∀ t, 0 < v t) (t : Icc (0 : ℝ) T) : Φ (g,v) t = Real.sqrt (g t/moment v t) := by
    change Real.sqrt (g t/max mmin (moment v t)) = _
    rw [max_eq_right (hMoment v hv t).1]
  have hΦBand (g v : P) (hg : g ∈ Metric.ball g₀ R) (hv : ∀ t, 0 < v t) (t : Icc (0 : ℝ) T) :
      Φ (g,v) t ∈ Icc lower upper := by
    rw [hΦ g v hv t]
    exact weightedVarianceClock_sqrt_bounds hgmin hm (hTarget g hg t).1 (hTarget g hg t).2
      (hMoment v hv t).1 (hMoment v hv t).2
  have hΦRoot (g v : P) (hg : g ∈ Metric.ball g₀ R) (hv : ∀ t, 0 < v t) (t : Icc (0 : ℝ) T) :
      g t = (Φ (g,v) t)^2*moment v t := by
    rw [hΦ g v hv t,Real.sq_sqrt (div_nonneg (hgmin.le.trans (hTarget g hg t).1)
      (hm.le.trans (hMoment v hv t).1)),div_mul_cancel₀ _ (hm.trans_le (hMoment v hv t).1).ne']
  have hExists (g : P) (hg : g ∈ Metric.ball g₀ R) :=
    existsUnique_weightedVarianceCurve_calibration hT g moment hgmin hm hMM hK (hTarget g hg) hMoment
      (fun v w hv hw => hCausal v (mem_of_mem_nhds (hInterior v hv)) w (mem_of_mem_nhds (hInterior w hw)))
  let u : P → P := fun g => if hg : g ∈ Metric.ball g₀ R then Classical.choose (hExists g hg) else 0
  have hSolved (g : P) (hg : g ∈ Metric.ball g₀ R) : (∀ t, 0 < u g t) ∧
      (∀ t, (u g t)^2*moment (u g) t = g t) ∧
      ∀ v, (∀ t, 0 < v t) → (∀ t, (v t)^2*moment v t = g t) → v = u g := by
    have h := Classical.choose_spec (hExists g hg)
    have he : u g = Classical.choose (hExists g hg) := dite_eq_left hg
    rw [he]
    exact ⟨h.1.1,h.1.2,fun v hv hEq => h.2 v ⟨hv,hEq⟩⟩
  have hFixed (g : P) (hg : g ∈ Metric.ball g₀ R) : Φ (g,u g) = u g := by
    ext t
    rw [hΦ g (u g) (hSolved g hg).1 t,← (hSolved g hg).2.1 t,
      mul_div_cancel_right₀ _ (hm.trans_le (hMoment _ (hSolved g hg).1 t).1).ne',
      Real.sqrt_sq ((hSolved g hg).1 t).le]
  have hUopen (g : P) (hg : g ∈ Metric.ball g₀ R) : U ∈ 𝓝 (u g) := by
    apply hInterior
    intro t
    rw [← hFixed g hg]
    exact hΦBand g (u g) hg (hSolved g hg).1 t
  have hUallowed (g : P) (hg : g ∈ Metric.ball g₀ R) : u g ∈ U := mem_of_mem_nhds (hUopen g hg)
  let B := (mmax*((1+upper^2*L)/(2*lower*mmin))^2+
    2*upper*((1+upper^2*L)/(2*lower*mmin))*L+upper^2*C)/(2*lower*mmin)
  have hDen : 0 < 2*lower*mmin := by positivity
  have hS : 0 ≤ (1+upper^2*L)/(2*lower*mmin) := div_nonneg (by positivity) hDen.le
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg (hm.le.trans hMM) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hU) hS) hL))
      (mul_nonneg (sq_nonneg _) hC)) hDen.le
  have hDExist (g : P) (hg : g ∈ Metric.ball g₀ R) : ∃ D : P × P →L[ℝ] P,
      HasFDerivAt Φ D (g,u g) ∧ ∀ g' ∈ Metric.ball g₀ R,
        ‖Φ (g',u g')-Φ (g,u g)-D (g'-g,u g'-u g)‖ ≤ B*‖(g'-g,u g'-u g)‖^2 := by
    let admissible : Set (P × P) := {k | g+k.1 ∈ Metric.ball g₀ R ∧ u g+k.2 ∈ U}
    have hN₁ : Tendsto (fun k : P × P => g+k.1) (𝓝 0) (𝓝 g) := by
      have h := (continuous_const (y := g) |>.add continuous_fst).continuousAt (x := (0 : P × P))
      change Tendsto (fun k : P × P => g+k.1) (𝓝 0) (𝓝 (g+(0 : P))) at h
      simpa only [add_zero] using h
    have hN₂ : Tendsto (fun k : P × P => u g+k.2) (𝓝 0) (𝓝 (u g)) := by
      have h := (continuous_const (y := u g) |>.add continuous_snd).continuousAt (x := (0 : P × P))
      change Tendsto (fun k : P × P => u g+k.2) (𝓝 0) (𝓝 (u g+(0 : P))) at h
      simpa only [add_zero] using h
    have hNear : admissible ∈ 𝓝 0 := (hN₁.eventually (Metric.isOpen_ball.mem_nhds hg)).and
      (hN₂.eventually (hUopen g hg))
    obtain ⟨DM,hDM⟩ := hQuadratic (u g) (hUallowed g hg)
    have hChange (k : P × P) : (g,u g)+k = (g+k.1,u g+k.2) := rfl
    obtain ⟨D,hD,_,hRemainder⟩ := exists_varianceClock_rootCurveUpdate_hasFDerivAt Φ moment (g,u g) DM
      admissible hNear hLower hm hU (hm.le.trans hMM) hL hC
      (hMoment (u g) (hSolved g hg).1)
      (fun k hk t => hΦBand _ _ hk.1 (hPos _ hk.2) t)
      (fun k hk t => hΦRoot _ _ hk.1 (hPos _ hk.2) t)
      (fun k hk => by simpa only [add_sub_cancel_left] using (hDM _ hk.2).1)
      (fun k hk => by simpa only [add_sub_cancel_left] using (hDM _ hk.2).2)
    refine ⟨D,hD,fun g' hg' => ?_⟩
    let k : P × P := (g'-g,u g'-u g)
    have hEq : (g,u g)+k = (g',u g') := by
      rw [hChange]
      congr 1 <;> (dsimp only [k]; abel)
    have hk : k ∈ admissible := by
      change ((g,u g)+k).1 ∈ Metric.ball g₀ R ∧ ((g,u g)+k).2 ∈ U
      rw [hEq]
      exact ⟨hg',hUallowed g' hg'⟩
    have h := hRemainder k hk
    rw [hEq] at h
    exact h
  choose DΦaux hDΦ hDRem using hDExist
  let DΦ (g : P) := if hg : g ∈ Metric.ball g₀ R then DΦaux g hg else 0
  let Q := Real.sqrt gmax/(2*mmin*Real.sqrt mmin)*K
  let rate := Q^2+1
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hRate : 0 < rate := by dsimp only [rate]; positivity
  have hSmall : Q/Real.sqrt (2*rate) < 1 := by
    have hs : 0 < Real.sqrt (2*rate) := by positivity
    apply (div_lt_iff₀ hs).mpr
    rw [one_mul]
    have hSq : Q^2 < 2*rate := by dsimp only [rate]; nlinarith only [sq_nonneg Q]
    have he := Real.sq_sqrt (show 0 ≤ 2*rate by positivity)
    by_contra! hToo
    linarith only [hSq,he,pow_le_pow_left₀ hs.le hToo 2]
  have hCausalΦ (g : P) (hg : g ∈ Metric.ball g₀ R) (v : P) (hv : v ∈ U) (w : P) (hw : w ∈ U)
      (t : Icc (0 : ℝ) T) : |Φ (g,v) t-Φ (g,w) t| ≤ Q*
      Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (v (projIcc 0 T hT s)-w (projIcc 0 T hT s))^2) := by
    rw [hΦ g v (hPos v hv),hΦ g w (hPos w hw)]
    have h := abs_weightedVarianceClock_update_sub_le (hgmin.le.trans (hTarget g hg t).1) (hTarget g hg t).2 hm
      (hMoment v (hPos v hv) t).1 (hMoment w (hPos w hw) t).1
    exact h.trans ((mul_le_mul_of_nonneg_left (hCausal v hv w hw t) (by positivity)).trans_eq
      (by dsimp only [Q]; ring))
  let L₀ := (2*lower*mmin)⁻¹
  have hL₀ : 0 ≤ L₀ := by dsimp only [L₀]; positivity
  have hParam (g : P) (hg : g ∈ Metric.ball g₀ R) (g' : P) (hg' : g' ∈ Metric.ball g₀ R)
      (v : P) (hv : v ∈ U) :
      ‖varianceCurveExpScale (-rate) (Φ (g',v))-varianceCurveExpScale (-rate) (Φ (g,v))‖ ≤ L₀*‖g'-g‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hL₀ (norm_nonneg _))).mpr
    intro t
    have hRaw := abs_varianceClock_rootUpdate_sub_le hm hLower (hMoment v (hPos v hv) t).1
      (hΦBand g v hg (hPos v hv) t).1 (hΦBand g' v hg' (hPos v hv) t).1
      (hΦBand g' v hg' (hPos v hv) t).2 (hΦRoot g v hg (hPos v hv) t) (hΦRoot g' v hg' (hPos v hv) t)
    simp only [sub_self,abs_zero,mul_zero,add_zero,div_eq_mul_inv] at hRaw
    have hExp : Real.exp (-rate*t.val) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hRate.le) t.2.1)
    simp only [ContinuousMap.sub_apply,varianceCurveExpScale_apply,← mul_sub,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ 1*|Φ (g',v) t-Φ (g,v) t| := mul_le_mul_of_nonneg_right hExp (abs_nonneg _)
      _ ≤ L₀*|g' t-g t| := by rw [one_mul,mul_comm]; exact hRaw
      _ ≤ _ := mul_le_mul_of_nonneg_left ((g'-g).norm_coe_le_norm t) hL₀
  obtain ⟨hDeriv,hModulus⟩ := fderiv_varianceClock_causalCalibration_local_lipschitz hT
    Φ u DΦ g₀ U hR hQ hRate hSmall hL₀ hB hUopen hFixed
    (fun g hg => by simpa only [DΦ,dite_eq_left hg] using hDΦ g hg)
    hCausalΦ hParam (fun g hg => by simpa only [DΦ,dite_eq_left hg] using hDRem g hg)
  exact ⟨u,hSolved,hDeriv,hModulus⟩

end DufetelleMath.MathematicalFinance

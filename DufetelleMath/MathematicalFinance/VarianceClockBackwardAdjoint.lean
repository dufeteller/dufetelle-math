/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockJacobian
import Foundations.MeasureTheory.SquareIntegrableKernelTranspose
import DufetelleMath.MathematicalFinance.VarianceClockCausalKernel
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Backward variance-clock adjoints and recalibrated price sensitivity. -/

open Filter MeasureTheory Set DufetelleMath.MeasureTheory
open scoped ENNReal Interval InnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace DufetelleMath.MathematicalFinance

private theorem real_L2_inner_continuous_left
    {T : ℝ} (k : C(Icc (0 : ℝ) T,ℝ)) (v : Lp ℝ 2 (varianceClockTimeMeasure T)) :
    let ν := varianceClockTimeMeasure T
    ⟪ContinuousMap.toLp 2 ν ℝ k,v⟫_ℝ = ∫ t,k t*v t ∂ν := by
  intro ν
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν k] with t ht
  rw [ht,Real.inner_apply,mul_comm]

/-- The square-integrable adjoint of the occupation Jacobian has the
backward Volterra formula and solves the adjoint equation uniquely. -/
theorem exists_varianceClock_backward_L2_adjoint
    {T : ℝ} (hT : 0 ≤ T) (a b : C(Icc (0 : ℝ) T,ℝ))
    (ha : ∀ t, a t ≠ 0) (D : C(Icc (0 : ℝ) T,ℝ) →L[ℝ] C(Icc (0 : ℝ) T,ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ k t, |D k t| ≤ K*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),(k (projIcc 0 T hT s))^2)) :
    let I := Icc (0 : ℝ) T
    let ν := varianceClockTimeMeasure T
    let P := C(I,ℝ)
    let H := Lp ℝ 2 ν
    let e := ContinuousMap.toLp (E := ℝ) 2 ν ℝ
    ∃ (R : I × I → ℝ) (J : H ≃L[ℝ] H) (F : P ≃L[ℝ] P),
      Measurable R ∧ (∀ t s, t < s → R (t,s) = 0) ∧
      (∀ k t, D k t = ∫ s,R (t,s)*k s ∂ν) ∧
      (∀ k, F k = a*k+b*D k) ∧ (∀ k, J.symm (e k) = e (F.symm k)) ∧
      (∀ v : H, ∀ᵐ s ∂ν, (J.toContinuousLinearMap.adjoint v) s =
        a s*v s + ∫ t in Ici s,R (t,s)*(b t*v t) ∂ν) ∧
      (∀ p : H, ∃! v : H, ∀ᵐ s ∂ν, p s =
        a s*v s + ∫ t in Ici s,R (t,s)*(b t*v t) ∂ν) := by
  intro I ν P H e
  obtain ⟨R,hR,hRow⟩ := exists_varianceClock_joint_causal_kernel hT D hK hBound
  obtain ⟨J,F,hF,hJ,hJInv⟩ := exists_varianceClock_causalL2_jacobian hT a b ha D hK hBound
  have hProd : MemLp R 2 (ν.prod ν) :=
    memLp_two_prod_of_uniform_rows hR (fun t => ⟨(hRow t).1,(hRow t).2.1⟩)
  let L := J.toContinuousLinearMap.adjoint
  have hSupport (t s : I) : t < s → R (t,s) = 0 := (hRow t).2.2.1 s
  have hForward (k : P) (t : I) : D k t = ∫ s,R (t,s)*k s ∂ν := (hRow t).2.2.2 k
  have hForm (v : H) : ∀ᵐ s ∂ν, L v s =
      a s*v s + ∫ t in Ici s,R (t,s)*(b t*v t) ∂ν := by
    let f := fun t => b t*v t
    let y := fun t => a t*v t
    have hTop (c : P) : MemLp c ∞ ν := MemLp.of_bound c.continuous.aestronglyMeasurable ‖c‖
      (ae_of_all _ c.norm_coe_le_norm)
    have hA (c : P) : MemLp (fun t => c t*v t) 2 ν := (hTop c).fun_mul (Lp.memLp v)
    let r := fun s => ∫ t,R (t,s)*f t ∂ν
    obtain ⟨hr,hSwap⟩ := squareIntegrable_kernel_transpose hProd (hA b)
    have hZ : MemLp (y+r) 2 ν := (hA a).add hr
    let z := hZ.toLp (y+r)
    have he (k : P) : ⟪e k,L v⟫_ℝ = ⟪e k,z⟫_ℝ := by
      rw [show L = _ from rfl,ContinuousLinearMap.adjoint_inner_right]
      change ⟪J (e k),v⟫_ℝ = ⟪e k,z⟫_ℝ
      rw [hJ,hF,real_L2_inner_continuous_left,real_L2_inner_continuous_left]
      have hk : MemLp k 2 ν := (hTop k).mono_exponent le_top
      have hDY : MemLp (D k) 2 ν := (hTop (D k)).mono_exponent le_top
      have hI₁ : Integrable (fun t => k t*y t) ν := hk.integrable_mul (hA a)
      have hI₂ : Integrable (fun t => D k t*f t) ν := hDY.integrable_mul (hA b)
      have hI₃ : Integrable (fun t => k t*r t) ν := hk.integrable_mul hr
      calc
        _ = (∫ t,k t*y t ∂ν)+(∫ t,D k t*f t ∂ν) := by
          rw [← integral_add hI₁ hI₂]
          apply integral_congr_ae
          refine ae_of_all _ (fun t => ?_)
          simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,y,f]
          ring
        _ = (∫ t,k t*y t ∂ν)+∫ t,k t*r t ∂ν := by
          simp_rw [hForward]
          rw [hSwap hk]
        _ = _ := by
          rw [← integral_add hI₁ hI₃]
          apply integral_congr_ae
          filter_upwards [hZ.coeFn_toLp] with t ht
          change k t*y t+k t*r t = k t*z t
          rw [show z t = _ from ht,Pi.add_apply,mul_add]
    have hEq : L v = z := by
      apply ext_inner_left ℝ
      have hf : (fun w : H => ⟪w,L v⟫_ℝ) = fun w : H => ⟪w,z⟫_ℝ :=
        (ContinuousMap.toLp_denseRange ℝ ν ℝ (by norm_num)).equalizer
          (continuous_id.inner (continuous_const (y := L v))) (continuous_id.inner (continuous_const (y := z))) (funext he)
      exact congrFun hf
    filter_upwards [hZ.coeFn_toLp] with s hs
    rw [hEq,show z s = _ from hs]
    change y s+r s = _
    congr 1
    rw [← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    refine ae_of_all _ (fun t => ?_)
    by_cases ht : s ≤ t
    · rw [indicator_of_mem (show t ∈ Ici s from ht)]
    · rw [indicator_of_notMem (show t ∉ Ici s from ht)]
      change R (t,s)*f t = 0
      rw [hSupport t s (lt_of_not_ge ht),zero_mul]
  let M := J.symm.toContinuousLinearMap.adjoint
  have hLM : L.comp M = ContinuousLinearMap.id ℝ H := by
    have h := congrArg ContinuousLinearMap.adjoint
      (show J.symm.toContinuousLinearMap.comp J.toContinuousLinearMap = ContinuousLinearMap.id ℝ H
        from ContinuousLinearMap.ext J.symm_apply_apply)
    rwa [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at h
  have hML : M.comp L = ContinuousLinearMap.id ℝ H := by
    have h := congrArg ContinuousLinearMap.adjoint
      (show J.toContinuousLinearMap.comp J.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ H
        from ContinuousLinearMap.ext J.apply_symm_apply)
    rwa [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at h
  refine ⟨R,J,F,hR,hSupport,hForward,hF,hJInv,hForm,?_⟩
  intro p
  have hP : L (M p) = p := congrArg (fun A : H →L[ℝ] H => A p) hLM
  refine ⟨M p,by simpa only [hP] using hForm (M p),?_⟩
  intro v hv
  have hv' : L v = p := by
    apply Lp.ext
    filter_upwards [hForm v,hv] with s hs hps
    exact hs.trans hps.symm
  exact (congrArg (fun A : H →L[ℝ] H => A v) hML).symm.trans (congrArg M hv')


/-- An L² height sensitivity and quadratic height-price remainder give
the recalibrated price sensitivity through the backward adjoint equation. -/
theorem exists_varianceClock_calibrated_price_L2_adjoint
    {T : ℝ} (hT : 0 ≤ T) :
    let I := Icc (0 : ℝ) T
    let ν := varianceClockTimeMeasure T
    let P := C(I,ℝ)
    let H := Lp ℝ 2 ν
    ∀ (G U : P → P) (price : P → ℝ) (g : P) (D DU : P →L[ℝ] P) (DP : P →L[ℝ] ℝ)
      {K C₀ C₁ C₂ : ℝ}, 0 ≤ K → 0 ≤ C₀ → 0 ≤ C₁ → 0 ≤ C₂ →
      (∀ t, 0 < U g t) → (∀ t, 0 < G (U g) t) →
      HasFDerivAt G D (U g) → HasFDerivAt U DU g → HasFDerivAt price DP (U g) →
      (∀ᶠ g' in 𝓝 g, (U g')^2*G (U g') = g') →
      (∀ k t, |D k t| ≤ K*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),(k (projIcc 0 T hT s))^2)) →
      (∀ k, ‖DP k‖ ≤ C₀*‖ContinuousMap.toLp 2 ν ℝ k‖) →
      (∀ᶠ u' in 𝓝 (U g), |price u'-price (U g)-DP (u'-U g)| ≤ C₁*‖u'-U g‖^2) →
      (∀ᶠ g' in 𝓝 g, ‖U g'-U g-DU (g'-g)‖ ≤ C₂*‖g'-g‖^2) →
      ∃ (R : I × I → ℝ) (p v : H),
        Measurable R ∧ (∀ t s, t < s → R (t,s) = 0) ∧
        (∀ k t, D k t = ∫ s,R (t,s)*k s ∂ν) ∧
        (∀ k, DP k = ∫ t,p t*k t ∂ν) ∧
        (∀ᵐ s ∂ν, p s = 2*U g s*G (U g) s*v s + ∫ t in Ici s,R (t,s)*((U g t)^2*v t) ∂ν) ∧
        (∀ w : H, (∀ᵐ s ∂ν, p s = 2*U g s*G (U g) s*w s +
          ∫ t in Ici s,R (t,s)*((U g t)^2*w t) ∂ν) → w = v) ∧
        HasFDerivAt (price ∘ U) (DP.comp DU) g ∧
        (∀ k, (DP.comp DU) k = ∫ t,v t*k t ∂ν) ∧
        ∃ C ≥ 0, ∀ᶠ g' in 𝓝 g, |price (U g')-price (U g)-(∫ t,v t*(g'-g) t ∂ν)| ≤ C*‖g'-g‖^2 := by
  intro I ν P H G U price g D DU DP K C₀ C₁ C₂ hK hC₀ hC₁ hC₂ hu hm hD hU hDP hCal hCausal hLp hQR hUR
  let u := U g
  let a := (u+u)*G u
  let b := u^2
  have ha' (t : I) : a t = 2*u t*G u t := by
    change (u t+u t)*G u t = 2*u t*G u t
    ring
  have ha (t : I) : a t ≠ 0 := by rw [ha']; exact (mul_pos (mul_pos (by norm_num) (hu t)) (hm t)).ne'
  obtain ⟨R,J,F,hR,hS,hRD,hF,hInv,hAdj,hUnique⟩ := exists_varianceClock_backward_L2_adjoint
    hT a b ha D hK hCausal
  obtain ⟨p,⟨_,hPair⟩,_⟩ := DufetelleMath.MeasureTheory.existsUnique_L2_adjoint_of_continuousMap_bound
    ν DP hC₀ hLp
  obtain ⟨v,hBack,hV⟩ := hUnique p
  have hBack' : J.toContinuousLinearMap.adjoint v = p := by
    apply Lp.ext
    filter_upwards [hAdj v,hBack] with t ht hp
    exact ht.trans hp.symm
  let B := fun f : P => f^2*G f
  have hB : HasFDerivAt B F.toContinuousLinearMap u := by
    have hi : HasFDerivAt (fun f : P => f) (ContinuousLinearMap.id ℝ P) u := hasFDerivAt_id u
    have h₂ := (hi.mul hi).mul hD
    convert h₂ using 1
    · funext f
      simp only [B,pow_two,Pi.mul_apply]
    · apply ContinuousLinearMap.ext
      intro k
      simp only [smul_apply,add_apply,Pi.mul_apply,smul_eq_mul]
      change F k = u*u*D k+G u*(u*k+u*k)
      rw [hF]
      dsimp only [a,b]
      ring
  have hDU (k : P) : DU k = F.symm k := by
    have hCal' : (fun x : P => x) =ᶠ[𝓝 g] B ∘ U := hCal.mono (fun _ h => h.symm)
    have hFD := (hB.comp g hU).congr_of_eventuallyEq hCal'
    have hC := hFD.unique (hasFDerivAt_id g)
    apply F.injective
    rw [F.apply_symm_apply]
    exact congrArg (fun A : P →L[ℝ] P => A k) hC
  let e := ContinuousMap.toLp (E := ℝ) 2 ν ℝ
  have hInner (k : P) : DP k = ⟪e k,p⟫_ℝ := by
    rw [hPair,real_L2_inner_continuous_left]
    exact integral_congr_ae (ae_of_all _ (fun t => mul_comm _ _))
  have hCalPair (k : P) : (DP.comp DU) k = ∫ t,v t*k t ∂ν := by
    change DP (DU k) = _
    rw [hDU,hInner,← hInv,← hBack',ContinuousLinearMap.adjoint_inner_right]
    change ⟪J (J.symm (e k)),v⟫_ℝ = _
    rw [J.apply_symm_apply,real_L2_inner_continuous_left]
    exact integral_congr_ae (ae_of_all _ (fun t => mul_comm _ _))
  have hRewrite (w : H) (t : I) :
      a t*w t+ (∫ s in Ici t,R (s,t)*(b s*w s) ∂ν) =
      2*U g t*G (U g) t*w t+(∫ s in Ici t,R (s,t)*((U g s)^2*w s) ∂ν) := by
    have hb (s : I) : b s = (U g s)^2 := rfl
    simp only [ha',hb,u]
  refine ⟨R,p,v,hR,hS,hRD,hPair,(hBack.mono (fun t ht => ht.trans (hRewrite v t))),?_ ,
    hDP.comp g hU,hCalPair,?_⟩
  · intro w hw
    exact hV w (hw.mono (fun t ht => ht.trans (hRewrite w t).symm))
  obtain ⟨L,hL⟩ := hU.isBigO_sub.bound
  let L₀ := max L 0
  refine ⟨C₁*L₀^2+‖DP‖*C₂,by dsimp only [L₀]; positivity,?_⟩
  filter_upwards [hU.continuousAt.eventually hQR,hUR,hL] with g' hgPrice hgHeight hgLip
  have hLip : ‖U g'-u‖ ≤ L₀*‖g'-g‖ :=
    hgLip.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  rw [← hCalPair]
  change |price (U g')-price u-DP (DU (g'-g))| ≤ _
  have hSplit : price (U g')-price u-DP (DU (g'-g)) =
      (price (U g')-price u-DP (U g'-u))+DP (U g'-u-DU (g'-g)) := by simp only [map_sub]; ring
  have hPrice : |price (U g')-price u-DP (U g'-u)| ≤ C₁*(L₀*‖g'-g‖)^2 :=
    hgPrice.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hLip 2) hC₁)
  have hHeight : |DP (U g'-u-DU (g'-g))| ≤ ‖DP‖*(C₂*‖g'-g‖^2) := by
    rw [← Real.norm_eq_abs]
    exact (DP.le_opNorm _).trans (mul_le_mul_of_nonneg_left hgHeight (norm_nonneg _))
  rw [hSplit]
  exact ((abs_add_le _ _).trans (add_le_add hPrice hHeight)).trans_eq (by ring)

end DufetelleMath.MathematicalFinance

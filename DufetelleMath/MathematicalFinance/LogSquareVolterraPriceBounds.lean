/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LogSquareVolterraQuantitative
import DufetelleMath.MathematicalFinance.LogSquareVolterraPrice

/-! Quadratic calibration remainder for a signed portfolio of marked squares. -/

open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

namespace LogSquareVolterraData
variable (d : LogSquareVolterraData) (W : BoundedObservationKernel d.T)

private noncomputable def markedKernelRaw (g : ℝ → ℝ) (t s : ℝ) : ℝ :=
  W.weight (s,t) * (d.drift (s,t)*g s + d.leverage (s,t)*Real.sqrt (g s))

private noncomputable def markedFactorRaw (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  W.weight (t,t)*d.m t + ∫ s in 0..t, d.markedKernelRaw W b t s

private theorem abs_integral_prefix_le {f : ℝ → ℝ} {M t : ℝ}
    (ht : 0 ≤ t) (hI : IntervalIntegrable f volume 0 t)
    (hBound : ∀ s ∈ Icc 0 t, |f s| ≤ M) :
    |∫ s in 0..t, f s| ≤ t*M := by
  calc
    _ ≤ ∫ s in 0..t, |f s| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := f) ht
    _ ≤ ∫ _ in 0..t, M :=
      intervalIntegral.integral_mono_on ht hI.abs intervalIntegrable_const hBound
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private theorem intervalIntegrable_markedKernelRaw {f : TimeLinf d.T} {g : ℝ → ℝ}
    (hf : (f : ℝ → ℝ) =ᵐ[d.timeMeasure] g) {t : ℝ} (ht : t ∈ Ioc 0 d.T) :
    IntervalIntegrable (d.markedKernelRaw W g t) volume 0 t := by
  have hS : (sqrtLpTop d.timeMeasure f : ℝ → ℝ) =ᵐ[d.timeMeasure]
    fun s => Real.sqrt (g s) := (sqrtLpTop_ae d.timeMeasure f).trans (hf.fun_comp Real.sqrt)
  have hD := (d.weightedDriftKernel W).intervalIntegrable_slice hf ht
  have hC := (d.weightedLeverageKernel W).intervalIntegrable_slice hS ht
  have hEq : d.markedKernelRaw W g t = (fun s => (d.weightedDriftKernel W).kernel (s,t) * g s +
      (d.weightedLeverageKernel W).kernel (s,t) * Real.sqrt (g s)) := by
    funext s
    change W.weight (s,t)*(d.drift (s,t)*g s+d.leverage (s,t)*Real.sqrt (g s)) =
    W.weight (s,t)*d.drift (s,t)*g s+W.weight (s,t)*d.leverage (s,t)*Real.sqrt (g s)
    ring
  rw [hEq]
  exact hD.add hC

private theorem marked_raw_remainder_le {b c : TimeLinf d.T} {b₀ c₀ : ℝ → ℝ}
    (hb : Measurable b₀)
    (hbRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) (hcRep : (c : ℝ → ℝ) =ᵐ[d.timeMeasure] c₀)
    (hbBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c₀ t ∈ Icc d.bLower d.bUpper)
    {M : ℝ} (hM : ∀ t ∈ Icc 0 d.T, |c₀ t-b₀ t| ≤ M)
    {t : ℝ} (ht : t ∈ Ioc 0 d.T) :
    let R := fun s => W.weight (s,t) * d.linearKernel b₀ s t * (c₀ s-b₀ s)
    |c₀ t * d.markedFactorRaw W c₀ t-b₀ t * d.markedFactorRaw W b₀ t -
      ((c₀ t-b₀ t) * d.markedFactorRaw W b₀ t + b₀ t * ∫ s in 0..t, R s)| ≤
        W.bound * t * (d.kernelLipschitz + d.bUpper*d.factorRemainderBound) * M^2 := by
  let K := fun f => d.markedKernelRaw W f t
  let R := fun s => W.weight (s,t) * d.linearKernel b₀ s t * (c₀ s-b₀ s)
  let Δ := fun s => K c₀ s-K b₀ s
  let E := fun s => Δ s-R s
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM t ⟨ht.1.le,ht.2⟩)
  have hIb := d.intervalIntegrable_markedKernelRaw W hbRep ht
  have hIc := d.intervalIntegrable_markedKernelRaw W hcRep ht
  have hR : IntervalIntegrable R volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
    have hL : Measurable (fun s => d.linearKernel b₀ s t) :=
      (d.measurable_drift.comp (measurable_id.prodMk measurable_const)).add
        ((d.measurable_leverage.comp (measurable_id.prodMk measurable_const)).div
          (measurable_const.mul (Real.continuous_sqrt.measurable.comp hb)))
    have hδ : AEStronglyMeasurable (fun s => c₀ s-b₀ s) d.timeMeasure :=
      (Lp.aestronglyMeasurable (c-b : TimeLinf d.T)).congr ((Lp.coeFn_sub c b).trans (hcRep.sub hbRep))
    have hμ : volume.restrict (Ioc 0 t) ≤ d.timeMeasure :=
      Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
    have hMeas : AEStronglyMeasurable R (volume.restrict (Ioc 0 t)) :=
      (((W.measurable_weight.comp (measurable_id.prodMk measurable_const)).mul hL).aestronglyMeasurable).mul
        (hδ.mono_measure hμ)
    refine Integrable.of_bound hMeas (W.bound * d.kernelLipschitz * M) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc 0 d.T := ⟨hs.1.le,hs.2.trans ht.2⟩
    have hK := d.linearKernel_mem hs.1.le hs.2 ht.2 (hbBand s hs').1
    change ‖W.weight (s,t) * d.linearKernel b₀ s t * (c₀ s-b₀ s)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hK.1]
    exact mul_le_mul (mul_le_mul (W.abs_weight_le s t hs.1.le hs.2 ht.2) hK.2 hK.1 W.bound_nonneg)
      (hM s hs') (abs_nonneg _) (mul_nonneg W.bound_nonneg d.kernelLipschitz_nonneg)
  have hDelta (s : ℝ) (hs : s ∈ Icc 0 t) : |Δ s| ≤ W.bound * (d.kernelLipschitz * M) := by
    have hs' : s ∈ Icc 0 d.T := ⟨hs.1,hs.2.trans ht.2⟩
    have h := d.kernel_abs_sub_le hs.1 hs.2 ht.2 (hcBand s hs').1 (hbBand s hs').1
    change |W.weight (s,t) * _ - W.weight (s,t) * _| ≤ _
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (W.abs_weight_le s t hs.1 hs.2 ht.2)
      (h.trans (mul_le_mul_of_nonneg_left (hM s hs') d.kernelLipschitz_nonneg)) (abs_nonneg _) W.bound_nonneg
  have hE (s : ℝ) (hs : s ∈ Icc 0 t) : |E s| ≤ W.bound * (d.factorRemainderBound * M^2) := by
    have hs' : s ∈ Icc 0 d.T := ⟨hs.1,hs.2.trans ht.2⟩
    change |(W.weight (s,t) * _ - W.weight (s,t) * _) -
      W.weight (s,t) * d.linearKernel b₀ s t * (c₀ s-b₀ s)| ≤ _
    rw [← mul_sub,mul_assoc,← mul_sub,abs_mul]
    exact mul_le_mul (W.abs_weight_le s t hs.1 hs.2 ht.2)
      (d.abs_kernel_sub_linear_le hs.1 hs.2 ht.2 (hbBand s hs').1 (hcBand s hs').1 (hM s hs'))
      (abs_nonneg _) W.bound_nonneg
  have hDI := abs_integral_prefix_le ht.1.le (hIc.sub hIb) hDelta
  have hEI := abs_integral_prefix_le ht.1.le ((hIc.sub hIb).sub hR) hE
  have hD : d.markedFactorRaw W c₀ t-d.markedFactorRaw W b₀ t = ∫ s in 0..t, Δ s := by
    change (W.weight (t,t)*d.m t + ∫ s in 0..t, K c₀ s) -
      (W.weight (t,t)*d.m t + ∫ s in 0..t, K b₀ s) = _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hIc hIb]
  have hE' : d.markedFactorRaw W c₀ t-d.markedFactorRaw W b₀ t - (∫ s in 0..t, R s) =
      ∫ s in 0..t, E s := by rw [hD, ← intervalIntegral.integral_sub (hIc.sub hIb) hR]
  change |c₀ t * d.markedFactorRaw W c₀ t-b₀ t * d.markedFactorRaw W b₀ t -
    ((c₀ t-b₀ t) * d.markedFactorRaw W b₀ t + b₀ t * ∫ s in 0..t, R s)| ≤ _
  rw [show c₀ t * d.markedFactorRaw W c₀ t-b₀ t * d.markedFactorRaw W b₀ t -
    ((c₀ t-b₀ t) * d.markedFactorRaw W b₀ t + b₀ t * ∫ s in 0..t, R s) =
      (c₀ t-b₀ t)*(d.markedFactorRaw W c₀ t-d.markedFactorRaw W b₀ t) +
        b₀ t*(d.markedFactorRaw W c₀ t-d.markedFactorRaw W b₀ t-∫ s in 0..t, R s) from by ring]
  have hBt := hbBand t ⟨ht.1.le,ht.2⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (d.bLower_pos.le.trans hBt.1), hE', hD]
  calc
    _ ≤ M*(t*(W.bound*(d.kernelLipschitz*M))) +
      d.bUpper*(t*(W.bound*(d.factorRemainderBound*M^2))) :=
      add_le_add (mul_le_mul (hM t ⟨ht.1.le,ht.2⟩) hDI (abs_nonneg _) hM₀)
        (mul_le_mul hBt.2 hEI (abs_nonneg _) d.bUpper_pos.le)
    _ = _ := by ring

private noncomputable def markedPriceField (b : TimeLinf d.T) : TimeLinf d.T :=
  mulLpTop d.timeMeasure b (d.markedFactorLp W b)

private noncomputable def markedKernelDerivative (b : TimeLinf d.T)
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t) (v : TimeLinf d.T) : TimeLinf d.T :=
  (d.weightedDriftKernel W).operator d.T_nonneg v +
    (d.weightedLeverageKernel W).operator d.T_nonneg
      (sqrtDerivativeLpTop d.timeMeasure b d.bLower_pos hb v)

private noncomputable def markedDerivativeField (b : TimeLinf d.T)
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t) (v : TimeLinf d.T) : TimeLinf d.T :=
  mulLpTop d.timeMeasure (d.markedFactorLp W b) v +
    mulLpTop d.timeMeasure b (d.markedKernelDerivative W b hb v)

private theorem markedPriceDerivativeLp_eq_integral_field (b : TimeLinf d.T)
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t) (v : TimeLinf d.T) :
    d.markedPriceDerivativeLp W b hb v =
      integralLpTop d.timeMeasure (d.markedDerivativeField W b hb v) := by
  simp only [markedPriceDerivativeLp,markedDerivativeField,markedKernelDerivative,
    ContinuousLinearMap.comp_apply,add_apply,mul_apply_eq_comp]

private theorem markedPriceField_ae_eq {b : TimeLinf d.T} {b₀ : ℝ → ℝ}
    (hbRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) :
    (d.markedPriceField W b : ℝ → ℝ) =ᵐ[d.timeMeasure]
      fun t => b₀ t*d.markedFactorRaw W b₀ t := by
  filter_upwards [mulLpTop_ae d.timeMeasure b (d.markedFactorLp W b),
    d.markedFactorLp_ae_eq W hbRep,hbRep] with t hp hf hb
  change mulLpTop d.timeMeasure b (d.markedFactorLp W b) t = _
  rw [hp,hb,hf]
  rfl

private theorem markedDerivativeField_ae_eq {b v : TimeLinf d.T}
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t) {b₀ v₀ : ℝ → ℝ}
    (hbRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀)
    (hvRep : (v : ℝ → ℝ) =ᵐ[d.timeMeasure] v₀) :
    (d.markedDerivativeField W b hb v : ℝ → ℝ) =ᵐ[d.timeMeasure]
      fun t => v₀ t*d.markedFactorRaw W b₀ t +
        b₀ t*∫ s in 0..t, W.weight (s,t)*d.linearKernel b₀ s t*v₀ s := by
  let F := d.markedFactorLp W b
  let K := d.markedKernelDerivative W b hb v
  let A := mulLpTop d.timeMeasure F v
  let B := mulLpTop d.timeMeasure b K
  filter_upwards [Lp.coeFn_add A B,mulLpTop_ae d.timeMeasure F v,mulLpTop_ae d.timeMeasure b K,
    d.markedFactorLp_ae_eq W hbRep,d.weightedJacobianKernel_ae_eq W hb hbRep v,
    hbRep,hvRep,ae_restrict_mem measurableSet_Ioc] with t hSum hA hB hF hK hbt hvt ht
  change (A+B) t = _
  rw [hSum,Pi.add_apply,show A t = F t*v t from hA,show B t = b t*K t from hB,hbt,hvt,
    show F t = d.markedFactorRaw W b₀ t from hF,
    show K t = ∫ s in 0..t, W.weight (s,t)*d.linearKernel b₀ s t*v s from hK,
    mul_comm (d.markedFactorRaw W b₀ t) (v₀ t)]
  congr 2
  rw [intervalIntegral.integral_of_le ht.1.le,intervalIntegral.integral_of_le ht.1.le]
  have hν : volume.restrict (Ioc 0 t) ≤ d.timeMeasure :=
    Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  apply integral_congr_ae
  filter_upwards [hvRep.filter_mono (ae_mono hν)] with s hst
  rw [hst]

private theorem abs_integralLpTop_le {v : TimeLinf d.T} {M : ℝ}
    (hM : ∀ᵐ t ∂d.timeMeasure, |v t| ≤ M) :
    |integralLpTop d.timeMeasure v| ≤ d.T*M := by
  have hI : Integrable v d.timeMeasure := (Lp.memLp v).integrable (by simp)
  have he : d.timeMeasure.real univ = d.T := by
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal d.T_nonneg]
  rw [integralLpTop_apply]
  calc
    _ ≤ ∫ t, |v t| ∂d.timeMeasure := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := d.timeMeasure) (v : ℝ → ℝ)
    _ ≤ ∫ _ : ℝ, M ∂d.timeMeasure := integral_mono_ae hI.abs (integrable_const _) hM
    _ = _ := by rw [integral_const,he,smul_eq_mul]

/-- The signed marked-price functional has the quadratic remainder
with the same rate budget multiplied by the horizon and weight bound. -/
theorem abs_markedPriceLp_linear_remainder_le {b c : TimeLinf d.T}
    (hbPos : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ c₀ : ℝ → ℝ} (hb : Measurable b₀) (hc : Measurable c₀)
    (hbRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀)
    (hcRep : (c : ℝ → ℝ) =ᵐ[d.timeMeasure] c₀)
    (hbBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c₀ t ∈ Icc d.bLower d.bUpper) :
    |d.markedPriceLp W c-d.markedPriceLp W b-d.markedPriceDerivativeLp W b hbPos (c-b)| ≤
      d.T*W.bound*d.marketRateRemainderBound*‖c-b‖^2 := by
  obtain ⟨c₁,_,hc₁Rep,hc₁Band,hc₁Bound⟩ :=
    d.exists_leverageRep_sub_le_norm hb hc hbRep hcRep hbBand hcBand
  let v : TimeLinf d.T := c-b
  let Pc := d.markedPriceField W c
  let Pb := d.markedPriceField W b
  let R := d.markedDerivativeField W b hbPos v
  have hv : (v : ℝ → ℝ) =ᵐ[d.timeMeasure] fun t => c₁ t-b₀ t := by
    filter_upwards [Lp.coeFn_sub c b,hc₁Rep,hbRep] with t hv hc hb
    rw [show v t = (c-b) t from rfl,hv,Pi.sub_apply,hc,hb]
  have hR : ∀ᵐ t ∂d.timeMeasure, |(Pc-Pb-R) t| ≤ W.bound*d.marketRateRemainderBound*‖v‖^2 := by
    filter_upwards [Lp.coeFn_sub (Pc-Pb) R,Lp.coeFn_sub Pc Pb,
      d.markedPriceField_ae_eq W hc₁Rep,d.markedPriceField_ae_eq W hbRep,
      d.markedDerivativeField_ae_eq W hbPos hbRep hv,ae_restrict_mem measurableSet_Ioc]
      with t hS hD hPc hPb hDP ht
    rw [hS,Pi.sub_apply,hD,Pi.sub_apply,show Pc t = c₁ t*d.markedFactorRaw W c₁ t from hPc,
      show Pb t = b₀ t*d.markedFactorRaw W b₀ t from hPb,show R t = _ from hDP]
    refine (d.marked_raw_remainder_le W hb hbRep hc₁Rep hbBand hc₁Band hc₁Bound ht).trans ?_
    unfold marketRateRemainderBound
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 W.bound_nonneg)
        (add_nonneg d.kernelLipschitz_nonneg (mul_nonneg d.bUpper_pos.le d.factorRemainderBound_nonneg)))
      (sq_nonneg _)
  have h := d.abs_integralLpTop_le hR
  rw [map_sub,map_sub] at h
  change _ ≤ d.T*(W.bound*d.marketRateRemainderBound*‖c-b‖^2) at h
  rw [d.markedPriceDerivativeLp_eq_integral_field W]
  simpa only [mul_assoc,markedPriceLp,markedPriceField,Pc,Pb,R,v] using h

/-- The uniform first-derivative budget of the signed marked-price
portfolio, including the diagonal contribution. -/
noncomputable def markedPriceDerivativeBound : ℝ :=
  d.T*W.bound*(d.mUpper+d.T*(d.driftUpper*d.bUpper+
    d.leverageUpper*Real.sqrt d.bUpper+d.bUpper*d.kernelLipschitz))

private theorem marked_raw_factor_le {b : TimeLinf d.T} {b₀ : ℝ → ℝ}
    (hbRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀)
    (hbBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper)
    {t : ℝ} (ht : t ∈ Ioc 0 d.T) :
    |d.markedFactorRaw W b₀ t| ≤
      W.bound*(d.mUpper+t*(d.driftUpper*d.bUpper+d.leverageUpper*Real.sqrt d.bUpper)) := by
  let C := d.driftUpper*d.bUpper+d.leverageUpper*Real.sqrt d.bUpper
  have hK (s : ℝ) (hs : s ∈ Icc 0 t) : |d.markedKernelRaw W b₀ t s| ≤ W.bound*C := by
    have hB := d.drift_mem s t hs.1 hs.2 ht.2
    have hC := d.leverage_mem s t hs.1 hs.2 ht.2
    have hb := hbBand s ⟨hs.1,hs.2.trans ht.2⟩
    have hb₀ := d.bLower_pos.le.trans hb.1
    rw [markedKernelRaw,abs_mul,abs_of_nonneg (add_nonneg (mul_nonneg hB.1 hb₀)
      (mul_nonneg hC.1 (Real.sqrt_nonneg _)))]
    exact mul_le_mul (W.abs_weight_le s t hs.1 hs.2 ht.2)
      (add_le_add (mul_le_mul hB.2 hb.2 hb₀ d.driftUpper_nonneg)
        (mul_le_mul hC.2 (Real.sqrt_le_sqrt hb.2) (Real.sqrt_nonneg _) d.leverageUpper_nonneg))
      (add_nonneg (mul_nonneg hB.1 hb₀) (mul_nonneg hC.1 (Real.sqrt_nonneg _))) W.bound_nonneg
  have hm := d.m_mem t ⟨ht.1.le,ht.2⟩
  have hDiag : |W.weight (t,t)*d.m t| ≤ W.bound*d.mUpper := by
    rw [abs_mul,abs_of_nonneg (d.mLower_pos.le.trans hm.1)]
    exact mul_le_mul (W.abs_weight_le t t ht.1.le le_rfl ht.2) hm.2
      (d.mLower_pos.le.trans hm.1) W.bound_nonneg
  unfold markedFactorRaw
  refine (abs_add_le _ _).trans ((add_le_add hDiag
    (abs_integral_prefix_le ht.1.le (d.intervalIntegrable_markedKernelRaw W hbRep ht) hK)).trans_eq ?_)
  dsimp only [C]
  ring

/-- The operator norm of the actual portfolio derivative is bounded by
the published explicit first-derivative budget. -/
theorem norm_markedPriceDerivativeLp_le {b : TimeLinf d.T}
    (hbPos : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ : ℝ → ℝ} (hb : Measurable b₀)
    (hbRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀)
    (hbBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper) :
    ‖d.markedPriceDerivativeLp W b hbPos‖ ≤ d.markedPriceDerivativeBound W := by
  let C := d.driftUpper*d.bUpper+d.leverageUpper*Real.sqrt d.bUpper
  have hC : 0 ≤ C := add_nonneg (mul_nonneg d.driftUpper_nonneg d.bUpper_pos.le)
    (mul_nonneg d.leverageUpper_nonneg (Real.sqrt_nonneg _))
  have hm₀ := d.m_mem 0 ⟨le_rfl,d.T_nonneg⟩
  have hm := d.mLower_pos.le.trans (hm₀.1.trans hm₀.2)
  have hBK := mul_nonneg d.bUpper_pos.le d.kernelLipschitz_nonneg
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg d.T_nonneg W.bound_nonneg)
      (add_nonneg hm (mul_nonneg d.T_nonneg (add_nonneg hC hBK))))
  intro v
  let hv := Lp.aestronglyMeasurable v
  let v₀ := hv.mk (v : ℝ → ℝ)
  have hvMeas : Measurable v₀ := hv.measurable_mk
  have hvEq : (v : ℝ → ℝ) =ᵐ[d.timeMeasure] v₀ := hv.ae_eq_mk
  let v₁ := fun t => min ‖v‖ (max (-‖v‖) (v₀ t))
  have hv₁ : Measurable v₁ := measurable_const.min (measurable_const.max hvMeas)
  have hv₁Bound (t : ℝ) : |v₁ t| ≤ ‖v‖ :=
    abs_le.mpr ⟨le_min (by linarith only [norm_nonneg v]) (le_max_left _ _),min_le_left _ _⟩
  have hvRep : (v : ℝ → ℝ) =ᵐ[d.timeMeasure] v₁ := by
    filter_upwards [hvEq,ae_norm_le_norm_LpTop d.timeMeasure v] with t he hn
    obtain ⟨h₁,h₂⟩ := abs_le.mp (show |v t| ≤ ‖v‖ by simpa only [Real.norm_eq_abs] using hn)
    dsimp only [v₁]
    rw [← he,max_eq_right h₁,min_eq_right h₂]
  have hField : ∀ᵐ t ∂d.timeMeasure, |d.markedDerivativeField W b hbPos v t| ≤
      W.bound*(d.mUpper+d.T*(C+d.bUpper*d.kernelLipschitz))*‖v‖ := by
    filter_upwards [d.markedDerivativeField_ae_eq W hbPos hbRep hvRep,
      ae_restrict_mem measurableSet_Ioc] with t hD ht
    let R := fun s => W.weight (s,t)*d.linearKernel b₀ s t*v₁ s
    have hR (s : ℝ) (hs : s ∈ Icc 0 t) : |R s| ≤ W.bound*d.kernelLipschitz*‖v‖ := by
      have hK := d.linearKernel_mem hs.1 hs.2 ht.2 (hbBand s ⟨hs.1,hs.2.trans ht.2⟩).1
      dsimp only [R]
      rw [abs_mul,abs_mul,abs_of_nonneg hK.1]
      exact mul_le_mul (mul_le_mul (W.abs_weight_le s t hs.1 hs.2 ht.2) hK.2 hK.1 W.bound_nonneg)
        (hv₁Bound s) (abs_nonneg _) (mul_nonneg W.bound_nonneg d.kernelLipschitz_nonneg)
    have hRM : Measurable R :=
      ((W.measurable_weight.comp (measurable_id.prodMk measurable_const)).mul
        ((d.measurable_drift.comp (measurable_id.prodMk measurable_const)).add
          ((d.measurable_leverage.comp (measurable_id.prodMk measurable_const)).div
            (measurable_const.mul (Real.continuous_sqrt.measurable.comp hb))))).mul hv₁
    have hI : IntervalIntegrable R volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
      refine Integrable.of_bound hRM.aestronglyMeasurable (W.bound*d.kernelLipschitz*‖v‖) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simpa only [Real.norm_eq_abs] using hR s ⟨hs.1.le,hs.2⟩
    change d.markedDerivativeField W b hbPos v t =
      v₁ t*d.markedFactorRaw W b₀ t + b₀ t*(∫ s in 0..t, R s) at hD
    rw [hD]
    have hBt := hbBand t ⟨ht.1.le,ht.2⟩
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (d.bLower_pos.le.trans hBt.1)]
    calc
      _ ≤ ‖v‖*(W.bound*(d.mUpper+t*C)) +
          d.bUpper*(t*(W.bound*d.kernelLipschitz*‖v‖)) :=
        add_le_add (mul_le_mul (hv₁Bound t) (d.marked_raw_factor_le W hbRep hbBand ht)
          (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hBt.2 (abs_integral_prefix_le ht.1.le hI hR) (abs_nonneg _) d.bUpper_pos.le)
      _ = W.bound*(d.mUpper+t*(C+d.bUpper*d.kernelLipschitz))*‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_mul_of_nonneg_right ht.2 (add_nonneg hC hBK)) _) W.bound_nonneg) (norm_nonneg _)
  have he := d.abs_integralLpTop_le hField
  rw [Real.norm_eq_abs,d.markedPriceDerivativeLp_eq_integral_field W]
  exact he.trans_eq (by ring)

/-- The calibrated marked-price remainder is quadratic in the observed
rate shock with the explicit horizon, weight, derivative and inverse
Jacobian budgets. -/
theorem abs_markedPriceLp_market_linear_remainder_le {b c : TimeLinf d.T}
    (hbPos : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ c₀ : ℝ → ℝ} (hb : Measurable b₀) (hc : Measurable c₀)
    (hbRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀)
    (hcRep : (c : ℝ → ℝ) =ᵐ[d.timeMeasure] c₀)
    (hbBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper)
    (hcBand : ∀ t ∈ Icc 0 d.T, c₀ t ∈ Icc d.bLower d.bUpper)
    (J : TimeLinf d.T ≃L[ℝ] TimeLinf d.T)
    (hJ : (J : TimeLinf d.T →L[ℝ] TimeLinf d.T) = d.jacobianLp b hbPos)
    (hJinv : ‖(J.symm : TimeLinf d.T →L[ℝ] TimeLinf d.T)‖ ≤ d.inverseRateBound) :
    |d.markedPriceLp W c-d.markedPriceLp W b -
      d.markedPriceDerivativeLp W b hbPos (J.symm (d.marketRateLp c-d.marketRateLp b))| ≤
      (d.T*W.bound*d.inverseRateBound^2 + d.markedPriceDerivativeBound W*d.inverseRateBound^3) *
        d.marketRateRemainderBound * ‖d.marketRateLp c-d.marketRateLp b‖^2 := by
  let δ : TimeLinf d.T := c-b
  let Δ : TimeLinf d.T := d.marketRateLp c-d.marketRateLp b
  let D := d.markedPriceDerivativeLp W b hbPos
  let ε := δ-J.symm Δ
  let R := d.markedPriceLp W c-d.markedPriceLp W b-D δ
  have he : d.markedPriceLp W c-d.markedPriceLp W b-D (J.symm Δ) = R+D ε := by
    dsimp only [R,ε]
    rw [show D (δ-J.symm Δ) = D δ-D (J.symm Δ) from map_sub D _ _]
    ring
  have hR : |R| ≤ d.T*W.bound*d.marketRateRemainderBound*‖δ‖^2 :=
    d.abs_markedPriceLp_linear_remainder_le W hbPos hb hc hbRep hcRep hbBand hcBand
  have hδ : ‖δ‖ ≤ d.inverseRateBound*‖Δ‖ :=
    d.norm_leverage_sub_le_marketRateLp_sub hb hc hbRep hcRep hbBand hcBand
  have hε : ‖ε‖ ≤ d.inverseRateBound^3*d.marketRateRemainderBound*‖Δ‖^2 :=
    d.norm_leverage_linear_remainder_le hbPos hb hc hbRep hcRep hbBand hcBand J hJ hJinv
  have hD : ‖D‖ ≤ d.markedPriceDerivativeBound W :=
    d.norm_markedPriceDerivativeLp_le W hbPos hb hbRep hbBand
  have hD₀ : 0 ≤ d.markedPriceDerivativeBound W := (norm_nonneg _).trans hD
  change |d.markedPriceLp W c-d.markedPriceLp W b-D (J.symm Δ)| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ d.T*W.bound*d.marketRateRemainderBound*(d.inverseRateBound*‖Δ‖)^2 +
        d.markedPriceDerivativeBound W*(d.inverseRateBound^3*d.marketRateRemainderBound*‖Δ‖^2) := by
      apply add_le_add
      · exact hR.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hδ _)
          (mul_nonneg (mul_nonneg d.T_nonneg W.bound_nonneg) d.marketRateRemainderBound_nonneg))
      · rw [← Real.norm_eq_abs]
        exact ((ContinuousLinearMap.le_opNorm D ε).trans (mul_le_mul hD hε (norm_nonneg _) hD₀))
    _ = _ := by ring

end LogSquareVolterraData
end DufetelleMath.MathematicalFinance

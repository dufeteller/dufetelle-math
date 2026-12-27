/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CausalVarianceCurve
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Mul

/-! Quantitative differentiation of the positive square-root variance-clock update. -/

open Set Filter
open scoped Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DufetelleMath.MathematicalFinance

/-- A positive square-root update has a first-order increment with an
explicit residual in the height and occupied moment increments. -/
theorem abs_varianceClock_rootUpdate_linearization_error_le
    {g g' m m' u v : ℝ} (hm : 0 < m) (hu : 0 < u) (hv : 0 ≤ v)
    (hG : g = u^2*m) (hG' : g' = v^2*m') :
    |v-u-(g'-g-u^2*(m'-m))/(2*u*m)| ≤
      (m*(v-u)^2+(u+v)*|v-u| *|m'-m|)/(2*u*m) := by
  have hDen : 0 < 2*u*m := by positivity
  have he : v-u-(g'-g-u^2*(m'-m))/(2*u*m) =
      (-(m*(v-u)^2)-(u+v)*(v-u)*(m'-m))/(2*u*m) := by
    rw [hG,hG']
    field_simp [hDen.ne']
    ring
  rw [he,abs_div,abs_of_nonneg hDen.le]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans_eq ?_) hDen.le
  rw [abs_neg,abs_of_nonneg (mul_nonneg hm.le (sq_nonneg _)),abs_mul,abs_mul,
    abs_of_nonneg (add_nonneg hu.le hv)]

/-- A positive square-root update is Lipschitz in the target and occupied
moment on a deterministic positive height and moment band. -/
theorem abs_varianceClock_rootUpdate_sub_le
    {g g' m m' u v lower floor upper : ℝ} (hFloor : 0 < floor) (hLower : 0 < lower)
    (hm : floor ≤ m) (hu : lower ≤ u) (hv : lower ≤ v) (hvU : v ≤ upper)
    (hG : g = u^2*m) (hG' : g' = v^2*m') :
    |v-u| ≤ (|g'-g|+upper^2*|m'-m|)/(2*lower*floor) := by
  have hPos : 0 < m*(v+u) := mul_pos (hFloor.trans_le hm) (add_pos (hLower.trans_le hv) (hLower.trans_le hu))
  have hFloor' : 0 < 2*lower*floor := by positivity
  have hLe : 2*lower*floor ≤ m*(v+u) := by
    have hAdd : 2*lower ≤ v+u := by linarith only [hu,hv]
    exact (mul_comm _ _).le.trans (mul_le_mul hm hAdd (by positivity) (hFloor.trans_le hm).le)
  have hEq : m*(v+u)*(v-u) = g'-g-v^2*(m'-m) := by rw [hG,hG']; ring
  have hAbs := congrArg abs hEq
  rw [abs_mul,abs_of_nonneg hPos.le] at hAbs
  refine (le_div_iff₀ hFloor').mpr ?_
  calc
    |v-u| *(2*lower*floor) ≤ (m*(v+u))*|v-u| :=
      (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hLe (abs_nonneg _))
    _ ≤ |g'-g|+|v^2*(m'-m)| := hAbs.le.trans (abs_sub _ _)
    _ ≤ _ := by
      rw [abs_mul (v^2) (m'-m),abs_of_nonneg (sq_nonneg v)]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hLower.trans_le hv).le hvU 2) (abs_nonneg _)) _

/-- The positive root curve update inherits a quadratic remainder in
both its target curve and its height argument. -/
theorem exists_varianceClock_rootCurveUpdate_hasFDerivAt
    {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    (Φ : C(ι,ℝ) × C(ι,ℝ) → C(ι,ℝ)) (M : C(ι,ℝ) → C(ι,ℝ))
    (p : C(ι,ℝ) × C(ι,ℝ)) (DM : C(ι,ℝ) →L[ℝ] C(ι,ℝ))
    (admissible : Set (C(ι,ℝ) × C(ι,ℝ))) (hNear : admissible ∈ 𝓝 0)
    {umin umax mmin mmax Lip C : ℝ} (hu : 0 < umin) (hm : 0 < mmin)
    (hU : 0 ≤ umax) (hM : 0 ≤ mmax) (hLip : 0 ≤ Lip) (hC : 0 ≤ C)
    (hFloor : ∀ t, mmin ≤ M p.2 t ∧ M p.2 t ≤ mmax)
    (hBand : ∀ k ∈ admissible, ∀ t, umin ≤ Φ (p+k) t ∧ Φ (p+k) t ≤ umax)
    (hRoot : ∀ k ∈ admissible, ∀ t, (p.1+k.1) t = (Φ (p+k) t)^2*M (p.2+k.2) t)
    (hMLip : ∀ k ∈ admissible, ‖M (p.2+k.2)-M p.2‖ ≤ Lip*‖k.2‖)
    (hMRem : ∀ k ∈ admissible, ‖M (p.2+k.2)-M p.2-DM k.2‖ ≤ C*‖k.2‖^2) :
    let H := C(ι,ℝ)
    let den := 2*umin*mmin
    let S := (1+umax^2*Lip)/den
    let B := (mmax*S^2+2*umax*S*Lip+umax^2*C)/den
    ∃ DΦ : H × H →L[ℝ] H, HasFDerivAt Φ DΦ p ∧
      (∀ k t, DΦ k t = (k.1 t-(Φ p t)^2*DM k.2 t)/(2*Φ p t*M p.2 t)) ∧
      ∀ k ∈ admissible, ‖Φ (p+k)-Φ p-DΦ k‖ ≤ B*‖k‖^2 := by
  intro H den S B
  have hDen : 0 < den := by dsimp only [den]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have h₀ : (0 : H × H) ∈ admissible := mem_of_mem_nhds hNear
  have hBase (t : ι) : umin ≤ Φ p t ∧ Φ p t ≤ umax := by simpa only [add_zero] using hBand 0 h₀ t
  have hEqBase (t : ι) : p.1 t = (Φ p t)^2*M p.2 t := by
    simpa only [Prod.fst_zero,Prod.snd_zero,add_zero] using hRoot 0 h₀ t
  let prod : ι → ℝ := fun t => 2*Φ p t*M p.2 t
  have hProd : Continuous prod := (continuous_const.mul (Φ p).continuous).mul (M p.2).continuous
  have hDenAt (t : ι) : den ≤ prod t := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hBase t).1 (by norm_num)) (hFloor t).1
      hm.le (mul_nonneg (by norm_num) (hu.trans_le (hBase t).1).le)
  let inv : H := ⟨fun t => (prod t)⁻¹,hProd.inv₀ (fun t => (hDen.trans_le (hDenAt t)).ne')⟩
  let DΦ : H × H →L[ℝ] H := (ContinuousLinearMap.mul ℝ H inv).comp
    (ContinuousLinearMap.fst ℝ H H-(ContinuousLinearMap.mul ℝ H ((Φ p)^2)).comp
      (DM.comp (ContinuousLinearMap.snd ℝ H H)))
  have hApply (k : H × H) (t : ι) :
      DΦ k t = (k.1 t-(Φ p t)^2*DM k.2 t)/(2*Φ p t*M p.2 t) := by
    change (prod t)⁻¹*(k.1 t-(Φ p t)^2*DM k.2 t) = _
    rw [div_eq_mul_inv,mul_comm]
  have hLocal (k : H × H) (hk : k ∈ admissible) : ‖Φ (p+k)-Φ p-DΦ k‖ ≤ B*‖k‖^2 := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hB (sq_nonneg _))).mpr
    intro t
    let Δg := k.1 t
    let m := M p.2 t
    let m' := M (p.2+k.2) t
    let u := Φ p t
    let v := Φ (p+k) t
    let dm := DM k.2 t
    let e := ‖k‖
    have he : 0 ≤ e := norm_nonneg _
    have hu₀ : 0 < u := hu.trans_le (hBase t).1
    have hv₀ : 0 < v := hu.trans_le (hBand k hk t).1
    have hm₀ : 0 < m := hm.trans_le (hFloor t).1
    have hΔg : |Δg| ≤ e := ((k.1).norm_coe_le_norm t).trans (le_max_left _ _)
    have h2 : ‖k.2‖ ≤ e := le_max_right _ _
    have hΔm : |m'-m| ≤ Lip*e := ((M (p.2+k.2)-M p.2).norm_coe_le_norm t).trans
      ((hMLip k hk).trans (mul_le_mul_of_nonneg_left h2 hLip))
    have hdm : |m'-m-dm| ≤ C*e^2 := ((M (p.2+k.2)-M p.2-DM k.2).norm_coe_le_norm t).trans
      ((hMRem k hk).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hC))
    have hTarget : (p.1+k.1) t-p.1 t = Δg := by
      change p.1 t+k.1 t-p.1 t = k.1 t
      ring
    have hRange := abs_varianceClock_rootUpdate_sub_le hm hu (hFloor t).1 (hBase t).1
      (hBand k hk t).1 (hBand k hk t).2 (hEqBase t) (hRoot k hk t)
    rw [hTarget] at hRange
    change |v-u| ≤ (|Δg|+umax^2*|m'-m|)/den at hRange
    have hΔu : |v-u| ≤ S*e := by
      refine hRange.trans ((div_le_div_of_nonneg_right
        (add_le_add hΔg (mul_le_mul_of_nonneg_left hΔm (sq_nonneg _))) hDen.le).trans_eq ?_)
      dsimp only [S]
      ring
    have hR := abs_varianceClock_rootUpdate_linearization_error_le hm₀ hu₀ hv₀.le
      (hEqBase t) (hRoot k hk t)
    rw [hTarget] at hR
    change |v-u-(Δg-u^2*(m'-m))/(prod t)| ≤
      (m*(v-u)^2+(u+v)*|v-u| * |m'-m|)/(prod t) at hR
    have hAt : 0 < prod t := hDen.trans_le (hDenAt t)
    have hSplit : v-u-DΦ k t = (v-u-(Δg-u^2*(m'-m))/(prod t)) - u^2*(m'-m-dm)/(prod t) := by
      rw [hApply]
      change v-u-(Δg-u^2*dm)/(prod t) = _
      ring
    change |v-u-DΦ k t| ≤ _
    rw [hSplit]
    have hAbs : |u^2*(m'-m-dm)/(prod t)| = u^2*|m'-m-dm| /(prod t) := by
      rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg u),abs_of_nonneg hAt.le]
    refine (abs_sub _ _).trans ((add_le_add hR hAbs.le).trans ?_)
    rw [← add_div]
    have hS₁ : m*(v-u)^2 ≤ mmax*(S*e)^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hΔu 2
      rw [sq_abs] at h
      exact mul_le_mul (hFloor t).2 h (sq_nonneg _) hM
    have hS₂ : (u+v)*|v-u| *|m'-m| ≤ (2*umax)*(S*e)*(Lip*e) :=
      mul_le_mul (mul_le_mul (by have huU := (hBase t).2; have hvU := (hBand k hk t).2; linarith only [huU,hvU])
        hΔu (abs_nonneg _) (by positivity)) hΔm (abs_nonneg _) (by positivity)
    have hS₃ : u^2*|m'-m-dm| ≤ umax^2*(C*e^2) :=
      mul_le_mul (pow_le_pow_left₀ hu₀.le (hBase t).2 2) hdm (abs_nonneg _) (sq_nonneg _)
    refine ((div_le_div_of_nonneg_right (add_le_add (add_le_add hS₁ hS₂) hS₃) hAt.le).trans
      (div_le_div_of_nonneg_left (by positivity) hDen (hDenAt t))).trans_eq ?_
    dsimp only [B]
    ring
  refine ⟨DΦ,?_,hApply,hLocal⟩
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : Tendsto (fun q : H × H => ‖q-p‖) (𝓝 p) (𝓝 0) := by
    have hc := ((continuous_id.sub (continuous_const (y := p))).norm).continuousAt (x := p)
    change Tendsto (fun q : H × H => ‖q-p‖) (𝓝 p) (𝓝 ‖p-p‖) at hc
    simpa only [sub_self,norm_zero] using hc
  have hBδ : Tendsto (fun q : H × H => B*‖q-p‖) (𝓝 p) (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul B
  have hS₀ : Tendsto (fun q : H × H => q-p) (𝓝 p) (𝓝 0) := by
    have h := (continuous_id.sub (continuous_const (y := p))).continuousAt (x := p)
    change Tendsto (fun q : H × H => q-p) (𝓝 p) (𝓝 (p-p)) at h
    simpa only [sub_self] using h
  filter_upwards [hS₀.eventually hNear,hBδ.eventually_lt_const hε] with q hq hqε
  have h := hLocal (q-p) hq
  rw [show p+(q-p) = q by abel] at h
  exact h.trans ((show B*‖q-p‖^2 = (B*‖q-p‖)*‖q-p‖ by ring).le.trans
    (mul_le_mul_of_nonneg_right hqε.le (norm_nonneg _)))

end DufetelleMath.MathematicalFinance

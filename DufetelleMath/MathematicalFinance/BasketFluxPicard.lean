/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! Contractive inversion of continuous basket fluxes and their price curves. -/

open Filter Function Metric Set
open scoped NNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

variable {I ι : Type*} [TopologicalSpace I] [CompactSpace I] [Fintype ι]

private theorem abs_curve_coord_le_norm (f : C(I, ι → ℝ)) (t : I) (i : ι) :
    |f t i| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (f t) i).trans (f.norm_coe_le_norm t)

private theorem curve_norm_le_of_coord {f : C(I, ι → ℝ)} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ t i, |f t i| ≤ r) : ‖f‖ ≤ r :=
  (ContinuousMap.norm_le _ hr).2 fun t =>
    (pi_norm_le_iff_of_nonneg hr).2 fun i => by simpa only [Real.norm_eq_abs] using h t i

/-- Exact correction of finitely many continuous basket fluxes.
The map on the closed control ball is componentwise (g-b)/M.
The denominator lower bound and the response estimates guarantee
existence, uniqueness, and a residual-to-control error bound. -/
theorem existsUnique_basketFluxCorrection
    (M b : C(I, ι → ℝ) → C(I, ι → ℝ)) (g : C(I, ι → ℝ))
    {m r Lb LM : ℝ} (hm : 0 < m) (hr : 0 ≤ r)
    (hLb₀ : 0 ≤ Lb) (hLM₀ : 0 ≤ LM)
    (hM : ∀ u : C(I, ι → ℝ), ‖u‖ ≤ r → ∀ t i, m ≤ M u t i)
    (hb : ∀ u v : C(I, ι → ℝ), ‖u‖ ≤ r → ‖v‖ ≤ r →
        ‖b u-b v‖ ≤ Lb*‖u-v‖)
    (hMLip : ∀ u v : C(I, ι → ℝ), ‖u‖ ≤ r → ‖v‖ ≤ r →
        ‖M u-M v‖ ≤ LM*‖u-v‖)
    (hG : ‖g-b 0‖ ≤ m*r/2) (hSmall : Lb ≤ m/2)
    (hContract : (Lb+r*LM)/m < 1) :
    ∃ u : C(I, ι → ℝ), ‖u‖ ≤ r ∧
      (∀ t i, g t i = b u t i + M u t i*u t i) ∧
      (∀ v : C(I, ι → ℝ), ‖v‖ ≤ r →
        (∀ t i, g t i = b v t i + M v t i*v t i) → v = u) ∧
      (∀ v : C(I, ι → ℝ), ‖v‖ ≤ r → ∀ R : C(I, ι → ℝ),
        (∀ t i, R t i = g t i - (b v t i + M v t i*v t i)) →
        ‖u-v‖ ≤ ‖R‖/(m*(1-(Lb+r*LM)/m))) := by
  let S := closedBall (0 : C(I, ι → ℝ)) r
  have norm_mem (u : C(I, ι → ℝ)) : u ∈ S ↔ ‖u‖ ≤ r := by
    simp only [S,mem_closedBall,dist_zero_right]
  let k : ℝ≥0 := ⟨(Lb+r*LM)/m, by positivity⟩
  have h0 : (0 : C(I, ι → ℝ)) ∈ S := (norm_mem _).2 (by simpa using hr)
  let Ψ (u : S) : C(I, ι → ℝ) :=
    ⟨fun t i => (g t i-b u t i)/M u t i, continuous_pi fun i =>
      (((continuous_apply i).comp g.continuous).sub
        ((continuous_apply i).comp (b u).continuous)).div
        ((continuous_apply i).comp (M u).continuous)
        (fun t => (hm.trans_le (hM u ((norm_mem _).1 u.2) t i)).ne')⟩
  have hΨ (u : S) (t : I) (i : ι) :
      Ψ u t i = (g t i-b u t i)/M u t i := rfl
  have hIn (u : S) : Ψ u ∈ S := by
    apply (norm_mem _).2
    apply curve_norm_le_of_coord hr
    intro t i
    have hu := (norm_mem _).1 u.2
    have hden := hM u hu t i
    have hnum : |g t i-b u t i| ≤ m*r := calc
      _ ≤ ‖g-b u‖ := abs_curve_coord_le_norm (g-b u) t i
      _ ≤ ‖g-b 0‖ + ‖b 0-b u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ m*r/2 + Lb*r := add_le_add hG
        ((hb 0 u ((norm_mem _).1 h0) hu).trans
          (mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using hu) hLb₀))
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hSmall hr]
    rw [hΨ,abs_div,abs_of_pos (hm.trans_le hden)]
    exact (div_le_iff₀ (hm.trans_le hden)).2
      (hnum.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hden hr))
  let F (u : S) : S := ⟨Ψ u,hIn u⟩
  have hLip (u v : S) : ‖Ψ u-Ψ v‖ ≤ (k : ℝ)*‖(u : C(I, ι → ℝ))-v‖ := by
    apply curve_norm_le_of_coord (by positivity)
    intro t i
    have hu := (norm_mem _).1 u.2
    have hv := (norm_mem _).1 v.2
    have hden := hM u hu t i
    have hMΨ (w : S) :
        M w t i*Ψ w t i = g t i-b w t i := by
      rw [hΨ, mul_div_cancel₀ _ (hm.trans_le (hM w ((norm_mem _).1 w.2) t i)).ne']
    have hId :
        M u t i*(Ψ u t i-Ψ v t i) =
          (b v t i-b u t i)+(M v t i-M u t i)*Ψ v t i := by
      have h₁ := hMΨ u
      have h₂ := hMΨ v
      nlinarith only [h₁,h₂]
    have hL : |b v t i-b u t i| ≤ Lb*‖(u : C(I, ι → ℝ))-v‖ := by
      simpa only [ContinuousMap.sub_apply, Pi.sub_apply, norm_sub_rev (v : C(I, ι → ℝ)) u] using
        (abs_curve_coord_le_norm (b v-b u) t i).trans (hb v u hv hu)
    have hN : |M v t i-M u t i| ≤ LM*‖(u : C(I, ι → ℝ))-v‖ := by
      simpa only [ContinuousMap.sub_apply, Pi.sub_apply, norm_sub_rev (v : C(I, ι → ℝ)) u] using
        (abs_curve_coord_le_norm (M v-M u) t i).trans (hMLip v u hv hu)
    have hV := (abs_curve_coord_le_norm (Ψ v) t i).trans ((norm_mem _).1 (hIn v))
    change |Ψ u t i-Ψ v t i| ≤ ((Lb+r*LM)/m)*‖(u : C(I, ι → ℝ))-v‖
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hm).2
    calc
      _ ≤ M u t i*|Ψ u t i-Ψ v t i| := by
        simpa only [mul_comm] using
          mul_le_mul_of_nonneg_right hden (abs_nonneg (Ψ u t i-Ψ v t i))
      _ = |(b v t i-b u t i)+(M v t i-M u t i)*Ψ v t i| := calc
        _ = |M u t i*(Ψ u t i-Ψ v t i)| := by
          rw [abs_mul,abs_of_pos (hm.trans_le hden)]
        _ = _ := congrArg abs hId
      _ ≤ _ := (abs_add_le _ _).trans (by
        rw [abs_mul]
        exact (add_le_add hL (mul_le_mul hN hV (abs_nonneg _) (by positivity))).trans_eq
          (by ring))
  have hC : ContractingWith k F := by
    refine ⟨hContract, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    simpa only [Subtype.dist_eq,dist_eq_norm] using hLip u v
  have : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  have : Nonempty S := ⟨⟨0,h0⟩⟩
  let U := hC.fixedPoint
  have hU : F U = U := hC.fixedPoint_isFixedPt
  have hEquiv (w : S) :
      IsFixedPt F w ↔ ∀ t i, g t i = b w t i + M w t i*w.val t i := by
    constructor
    · intro hw t i
      have h := congrArg (fun w : S => w.val t i) hw
      change Ψ w t i = _ at h
      rw [hΨ] at h
      have h' := (div_eq_iff (hm.trans_le (hM w ((norm_mem _).1 w.2) t i)).ne').1 h
      nlinarith only [h']
    · intro hw
      apply Subtype.ext
      ext t i
      change Ψ w t i = w.val t i
      rw [hΨ]
      exact (div_eq_iff (hm.trans_le (hM w ((norm_mem _).1 w.2) t i)).ne').2
        (by nlinarith only [hw t i])
  refine ⟨U.val,(norm_mem _).1 U.2,(hEquiv U).1 hU,?_,?_⟩
  · intro v hv he
    exact congrArg Subtype.val (hC.fixedPoint_unique ((hEquiv ⟨v,(norm_mem _).2 hv⟩).2 he))
  · intro v hv R hR
    let V : S := ⟨v,(norm_mem _).2 hv⟩
    have hres : ‖Ψ V-v‖ ≤ ‖R‖/m := by
      apply curve_norm_le_of_coord (by positivity)
      intro t i
      have hden := hM v hv t i
      have hval : Ψ V t i-v t i = R t i/M v t i := by
        rw [hΨ,hR t i]
        change (g t i-b v t i)/M v t i-v t i = _
        field_simp [show M v t i ≠ 0 from (hm.trans_le hden).ne']
        ring
      change |Ψ V t i-v t i| ≤ _
      rw [hval,abs_div,abs_of_pos (hm.trans_le hden)]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) hm hden).trans
        (div_le_div_of_nonneg_right (abs_curve_coord_le_norm R t i) hm.le)
    have hd := hC.dist_fixedPoint_le V
    simp only [Subtype.dist_eq,dist_eq_norm] at hd
    change ‖v-U.val‖ ≤ ‖v-Ψ V‖/(1-(k : ℝ)) at hd
    rw [norm_sub_rev v U.val,norm_sub_rev v (Ψ V)] at hd
    exact hd.trans ((div_le_div_of_nonneg_right hres (sub_nonneg.mpr hContract.le)).trans_eq
      (by rw [div_div]))

/-- Matching a basket's physical and target flux restores the
entire price curve when their prices coincide at activation.
Only the right derivative is needed at activation. -/
theorem eqOn_basketPrices_of_matchingFlux {ι : Type*}
    (physical target physicalFlux targetFlux : ι → ℝ → ℝ) {s T : ℝ}
    (hP : ∀ i, ContinuousOn (physical i) (Icc s T))
    (hT : ∀ i, ContinuousOn (target i) (Icc s T))
    (hPd : ∀ i t, t ∈ Ico s T →
      HasDerivWithinAt (physical i) (physicalFlux i t) (Icc s T) t)
    (hTd : ∀ i t, t ∈ Ico s T →
      HasDerivWithinAt (target i) (targetFlux i t) (Icc s T) t)
    (hInit : ∀ i, physical i s = target i s)
    (hFlux : ∀ i, EqOn (physicalFlux i) (targetFlux i) (Ico s T)) :
    ∀ i, EqOn (physical i) (target i) (Icc s T) := by
  intro i
  apply eq_of_has_deriv_right_eq (f' := physicalFlux i) _ _ (hP i) (hT i) (hInit i)
  · exact fun t ht => (hPd i t ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · intro t ht
    rw [hFlux i ht]
    exact (hTd i t ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- The residual bound transfers vanishing-to-all-orders estimates
from the base flux to the correction, for the same uniform gap on
each shorter window. -/
theorem norm_basketCorrection_le_pow_of_baseFlux_residual
    {G E : Type*} [NormedAddCommGroup G] [NormedAddCommGroup E]
    (u : ℝ → E) (R : ℝ → G) {H A : ℝ} (hA : 0 ≤ A)
    (hErr : ∀ h ∈ Ioc 0 H, ‖u h‖ ≤ A*‖R h‖)
    (hFlat : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc 0 H, ‖R h‖ ≤ C*h^n) :
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc 0 H, ‖u h‖ ≤ C*h^n := by
  intro n
  obtain ⟨C,hC,h⟩ := hFlat n
  exact ⟨A*C,mul_nonneg hA hC,fun x hx =>
    (hErr x hx).trans ((mul_le_mul_of_nonneg_left (h x hx) hA).trans_eq (mul_assoc _ _ _).symm)⟩

end DufetelleMath.MathematicalFinance

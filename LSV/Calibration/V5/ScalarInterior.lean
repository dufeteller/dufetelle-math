/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarCommutator

/-!
# Local gradient estimates on scalar laws at a fixed physical scale
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

open Parabolic

variable {a : Field} {T δ : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}


namespace Elliptic

variable (H : Elliptic a T) {z : Pt} {r B p : ℝ} {q : Field}

def factor (H : Elliptic a T) := 1 + √T * H.fee

theorem make_flow (hQ : PriceEquation a T Q) (hδ : 0 < δ)
    (hr : 0 < r) (ht : z.1-r^2 > 0) (ht' : z.1 ≤ T) :
    ∃ U : Flow, U.g = (fun w => r*slope Q δ (zoom z r w)) ∧
      U.u = density Q δ ∘ zoom z r ∧
      U.v = (fun w => r*weighted Q H.coeff (scalarScaledBump δ) (zoom z r w)) := by
  let k := scalarScaledBump δ
  have hc := scalarScaledBump_smooth δ
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have hk := bump_compact hδ
  have hs (s : ℝ) (hh : s ∈ Icc (z.1-r^2) z.1) : s ∈ Icc 0 T :=
    ⟨ht.le.trans hh.1,hh.2.trans ht'⟩
  let U := rescale z hr r
    (average_bdd hQ.1 hc.continuous hk (Bdd.const 1))
    (average_bdd hQ.1 hd.continuous hk.deriv (Bdd.const 1))
    (weighted_bdd hQ.1 hc hk H.coeff_bdd)
    (weighted_bdd hQ.1 hd hk.deriv H.coeff_bdd)
    (plain_continuous hQ.1 hd hk.deriv)
    (fun t => continuous_iff_continuousAt.mpr fun x =>
      (weighted_dx Q hd hk.deriv H.coeff_bdd t x).continuousAt)
    (average_dx Q hc hk (Bdd.const 1)) (weighted_dx Q hc hk H.coeff_bdd)
    (fun s hs' t ht'' => hQ.smoothed H hδ (hs s hs') (hs t ht''))
  refine ⟨U,rfl,?_,rfl⟩
  funext w
  change r/r * density Q δ (zoom z r w) = density Q δ (zoom z r w)
  rw [div_self hr.ne',one_mul]

theorem fee_pos (hT : 0 ≤ T) : 0 < H.fee := by
  have hp := H.positive.trans_le ((H.bounds 0 ⟨le_rfl,hT⟩ 0).1.trans (H.bounds 0 ⟨le_rfl,hT⟩ 0).2)
  have := scalarBumpDerivativeMoment_nonnegative
  unfold fee
  positivity

theorem factor_one (hT : 0 ≤ T) : 1 ≤ H.factor :=
  le_add_of_nonneg_right (mul_nonneg (sqrt_nonneg _) (H.fee_pos hT).le)

theorem flow_control (hQ : PriceEquation a T Q)
    (hl : ∀ t ∈ Ioc 0 T, SliceLaw (Q t) (fun y => q (t,y)))
    (hδ : 0 < δ) (hδ' : δ ≤ r) (hr : 0 < r) (ht : z.1-r^2 > 0) (ht' : z.1 ≤ T)
    (hB : 0 < B) (hb : ∀ t ∈ Icc (z.1-r^2) z.1, ∀ x, |x-z.2| ≤ 2*r → q (t,x) ≤ B) :
    ∃ (U : Flow) (A : Field), U.g = (fun w => r*slope Q δ (zoom z r w)) ∧
      Controlled (H.lo/2) (H.hi/2) ((H.K:ℝ)*√T) (B*H.factor) U A := by
  obtain ⟨U,hg,hu,hv⟩ := H.make_flow hQ hδ hr ht ht'
  have hT : 0 ≤ T := by nlinarith
  have hrT : r ≤ √T := Real.le_sqrt_of_sq_le (by linarith)
  let A (w : Pt) := H.coeff (zoom z r w)/2
  have hs (w : Pt) (hw : w ∈ box 1) : (zoom z r w).1 ∈ Ioc 0 T :=
    ⟨ht.trans_le (zoom_mem z hr hw).1.1,(zoom_mem z hr hw).1.2.trans ht'⟩
  have hx (w : Pt) (hw : w ∈ box 1) (y : ℝ) (hy : |(zoom z r w).2-y| ≤ δ) :
      q ((zoom z r w).1,y) ≤ B := by
    have hh := zoom_mem z hr hw
    refine hb _ hh.1 _ (abs_le.mpr ⟨?_,?_⟩) <;>
      linarith [hh.2.1,hh.2.2,(abs_le.mp hy).1,(abs_le.mp hy).2]
  refine ⟨U,A,hg,half_pos H.positive,by positivity,mul_nonneg hB.le
    (zero_le_one.trans (H.factor_one hT)),?_,?_,?_,?_,?_⟩
  · have hh := H.coeff_bdd.comp (zoom_cont z r).measurable
    obtain ⟨C,hC,h⟩ := hh.bound
    refine ⟨hh.meas.div_const _,C/2,by positivity,fun w => ?_⟩
    unfold A
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
    exact h _
  · intro w hw
    have h := Ioc_subset_Icc_self (hs w hw)
    unfold A
    rw [H.coeff_eq h]
    exact ⟨by linarith [(H.bounds _ h (zoom z r w).2).1],
      by linarith [(H.bounds _ h (zoom z r w).2).2]⟩
  · intro t h x hx' y _
    have ht₀ := Ioc_subset_Icc_self (hs (t,x) ⟨h,hx'⟩)
    have h₀ : z.1+r^2*t ∈ Icc 0 T := ht₀
    have hh := (H.lip _ h₀).dist_le_mul (z.2+r*x) (z.2+r*y)
    rw [Real.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hr] at hh
    simp only [A,zoom,H.coeff_eq h₀,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hk : (H.K:ℝ) * (r*|x-y|) ≤ H.K * √T * |x-y| := by rw [← mul_assoc]; gcongr
    exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans (hh.trans hk)
  · intro w hw
    rw [hu]
    exact (density_bound Q hδ (hl _ (hs w hw)) hB (hx w hw)).trans
      (le_mul_of_one_le_right hB.le (H.factor_one hT))
  intro w hw
  have h := hs w hw
  have hh := commutator H (Ioc_subset_Icc_self h) hδ (hl _ h) hB (hx w hw)
  unfold Flow.error A
  rw [hg,hv,H.coeff_eq (Ioc_subset_Icc_self h)]
  dsimp only
  rw [mul_left_comm _ r,← mul_sub,abs_mul,abs_of_pos hr]
  refine (mul_le_mul hrT hh (abs_nonneg _) (sqrt_nonneg _)).trans ?_
  unfold factor
  linarith


/-- Coefficients sharing the same ellipticity and spatial Lipschitz bounds. -/
def SameBounds {a' : Field} (G : Elliptic a' T) :=
  G.lo = H.lo ∧ G.hi = H.hi ∧ G.K = H.K

theorem same : H.SameBounds H := ⟨rfl,rfl,rfl⟩

include H in
theorem uniform_interior (hT : 0 < T) (hp : 1 ≤ p) :
    ∃ D : ℝ, 0 < D ∧ ∀ {a₁ : Field} (A : Elliptic a₁ T), H.SameBounds A →
      ∀ {Q : ℝ → ProbabilityMeasure ℝ} {q : Field} {δ r B : ℝ} {z : Pt},
      PriceEquation a₁ T Q → (∀ t ∈ Ioc 0 T, SliceLaw (Q t) (fun y => q (t,y))) →
      0 < δ → δ ≤ r → 0 < r → z.1-r^2 > 0 → z.1 ≤ T → 0 < B →
      (∀ t ∈ Icc (z.1-r^2) z.1, ∀ x, |x-z.2| ≤ 2*r → q (t,x) ≤ B) →
      (∫ w in rect z (r/4), |slope Q δ w|^p) ≤ D*r^3*(B/r)^p := by
  obtain ⟨C,hC,h⟩ := interior_gradient (half_pos H.positive) (H.hi/2) ((H.K:ℝ)*√T) hp
  have hf := zero_lt_one.trans_le (H.factor_one hT.le)
  refine ⟨C*H.factor^p,by positivity,?_⟩
  intro a₁ A he Q q δ r B z hQ hl hδ hδ' hr ht ht' hB hb
  obtain ⟨U,W,hg,hu⟩ := A.flow_control hQ hl hδ hδ' hr ht ht' hB hb
  have heq : A.factor = H.factor := by unfold factor fee; rw [he.2.1,he.2.2]
  rw [he.1,he.2.1,he.2.2,heq] at hu
  have hh := h hu (mul_pos hB hf)
  have hc : Continuous (slope Q δ) :=
    plain_continuous hQ.1 (contDiff_infty_iff_deriv.mp (scalarScaledBump_smooth δ)).2
      (bump_compact hδ).deriv
  have hs : Continuous (fun w => |slope Q δ w|^p) :=
    hc.abs.rpow_const (fun _ => Or.inr (by linarith))
  rw [hg] at hh
  simp only [abs_mul,abs_of_pos hr,Real.mul_rpow hr.le (abs_nonneg _),integral_const_mul,
    Real.mul_rpow hB.le hf.le] at hh
  rw [show r/4 = r*(1/4) by ring,zoom_integral z hr (by norm_num : (0:ℝ) < 1/4) hs,
    Real.div_rpow hB.le hr.le,← mul_div_assoc,le_div_iff₀ (rpow_pos_of_pos hr p)]
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg hr.le 3)]

include H in
theorem scalar_interior (hT : 0 < T) (hp : 1 ≤ p) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Q : ℝ → ProbabilityMeasure ℝ} {q : Field} {δ r B : ℝ} {z : Pt},
      PriceEquation a T Q → (∀ t ∈ Ioc 0 T, SliceLaw (Q t) (fun y => q (t,y))) →
      0 < δ → δ ≤ r → 0 < r → z.1-r^2 > 0 → z.1 ≤ T → 0 < B →
      (∀ t ∈ Icc (z.1-r^2) z.1, ∀ x, |x-z.2| ≤ 2*r → q (t,x) ≤ B) →
      (∫ w in rect z (r/4), |slope Q δ w|^p) ≤ D*r^3*(B/r)^p := by
  obtain ⟨D,hD,h⟩ := H.uniform_interior hT hp
  exact ⟨D,hD,h H H.same⟩

end Elliptic
end
end LSV.Calibration.V5

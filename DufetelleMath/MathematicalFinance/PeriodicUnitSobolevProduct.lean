/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicUnitSobolevContinuous
import DufetelleMath.MathematicalFinance.TangentUnitSobolevWeight
import Mathlib.Data.Nat.Choose.Sum
import Foundations.Analysis.BochnerTameProduct

/-! A product estimate for periodic Sobolev jets. -/

open Set MeasureTheory LSV LSV.CommonMarginal
open scoped ENNReal ContDiff

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev Smooth := smoothPeriodicFunctions 1 1
private abbrev J := smoothPeriodicHigherSobolevLinearMap 1 1
private abbrev H := periodicSobolevHn 1 1

private def smoothMixed (m n : ℕ) (u : Smooth) : Smooth :=
  (smoothPeriodicPriceDerivative^[m]) ((smoothPeriodicFactorDerivative^[n]) u)

private theorem smoothMixed_val (m n : ℕ) (u : Smooth) :
    (smoothMixed m n u).val = mixedPartial (m,n) u.val := by
  have px (a : ℕ) (v : Smooth) :
      ((smoothPeriodicPriceDerivative^[a]) v).val = repeatedPartialX a v.val := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [Function.iterate_succ_apply', repeatedPartialX]
      exact congrArg partialX ih
  have py (a : ℕ) (v : Smooth) :
      ((smoothPeriodicFactorDerivative^[a]) v).val = repeatedPartialY a v.val := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [Function.iterate_succ_apply', repeatedPartialY]
      exact congrArg partialY ih
  change ((smoothPeriodicPriceDerivative^[m]) ((smoothPeriodicFactorDerivative^[n]) u)).val = _
  rw [px,py]
  rfl

private theorem norm_smooth_iterate_le (D : Smooth → Smooth)
    (hD : ∀ r u, ‖J r (D u)‖ ≤ ‖J (r + 1) u‖)
    (n r : ℕ) (u : Smooth) : ‖J r ((D^[n]) u)‖ ≤ ‖J (r + n) u‖ := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hD r _).trans ((ih (r + 1)).trans_eq (by rw [show r + 1 + n = r + (n + 1) by omega]))

private theorem norm_smoothMixed_le (m n r : ℕ) (u : Smooth) :
    ‖J r (smoothMixed m n u)‖ ≤ ‖J (r + m + n) u‖ := by
  have hx (j : ℕ) (f : Smooth) : ‖J j (smoothPeriodicPriceDerivative f)‖ ≤ ‖J (j + 1) f‖ := by
    unfold smoothPeriodicPriceDerivative
    rw [← periodicSobolevHnDx_on_smooth 1 1 j f]
    exact norm_periodicSobolevHnDx_apply_le 1 1 j _
  have hy (j : ℕ) (f : Smooth) : ‖J j (smoothPeriodicFactorDerivative f)‖ ≤ ‖J (j + 1) f‖ := by
    unfold smoothPeriodicFactorDerivative
    rw [← periodicSobolevHnDy_on_smooth 1 1 j f]
    exact norm_periodicSobolevHnDy_apply_le 1 1 j _
  exact (norm_smooth_iterate_le smoothPeriodicPriceDerivative hx m r _).trans
    (norm_smooth_iterate_le smoothPeriodicFactorDerivative hy n (r + m) u)

set_option maxHeartbeats 1300000 in
private theorem norm_mixedPartial_eval_le (m n r : ℕ) (h : 2 + m + n ≤ r)
    (u : Smooth) (z : PeriodicUnitCell) : ‖mixedPartial (m,n) u.val z.val‖ ≤ 4 * ‖J r u‖ := by
  rw [← smoothMixed_val m n u]
  refine (norm_smoothPeriodic_eval_le_four_h2 (smoothMixed m n u) z).trans ?_
  apply mul_le_mul_of_nonneg_left ((norm_smoothMixed_le m n 2 u).trans ?_) (by norm_num)
  rw [← periodicSobolevHnRestrict_on_smooth 1 1 h u]
  exact norm_periodicSobolevHnRestrict_apply_le 1 1 h (J r u)

/-- Pointwise multiplication of smooth unit-periodic fields. -/
def unitSmoothPeriodicProduct (u v : Smooth) : Smooth :=
  ⟨fun z => u.val z * v.val z, u.prop.1.mul v.prop.1, u.prop.2.mul v.prop.2⟩

private abbrev μ := (cellMeasure 1).prod (cellMeasure 1)

private def smoothL2 : Smooth →ₗ[ℝ] PeriodicRectangleL2 1 1 :=
  (LinearMap.proj (⟨(0,0),by decide⟩ : PeriodicDerivativeIndex 0)).comp (smoothPeriodicHigherSobolevJet 1 1 0)

private theorem smoothL2_ae (u : Smooth) : smoothL2 u =ᵐ[μ] u.val :=
  smoothPeriodicHigherSobolevJet_coe 1 1 0 u ⟨(0,0),by decide⟩

private theorem smoothL2_mixed_eq (u : Smooth) (r : ℕ) (α : PeriodicDerivativeIndex r) :
    smoothL2 (smoothMixed α.val.1.val α.val.2.val u) = (J r u).val α := by
  apply Lp.ext
  exact ((smoothL2_ae _).trans (Filter.EventuallyEq.of_eq (smoothMixed_val _ _ u))).trans
    (smoothPeriodicHigherSobolevJet_coe 1 1 r u α).symm

private theorem norm_smoothL2_mixed_le (u : Smooth) (r m n : ℕ) (h : m + n ≤ r) :
    ‖smoothL2 (smoothMixed m n u)‖ ≤ ‖J r u‖ := by
  let α : PeriodicDerivativeIndex r := ⟨(⟨m,by omega⟩,⟨n,by omega⟩),h⟩
  have e : smoothL2 (smoothMixed m n u) = (J r u).val α := smoothL2_mixed_eq u r α
  rw [e]
  exact norm_le_pi_norm (J r u).val α

private theorem norm_smoothL2_product_le (u v : Smooth) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ z : PeriodicUnitCell, ‖u.val z.val‖ ≤ C) :
    ‖smoothL2 (unitSmoothPeriodicProduct u v)‖ ≤ C * ‖smoothL2 v‖ := by
  have hp : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [show μ = rectangleMeasure 1 1 by simp [μ,cellMeasure,rectangleMeasure]]
    exact rectangleMeasure_ae_mem 1 1
  let D := smoothL2 (unitSmoothPeriodicProduct u v)
  let V := smoothL2 v
  have h : ∀ᵐ z ∂μ, ‖D z‖ ≤ C * ‖V z‖ := by
    filter_upwards [hp, smoothL2_ae (unitSmoothPeriodicProduct u v), smoothL2_ae v] with z hz hd hv
    change ‖smoothL2 (unitSmoothPeriodicProduct u v) z‖ ≤ C * ‖smoothL2 v z‖
    rw [hd,hv,show (unitSmoothPeriodicProduct u v).val z = u.val z * v.val z from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_right (hu ⟨z,hz⟩) (norm_nonneg _)
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable D) h (2 : ℝ≥0∞)
  have hp := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top V)) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← Lp.norm_def, ← Lp.norm_def] at hp
  exact hp

private def binomialFactor (m n i j : ℕ) : ℝ := (m.choose i : ℝ) * (n.choose j : ℝ)

private theorem sum_binomialFactor (m n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (m + 1), binomialFactor m n i j) =
      (2 : ℝ) ^ (m + n) := by
  simp only [binomialFactor, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
    Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, pow_add]

private theorem mixed_unitSmoothPeriodicProduct_eq (u v : Smooth) (m n : ℕ) :
    smoothMixed m n (unitSmoothPeriodicProduct u v) =
      ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (m + 1),
        binomialFactor m n i j • unitSmoothPeriodicProduct (smoothMixed i j u) (smoothMixed (m - i) (n - j) v) := by
  apply Subtype.ext
  change _ = Smooth.subtype _
  simp only [map_sum, map_smul]
  funext z
  rw [smoothMixed_val]
  have e := mixedPartial_product m n u.val v.val u.prop.1 v.prop.1 z
  change mixedPartial (m,n) (unitSmoothPeriodicProduct u v).val z = _ at e
  rw [e]
  simp only [Finset.sum_apply, Pi.smul_apply, Submodule.subtype_apply, smul_eq_mul, binomialFactor]
  apply Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  change _ = _ * ((smoothMixed i j u).val z * (smoothMixed (m - i) (n - j) v).val z)
  rw [smoothMixed_val, smoothMixed_val, mul_assoc]

private theorem norm_smoothL2_mixed_product_le (r m n i j : ℕ) (hr : 4 ≤ r)
    (hdeg : m + n ≤ r + 1) (hi : i ≤ m) (hj : j ≤ n) (u v : Smooth) :
    ‖smoothL2 (unitSmoothPeriodicProduct (smoothMixed i j u) (smoothMixed (m - i) (n - j) v))‖ ≤
      4 * (‖J r u‖ * ‖J (r + 1) v‖ + ‖J (r + 1) u‖ * ‖J r v‖) := by
  have ht : i + j + ((m - i) + (n - j)) ≤ r + 1 := by omega
  by_cases hs : 2 + i + j ≤ r
  · have H := norm_smoothL2_product_le (smoothMixed i j u) (smoothMixed (m - i) (n - j) v)
      (C := 4 * ‖J r u‖) (by positivity) (fun z => by
        rw [smoothMixed_val]
        exact norm_mixedPartial_eval_le i j r hs u z)
    refine H.trans ((mul_le_mul_of_nonneg_left (norm_smoothL2_mixed_le v (r + 1) _ _ (by omega))
      (by positivity)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
  · have hs' : 2 + (m - i) + (n - j) ≤ r := by omega
    have H := norm_smoothL2_product_le (smoothMixed (m - i) (n - j) v) (smoothMixed i j u)
      (C := 4 * ‖J r v‖) (by positivity) (fun z => by
        rw [smoothMixed_val]
        exact norm_mixedPartial_eval_le _ _ r hs' v z)
    have e : unitSmoothPeriodicProduct (smoothMixed i j u) (smoothMixed (m - i) (n - j) v) =
        unitSmoothPeriodicProduct (smoothMixed (m - i) (n - j) v) (smoothMixed i j u) :=
      Subtype.ext (funext fun z => mul_comm _ _)
    rw [e]
    refine H.trans ((mul_le_mul_of_nonneg_left (norm_smoothL2_mixed_le u (r + 1) _ _ (by omega))
      (by positivity)).trans ?_)
    rw [mul_assoc, mul_comm ‖J r v‖]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)

set_option maxHeartbeats 1900000 in
/-- At Sobolev orders `r+1` with `4 ≤ r`, a product on the smooth
core costs one order-(r) factor and one order-(r+1) factor. -/
theorem norm_smoothPeriodic_product_le (r : ℕ) (hr : 4 ≤ r) (u v : Smooth) :
    ‖J (r + 1) (unitSmoothPeriodicProduct u v)‖ ≤
      4 * (2 : ℝ) ^ (r + 1) * (‖J r u‖ * ‖J (r + 1) v‖ + ‖J (r + 1) u‖ * ‖J r v‖) := by
  let M := 4 * (‖J r u‖ * ‖J (r + 1) v‖ + ‖J (r + 1) u‖ * ‖J r v‖)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  change ‖(J (r + 1) (unitSmoothPeriodicProduct u v)).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro α
  let m := α.val.1.val
  let n := α.val.2.val
  have hdeg : m + n ≤ r + 1 := α.prop
  rw [← smoothL2_mixed_eq, mixed_unitSmoothPeriodicProduct_eq, map_sum]
  simp only [map_sum, map_smul]
  let q (j i : ℕ) := binomialFactor m n i j •
    smoothL2 (unitSmoothPeriodicProduct (smoothMixed i j u) (smoothMixed (m - i) (n - j) v))
  calc
    ‖∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (m + 1), q j i‖
        ≤ ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (m + 1), ‖q j i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (m + 1), binomialFactor m n i j * M := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro i hi
      have b : 0 ≤ binomialFactor m n i j := by unfold binomialFactor; positivity
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [q]
      rw [norm_smul, Real.norm_of_nonneg b]
      exact mul_le_mul_of_nonneg_left (norm_smoothL2_mixed_product_le r m n i j hr hdeg hi' hj' u v) b
    _ = (2 : ℝ) ^ (m + n) * M := by simp only [← Finset.sum_mul, sum_binomialFactor]
    _ ≤ (2 : ℝ) ^ (r + 1) * M :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hdeg) hM
    _ = _ := by dsimp only [M]; ring


local instance (k : ℕ) : NormedAddCommGroup (H k →L[ℝ] H k) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H k) (H k)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) inferInstance

local instance (k : ℕ) : NormedSpace ℝ (H k →L[ℝ] H k) :=
  ⟨fun c f => ContinuousLinearMap.opNorm_smul_le c f⟩

local instance (k : ℕ) : CompleteSpace (H k) := completeSpace_periodicSobolevHn 1 1 k

private theorem unitSmoothPeriodicProduct_add_left (u v w : Smooth) :
    unitSmoothPeriodicProduct (u + v) w = unitSmoothPeriodicProduct u w + unitSmoothPeriodicProduct v w :=
  Subtype.ext (funext fun z => add_mul (u.val z) (v.val z) (w.val z))

private theorem unitSmoothPeriodicProduct_smul_left (c : ℝ) (u v : Smooth) :
    unitSmoothPeriodicProduct (c • u) v = c • unitSmoothPeriodicProduct u v :=
  Subtype.ext (funext fun z => mul_assoc c (u.val z) (v.val z))

private theorem periodicUnitSobolevMultiplier_on_product (k : ℕ) (u v : Smooth) :
    periodicUnitSobolevMultiplier k u (J k v) = J k (unitSmoothPeriodicProduct u v) :=
  periodicUnitSobolevMultiplier_on_smooth k u v

private def periodicProductMultiplier (k : ℕ) : Smooth →ₗ[ℝ] (H k →L[ℝ] H k) where
  toFun := periodicUnitSobolevMultiplier k
  map_add' u v := by
    let A := periodicUnitSobolevMultiplier k (u + v)
    let B := periodicUnitSobolevMultiplier k u + periodicUnitSobolevMultiplier k v
    apply ContinuousLinearMap.ext
    intro w
    change A w = B w
    refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 k).induction_on w
      (isClosed_eq A.continuous B.continuous) fun f => ?_
    change periodicUnitSobolevMultiplier k (u + v) (J k f) =
      periodicUnitSobolevMultiplier k u (J k f) + periodicUnitSobolevMultiplier k v (J k f)
    rw [periodicUnitSobolevMultiplier_on_product, periodicUnitSobolevMultiplier_on_product,
      periodicUnitSobolevMultiplier_on_product, unitSmoothPeriodicProduct_add_left, map_add]
  map_smul' c u := by
    let A := periodicUnitSobolevMultiplier k (c • u)
    let B := c • periodicUnitSobolevMultiplier k u
    apply ContinuousLinearMap.ext
    intro w
    change A w = B w
    refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 k).induction_on w
      (isClosed_eq A.continuous B.continuous) fun f => ?_
    change periodicUnitSobolevMultiplier k (c • u) (J k f) =
      c • periodicUnitSobolevMultiplier k u (J k f)
    rw [periodicUnitSobolevMultiplier_on_product, periodicUnitSobolevMultiplier_on_product,
      unitSmoothPeriodicProduct_smul_left, map_smul]

set_option maxHeartbeats 1500000 in
private theorem norm_periodicProductMultiplier_le (r : ℕ) (hr : 4 ≤ r) (u : Smooth) :
    ‖periodicProductMultiplier (r + 1) u‖ ≤ (8 * (2 : ℝ) ^ (r + 1)) * ‖J (r + 1) u‖ := by
  let A := periodicUnitSobolevMultiplier (r + 1) u
  let C := (8 * (2 : ℝ) ^ (r + 1)) * ‖J (r + 1) u‖
  change ‖A‖ ≤ C
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  apply A.opNorm_le_bound hC
  intro v
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (r + 1)).induction_on v
    (isClosed_le A.continuous.norm (continuous_const.mul continuous_norm)) fun f => ?_
  have h (g : Smooth) : ‖J r g‖ ≤ ‖J (r + 1) g‖ :=
    norm_periodicSobolevHnRestrict_apply_le 1 1 (Nat.le_succ r) (J (r + 1) g)
  change ‖periodicUnitSobolevMultiplier (r + 1) u (J (r + 1) f)‖ ≤ C * ‖J (r + 1) f‖
  rw [periodicUnitSobolevMultiplier_on_product]
  refine (norm_smoothPeriodic_product_le r hr u f).trans ?_
  calc
    _ ≤ 4 * (2 : ℝ) ^ (r + 1) * (‖J (r + 1) u‖ * ‖J (r + 1) f‖ +
      ‖J (r + 1) u‖ * ‖J (r + 1) f‖) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (h u) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (h f) (norm_nonneg _))) (by positivity)
    _ = _ := by dsimp only [C]; ring

/-- Bounded bilinear multiplication on the completed periodic Sobolev
graph of order `r+1` for `r ≥ 4`. -/
def periodicUnitSobolevProduct (r : ℕ) (_hr : 4 ≤ r) : H (r + 1) →L[ℝ] H (r + 1) →L[ℝ] H (r + 1) :=
  (periodicProductMultiplier (r + 1)).extendOfNorm (J (r + 1))

/-- The extension is the classical pointwise product on smooth fields. -/
theorem periodicUnitSobolevProduct_on_smooth (r : ℕ) (hr : 4 ≤ r) (u v : Smooth) :
    periodicUnitSobolevProduct r hr (J (r + 1) u) (J (r + 1) v) =
      J (r + 1) (unitSmoothPeriodicProduct u v) := by
  have e : periodicUnitSobolevProduct r hr (J (r + 1) u) = periodicProductMultiplier (r + 1) u :=
    LinearMap.extendOfNorm_eq (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (r + 1))
      ⟨_,norm_periodicProductMultiplier_le r hr⟩ u
  exact (DFunLike.congr_fun e (J (r + 1) v)).trans (periodicUnitSobolevMultiplier_on_product (r + 1) u v)

set_option maxHeartbeats 2000000 in
/-- The completed graph satisfies the same tame estimate as its smooth
core, with the two order-`r` norms realized by restriction of the jets. -/
theorem norm_periodicUnitSobolevProduct_le (r : ℕ) (hr : 4 ≤ r) (u v : H (r + 1)) :
    let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ r)
    ‖periodicUnitSobolevProduct r hr u v‖ ≤
      4 * (2 : ℝ) ^ (r + 1) * (‖R u‖ * ‖v‖ + ‖u‖ * ‖R v‖) := by
  intro R
  let A := periodicUnitSobolevProduct r hr
  let L : H (r + 1) → H (r + 1) → ℝ := fun x y => ‖A x y‖
  let F : H (r + 1) → H (r + 1) → ℝ := fun x y =>
    4 * (2 : ℝ) ^ (r + 1) * (‖R x‖ * ‖y‖ + ‖x‖ * ‖R y‖)
  let d := denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (r + 1)
  have closed (x : H (r + 1)) : IsClosed {y | L x y ≤ F x y} := by
    apply isClosed_le
    · exact (A x).continuous.norm
    · dsimp only [F]
      fun_prop
  have closed' (y : H (r + 1)) : IsClosed {x | L x y ≤ F x y} := by
    apply isClosed_le
    · change Continuous (fun x => ‖A x y‖)
      fun_prop
    · dsimp only [F]
      fun_prop
  change L u v ≤ F u v
  refine d.induction_on u (closed' v) fun f => d.induction_on v (closed (J (r + 1) f)) fun g => ?_
  change ‖A (J (r + 1) f) (J (r + 1) g)‖ ≤
    4 * (2 : ℝ) ^ (r + 1) *
      (‖R (J (r + 1) f)‖ * ‖J (r + 1) g‖ + ‖J (r + 1) f‖ * ‖R (J (r + 1) g)‖)
  rw [periodicSobolevHnRestrict_on_smooth, periodicSobolevHnRestrict_on_smooth]
  have e : A (J (r + 1) f) (J (r + 1) g) = J (r + 1) (unitSmoothPeriodicProduct f g) :=
    periodicUnitSobolevProduct_on_smooth r hr f g
  rw [e]
  exact norm_smoothPeriodic_product_le r hr f g


set_option maxHeartbeats 2300000 in
/-- The higher-graph product is pointwise multiplication of the
continuous Sobolev representatives on the unit cell. -/
theorem periodicUnitSobolevProduct_continuousRepresentative (r : ℕ) (hr : 4 ≤ r)
    (u v : H (r + 1)) :
    let R := periodicSobolevHnRestrict 1 1 (show 2 ≤ r + 1 by omega)
    periodicUnitSobolevH2ToContinuous (R (periodicUnitSobolevProduct r hr u v)) =
      periodicUnitSobolevH2ToContinuous (R u) * periodicUnitSobolevH2ToContinuous (R v) := by
  intro R
  let E := periodicUnitSobolevH2ToContinuous.comp R
  let A := periodicUnitSobolevProduct r hr
  let d := denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (r + 1)
  have hcRight (x : H (r + 1)) : IsClosed {y | E (A x y) = E x * E y} :=
    isClosed_eq (E.continuous.comp (A x).continuous) (continuous_const.mul E.continuous)
  have hcLeft (y : H (r + 1)) : IsClosed {x | E (A x y) = E x * E y} :=
    isClosed_eq (E.continuous.comp (A.continuous.clm_apply continuous_const)) (E.continuous.mul continuous_const)
  change E (A u v) = E u * E v
  refine d.induction_on u (hcLeft v) fun f =>
    d.induction_on v (hcRight (J (r + 1) f)) fun g => ?_
  have h : A (J (r + 1) f) (J (r + 1) g) = J (r + 1) (unitSmoothPeriodicProduct f g) :=
    periodicUnitSobolevProduct_on_smooth r hr f g
  change E (A (J (r + 1) f) (J (r + 1) g)) = E (J (r + 1) f) * E (J (r + 1) g)
  rw [h]
  apply ContinuousMap.ext
  intro z
  simp only [E, R, ContinuousLinearMap.comp_apply, ContinuousMap.mul_apply,
    periodicSobolevHnRestrict_on_smooth, periodicUnitSobolevH2ToContinuous_on_smooth]
  rfl

set_option maxHeartbeats 2000000 in
/-- Dropping the highest derivative coordinates commutes with the
periodic Sobolev product. -/
theorem periodicUnitSobolevProduct_restrict_succ (r : ℕ) (hr : 4 ≤ r)
    (u v : H (r + 2)) :
    let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (r + 1))
    R (periodicUnitSobolevProduct (r + 1) (by omega) u v) =
      periodicUnitSobolevProduct r hr (R u) (R v) := by
  intro R
  let A := periodicUnitSobolevProduct (r + 1) (show 4 ≤ r + 1 by omega)
  let B := periodicUnitSobolevProduct r hr
  let d := denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (r + 2)
  have hcRight (x : H (r + 2)) : IsClosed {y | R (A x y) = B (R x) (R y)} :=
    isClosed_eq (R.continuous.comp (A x).continuous) ((B (R x)).continuous.comp R.continuous)
  have hcLeft (y : H (r + 2)) : IsClosed {x | R (A x y) = B (R x) (R y)} :=
    isClosed_eq (R.continuous.comp (A.continuous.clm_apply continuous_const))
      ((B.continuous.comp R.continuous).clm_apply continuous_const)
  change R (A u v) = B (R u) (R v)
  refine d.induction_on u (hcLeft v) fun f =>
    d.induction_on v (hcRight (J (r + 2) f)) fun g => ?_
  have h : A (J (r + 2) f) (J (r + 2) g) = J (r + 2) (unitSmoothPeriodicProduct f g) :=
    periodicUnitSobolevProduct_on_smooth (r + 1) (by omega) f g
  change R (A (J (r + 2) f) (J (r + 2) g)) = B (R (J (r + 2) f)) (R (J (r + 2) g))
  rw [h]
  exact (periodicUnitSobolevProduct_on_smooth r hr f g).symm

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Two fields that are square-integrable in the high Sobolev order and
uniformly bounded after restriction have a square-integrable product
at the same high order. -/
theorem exists_periodicUnitSobolevProduct_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (r : ℕ) (hr : 4 ≤ r) (u v : Lp (H (r + 1)) 2 μ) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hu : ∀ᵐ t ∂μ, ‖periodicSobolevHnRestrict 1 1 (Nat.le_succ r) (u.val t)‖ ≤ U)
    (hv : ∀ᵐ t ∂μ, ‖periodicSobolevHnRestrict 1 1 (Nat.le_succ r) (v.val t)‖ ≤ V) :
    ∃ z : Lp (H (r + 1)) 2 μ,
      z.val =ᵐ[μ] (fun t => periodicUnitSobolevProduct r hr (u.val t) (v.val t)) ∧
        ‖z‖ ≤ 4 * (2 : ℝ) ^ (r + 1) * (U * ‖v‖ + V * ‖u‖) :=
  Analysis.exists_tame_bilinear_memLp_two (periodicUnitSobolevProduct r hr)
    (periodicSobolevHnRestrict 1 1 (Nat.le_succ r)) (by positivity) hU hV
    (norm_periodicUnitSobolevProduct_le r hr) u v hu hv

end

/-- Multiplication by a smooth factor through the Sobolev product agrees with its
bounded multiplier on the whole completed jet graph. -/
theorem periodicUnitSobolevProduct_smooth_left (r : ℕ) (hr : 4 ≤ r)
    (u : smoothPeriodicFunctions 1 1) :
    periodicUnitSobolevProduct r hr (smoothPeriodicHigherSobolevLinearMap 1 1 (r+1) u) =
      periodicUnitSobolevMultiplier (r+1) u := by
  have he := periodicUnitSobolevProduct_on_smooth r hr u
  let P := periodicUnitSobolevProduct r hr (smoothPeriodicHigherSobolevLinearMap 1 1 (r+1) u)
  let M := periodicUnitSobolevMultiplier (r+1) u
  have h : (fun y => P y) = fun y => M y := by
    refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (r+1)).equalizer P.continuous M.continuous ?_
    funext y
    exact (he y).trans (periodicUnitSobolevMultiplier_on_smooth (r+1) u y).symm
  exact ContinuousLinearMap.ext (congrFun h)

end DufetelleMath.MathematicalFinance

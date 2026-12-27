/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHigherSobolev
import Foundations.Analysis.LpBoundedMultiplier
import LSV.PeriodicMixedLeibniz
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Multiplication on the periodic integer-order Sobolev graph. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff Topology

namespace DufetelleMath.MathematicalFinance

noncomputable section

variable {Lx Ly : ℝ} {s : ℕ}

private abbrev Plane := ℝ × ℝ
private abbrev Weight := BoundedContinuousFunction Plane ℝ
local notation "X" => PeriodicRectangleL2 Lx Ly
local notation "ν" => Measure.prod (cellMeasure Lx) (cellMeasure Ly)
local notation "J" => (PeriodicDerivativeIndex s → X)
local notation "H" => periodicSobolevHn Lx Ly s

private abbrev PriceIndex (α : PeriodicDerivativeIndex s) := Fin (α.val.1.val + 1)
private abbrev FactorIndex (α : PeriodicDerivativeIndex s) := Fin (α.val.2.val + 1)

private def coefficientIndex (α : PeriodicDerivativeIndex s) (i : PriceIndex α) (j : FactorIndex α) :
    PeriodicDerivativeIndex s := by
  have h := α.prop
  have hi := i.isLt
  have hj := j.isLt
  exact ⟨(⟨i.val, by omega⟩, ⟨j.val, by omega⟩), by change i.val + j.val ≤ s; omega⟩

private def inputIndex (α : PeriodicDerivativeIndex s) (i : PriceIndex α) (j : FactorIndex α) :
    PeriodicDerivativeIndex s := by
  have h := α.prop
  exact ⟨(⟨α.val.1.val - i.val, by omega⟩, ⟨α.val.2.val - j.val, by omega⟩), by
    change (α.val.1.val - i.val) + (α.val.2.val - j.val) ≤ s
    omega⟩

private def binomial (α : PeriodicDerivativeIndex s) (i : PriceIndex α) (j : FactorIndex α) : ℝ :=
  (α.val.1.val.choose i.val : ℝ) * (α.val.2.val.choose j.val : ℝ)

private def weightJet (a : PeriodicDerivativeIndex s → Weight) : J →L[ℝ] J :=
  ContinuousLinearMap.pi fun α =>
    ∑ j : FactorIndex α, ∑ i : PriceIndex α,
      binomial α i j • (Analysis.lpBoundedMultiplier (a (coefficientIndex α i j))).comp
        (ContinuousLinearMap.proj (inputIndex α i j))

private theorem weightJet_apply (a : PeriodicDerivativeIndex s → Weight) (u : J)
    (α : PeriodicDerivativeIndex s) : weightJet a u α =
      ∑ j : FactorIndex α, ∑ i : PriceIndex α,
        binomial α i j • Analysis.lpBoundedMultiplier (a (coefficientIndex α i j))
          (u (inputIndex α i j)) := by
  simp only [weightJet, ContinuousLinearMap.pi_apply, sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

private theorem weightJet_on_smooth (a : PeriodicDerivativeIndex s → Weight)
    (g u : smoothPeriodicFunctions Lx Ly)
    (ha : ∀ α, (a α : Plane → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) g.val) :
    weightJet a (smoothPeriodicHigherSobolevJet Lx Ly s u) =
      smoothPeriodicHigherSobolevJet Lx Ly s
        ⟨fun z => g.val z * u.val z, g.prop.1.mul u.prop.1, g.prop.2.mul u.prop.2⟩ := by
  let w : smoothPeriodicFunctions Lx Ly :=
    ⟨fun z => g.val z * u.val z, g.prop.1.mul u.prop.1, g.prop.2.mul u.prop.2⟩
  let jet := smoothPeriodicHigherSobolevJet Lx Ly s
  funext α
  have h (i : PriceIndex α) (j : FactorIndex α) :
      (binomial α i j • Analysis.lpBoundedMultiplier (a (coefficientIndex α i j))
        (jet u (inputIndex α i j)) : X) =ᵐ[ν]
      fun z => binomial α i j * (mixedPartial (i.val,j.val) g.val z *
        mixedPartial (α.val.1.val - i.val,α.val.2.val - j.val) u.val z) := by
    let c := binomial α i j
    let v := jet u (inputIndex α i j)
    let b := a (coefficientIndex α i j)
    refine (Lp.coeFn_smul c (Analysis.lpBoundedMultiplier b v)).trans ?_
    have hb := ha (coefficientIndex α i j)
    have hv := smoothPeriodicHigherSobolevJet_coe Lx Ly s u (inputIndex α i j)
    filter_upwards [Analysis.lpBoundedMultiplier_coe b v, hb, hv] with z h₁ h₂ h₃
    change c * Analysis.lpBoundedMultiplier b v z = _
    change (b : Plane → ℝ) z = mixedPartial (i.val,j.val) g.val z at h₂
    change v z = mixedPartial (α.val.1.val - i.val,α.val.2.val - j.val) u.val z at h₃
    rw [h₁,h₂,h₃]
  rw [weightJet_apply]
  apply Lp.ext
  have hsum (j : FactorIndex α) :
      (∑ i : PriceIndex α, binomial α i j • Analysis.lpBoundedMultiplier (a (coefficientIndex α i j))
        (jet u (inputIndex α i j)) : X) =ᵐ[ν]
      fun z => ∑ i : PriceIndex α, binomial α i j * (mixedPartial (i.val,j.val) g.val z *
        mixedPartial (α.val.1.val - i.val,α.val.2.val - j.val) u.val z) := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have hr := eventuallyEq_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => h i j)
    exact hr.mono (by intro z hz; simpa only [Finset.sum_apply] using hz)
  have hw := smoothPeriodicHigherSobolevJet_coe Lx Ly s w α
  have hformula : (∑ j : FactorIndex α, fun z => ∑ i : PriceIndex α,
      binomial α i j * (mixedPartial (i.val,j.val) g.val z *
        mixedPartial (α.val.1.val - i.val,α.val.2.val - j.val) u.val z)) =ᵐ[ν]
      mixedPartial (α.val.1.val,α.val.2.val) w.val := by
    apply ae_of_all
    intro z
    simp only [Finset.sum_apply]
    change (∑ j : FactorIndex α, ∑ i : PriceIndex α, binomial α i j *
      (mixedPartial (i.val,j.val) g.val z * mixedPartial (α.val.1.val - i.val,α.val.2.val - j.val) u.val z)) =
      mixedPartial (α.val.1.val,α.val.2.val) (fun z => g.val z * u.val z) z
    have hm := mixedPartial_product α.val.1.val α.val.2.val g.val u.val g.prop.1 u.prop.1 z
    rw [hm]
    let F (i j : ℕ) := ((α.val.1.val.choose i : ℝ) * (α.val.2.val.choose j : ℝ)) *
      mixedPartial (i,j) g.val z * mixedPartial (α.val.1.val - i,α.val.2.val - j) u.val z
    calc
      _ = ∑ j : FactorIndex α, ∑ i : PriceIndex α, F i.val j.val := by simp only [F, binomial, mul_assoc]
      _ = ∑ j : FactorIndex α, ∑ i ∈ Finset.range (α.val.1.val + 1), F i j.val :=
        Finset.sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (fun i => F i j.val) _
      _ = ∑ j ∈ Finset.range (α.val.2.val + 1), ∑ i ∈ Finset.range (α.val.1.val + 1), F i j :=
        Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ Finset.range (α.val.1.val + 1), F i j)
        (α.val.2.val + 1)
  exact (Lp.coeFn_finsetSum _ _).trans
    ((eventuallyEq_sum (fun j _ => hsum j)).trans (hformula.trans hw.symm))

/-- Multiplication by a smooth periodic scalar coefficient extends to
`H^s`. The bounded representatives of the mixed derivatives only need
to agree with the smooth field almost everywhere on the periodic cell. -/
def periodicHigherSobolevWeight (a : PeriodicDerivativeIndex s → Weight)
    (g : smoothPeriodicFunctions Lx Ly)
    (ha : ∀ α, (a α : Plane → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) g.val) :
    H →L[ℝ] H :=
  let V := periodicSobolevHn Lx Ly s
  let A := (weightJet a).comp V.subtypeL
  A.codRestrict V fun u => by
    have hc : IsClosed (H : Set J) := Submodule.isClosed_topologicalClosure _
    refine (denseRange_smoothPeriodicHigherSobolevLinearMap Lx Ly s).induction_on u
      (hc.preimage A.continuous) fun f => ?_
    change weightJet a (smoothPeriodicHigherSobolevJet Lx Ly s f) ∈ H
    rw [weightJet_on_smooth a g f ha]
    exact (smoothPeriodicHigherSobolevLinearMap Lx Ly s
      ⟨fun z => g.val z * f.val z, g.prop.1.mul f.prop.1, g.prop.2.mul f.prop.2⟩).prop

/-- On the smooth core the extended operator is multiplication of fields. -/
theorem periodicHigherSobolevWeight_on_smooth (a : PeriodicDerivativeIndex s → Weight)
    (g u : smoothPeriodicFunctions Lx Ly)
    (ha : ∀ α, (a α : Plane → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) g.val) :
    periodicHigherSobolevWeight a g ha (smoothPeriodicHigherSobolevLinearMap Lx Ly s u) =
      smoothPeriodicHigherSobolevLinearMap Lx Ly s
        ⟨fun z => g.val z * u.val z, g.prop.1.mul u.prop.1, g.prop.2.mul u.prop.2⟩ :=
  Subtype.ext (weightJet_on_smooth a g u ha)

/-- The order-zero value is multiplied by the order-zero coefficient on
all of the higher Sobolev graph. -/
theorem periodicHigherSobolevWeight_value (a : PeriodicDerivativeIndex s → Weight)
    (g : smoothPeriodicFunctions Lx Ly)
    (ha : ∀ α, (a α : Plane → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) g.val)
    (u : H) :
    let α₀ : PeriodicDerivativeIndex s := ⟨(0,0), by simp⟩
    (periodicHigherSobolevWeight a g ha u).val α₀ = Analysis.lpBoundedMultiplier (a α₀) (u.val α₀) := by
  intro α₀
  change weightJet a u.val α₀ = _
  rw [weightJet_apply]
  have hI (i : PriceIndex α₀) : i.val = 0 := by
    have hi := i.isLt
    simp only [α₀, Fin.val_zero] at hi
    omega
  have hJ (j : FactorIndex α₀) : j.val = 0 := by
    have hj := j.isLt
    simp only [α₀, Fin.val_zero] at hj
    omega
  have eq (i : PriceIndex α₀) (j : FactorIndex α₀) :
      binomial α₀ i j • Analysis.lpBoundedMultiplier (a (coefficientIndex α₀ i j))
        (u.val (inputIndex α₀ i j)) = Analysis.lpBoundedMultiplier (a α₀) (u.val α₀) := by
    simp [α₀, binomial, coefficientIndex, inputIndex, hI i, hJ j]
  simp_rw [eq]
  simp [α₀]

private theorem sum_binomial (α : PeriodicDerivativeIndex s) :
    (∑ j : FactorIndex α, ∑ i : PriceIndex α, binomial α i j) ≤ (2 : ℝ) ^ s := by
  have sum_choose (n : ℕ) : (∑ i : Fin (n + 1), (n.choose i.val : ℝ)) = 2 ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (n.choose i : ℝ)), ← Nat.cast_sum, Nat.sum_range_choose]
    norm_num
  simp only [binomial, ← Finset.sum_mul, sum_choose]
  rw [← Finset.mul_sum, sum_choose, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) α.prop

/-- The order-`s` multiplication operators are Lipschitz in the maximum
uniform norm of all coefficient derivatives. The constant `2^s` is the
largest sum of binomial weights in any derivative coordinate. -/
theorem norm_periodicHigherSobolevWeight_sub_le (a b : PeriodicDerivativeIndex s → Weight)
    (f g : smoothPeriodicFunctions Lx Ly)
    (ha : ∀ α, (a α : Plane → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) f.val)
    (hb : ∀ α, (b α : Plane → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) g.val) :
    ‖periodicHigherSobolevWeight a f ha - periodicHigherSobolevWeight b g hb‖ ≤ (2 : ℝ)^s * ‖a - b‖ := by
  let M : Weight → X →L[ℝ] X := Analysis.lpBoundedMultiplier
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (norm_nonneg _)) fun u => ?_
  change ‖weightJet a u.val - weightJet b u.val‖ ≤ 2 ^ s * ‖a - b‖ * ‖u‖
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun α => ?_
  change ‖weightJet a u.val α - weightJet b u.val α‖ ≤ _
  rw [weightJet_apply, weightJet_apply, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub]
  apply (norm_sum_le _ _).trans
  have h (j : FactorIndex α) (i : PriceIndex α) :
      ‖binomial α i j • (M (a (coefficientIndex α i j)) (u.val (inputIndex α i j)) -
        M (b (coefficientIndex α i j)) (u.val (inputIndex α i j)))‖ ≤
        binomial α i j * (‖a - b‖ * ‖u‖) := by
    let v := u.val (inputIndex α i j)
    let β := coefficientIndex α i j
    let D := M (a β) - M (b β)
    have hD : ‖D‖ ≤ ‖a - b‖ :=
      (Analysis.norm_lpBoundedMultiplier_sub_le _ _).trans (norm_le_pi_norm (a - b) β)
    have hv : ‖v‖ ≤ ‖u‖ := norm_le_pi_norm u.val (inputIndex α i j)
    have hc : 0 ≤ binomial α i j := by unfold binomial; positivity
    change ‖binomial α i j • D v‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left ((D.le_opNorm _).trans
      (mul_le_mul hD hv (norm_nonneg _) (norm_nonneg _))) hc
  calc
    _ ≤ ∑ j : FactorIndex α, ∑ i : PriceIndex α, binomial α i j * (‖a - b‖ * ‖u‖) :=
      Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h j i)
    _ = (∑ j : FactorIndex α, ∑ i : PriceIndex α, binomial α i j) * (‖a - b‖ * ‖u‖) := by
      simp_rw [← Finset.sum_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (sum_binomial α) (by positivity)

set_option maxHeartbeats 850000 in
/-- Supremum-norm continuity of the coefficient jets implies operator-norm
continuity of multiplication on the higher Sobolev graph. -/
theorem continuous_periodicHigherSobolevWeight {P : Type*} [TopologicalSpace P]
    (a : P → PeriodicDerivativeIndex s → Weight) (ca : Continuous a)
    (g : P → smoothPeriodicFunctions Lx Ly)
    (ha : ∀ p α, (a p α : Plane → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) (g p).val) :
    Continuous (fun p => periodicHigherSobolevWeight (a p) (g p) (ha p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  change Filter.Tendsto (fun q => periodicHigherSobolevWeight (a q) (g q) (ha q)) (𝓝 p)
    (𝓝 (periodicHigherSobolevWeight (a p) (g p) (ha p)))
  apply (Metric.tendsto_nhds (α := (H →L[ℝ] H))).mpr
  intro ε hε
  let K : ℝ := 2 ^ s
  have hK : 0 < K := by positivity
  have ca' : Filter.Tendsto a (𝓝 p) (𝓝 (a p)) := ca.continuousAt
  have h := (Metric.tendsto_nhds (α := PeriodicDerivativeIndex s → Weight)).mp ca' (ε / K) (div_pos hε hK)
  filter_upwards [h] with q hq
  rw [dist_eq_norm] at hq
  rw [@dist_eq_norm _ ContinuousLinearMap.toSeminormedAddCommGroup]
  exact (norm_periodicHigherSobolevWeight_sub_le (a q) (a p) (g q) (g p) (ha q) (ha p)).trans_lt
    (calc
      K * ‖a q - a p‖ < K * (ε / K) := mul_lt_mul_of_pos_left hq hK
      _ = ε := by rw [mul_div_cancel₀ _ hK.ne'])

local notation "Smooth" => smoothPeriodicFunctions Lx Ly

private def prodSmooth (g u : Smooth) : Smooth :=
  ⟨fun z => g.val z * u.val z, g.prop.1.mul u.prop.1, g.prop.2.mul u.prop.2⟩

private def dxSmooth (g : Smooth) : Smooth :=
  ⟨partialX g.val, smooth_partialX _ g.prop.1, periodicXY_partialX _ _ _ g.prop.1 g.prop.2⟩

private def dySmooth (g : Smooth) : Smooth :=
  ⟨partialY g.val, smooth_partialY _ g.prop.1, periodicXY_partialY _ _ _ g.prop.1 g.prop.2⟩

set_option maxHeartbeats 1300000 in
private theorem weight_derivative_commutator
    (D : periodicSobolevHn Lx Ly (s + 1) →L[ℝ] periodicSobolevHn Lx Ly s) (d : Smooth → Smooth)
    (hd : ∀ u, D (smoothPeriodicHigherSobolevLinearMap Lx Ly (s + 1) u) =
      smoothPeriodicHigherSobolevLinearMap Lx Ly s (d u))
    (prod_rule : ∀ g u, d (prodSmooth g u) = prodSmooth g (d u) + prodSmooth (d g) u)
    (a : PeriodicDerivativeIndex (s + 1) → Weight) (a₀ a₁ : PeriodicDerivativeIndex s → Weight)
    (g : Smooth)
    (ha : ∀ α, (a α : ℝ × ℝ → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) g.val)
    (h₀ : ∀ α, (a₀ α : ℝ × ℝ → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) g.val)
    (h₁ : ∀ α, (a₁ α : ℝ × ℝ → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) (d g).val) :
    D.comp (periodicHigherSobolevWeight a g ha) =
      (periodicHigherSobolevWeight a₀ g h₀).comp D +
        (periodicHigherSobolevWeight a₁ (d g) h₁).comp (periodicSobolevHnRestrict Lx Ly (Nat.le_succ s)) := by
  let M := periodicHigherSobolevWeight a g ha
  let M₀ := periodicHigherSobolevWeight a₀ g h₀
  let M₁ := periodicHigherSobolevWeight a₁ (d g) h₁
  let R := periodicSobolevHnRestrict Lx Ly (Nat.le_succ s)
  let A := D.comp M
  let B := M₀.comp D + M₁.comp R
  apply ContinuousLinearMap.ext
  intro v
  change A v = B v
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap Lx Ly (s + 1)).induction_on v
    (isClosed_eq A.continuous B.continuous) fun u => ?_
  let j := smoothPeriodicHigherSobolevLinearMap Lx Ly (s + 1)
  let k := smoothPeriodicHigherSobolevLinearMap Lx Ly s
  change D (M (j u)) = M₀ (D (j u)) + M₁ (R (j u))
  rw [show M (j u) = j (prodSmooth g u) from periodicHigherSobolevWeight_on_smooth a g u ha,
    hd, hd, periodicSobolevHnRestrict_on_smooth, prod_rule, map_add]
  rw [show M₀ (k (d u)) = k (prodSmooth g (d u)) from periodicHigherSobolevWeight_on_smooth a₀ g (d u) h₀,
    show M₁ (k u) = k (prodSmooth (d g) u) from periodicHigherSobolevWeight_on_smooth a₁ (d g) u h₁]

/-- The price commutator of a smooth coefficient multiplier is multiplication
by the price derivative of the coefficient at the lower order. -/
theorem periodicHigherSobolevWeight_dx_commutator
    (a : PeriodicDerivativeIndex (s + 1) → Weight) (a₀ a₁ : PeriodicDerivativeIndex s → Weight)
    (g : Smooth)
    (ha : ∀ α, (a α : ℝ × ℝ → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) g.val)
    (h₀ : ∀ α, (a₀ α : ℝ × ℝ → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) g.val)
    (h₁ : ∀ α, (a₁ α : ℝ × ℝ → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) (partialX g.val)) :
    let gx : Smooth := ⟨partialX g.val, smooth_partialX _ g.prop.1,
      periodicXY_partialX _ Lx Ly g.prop.1 g.prop.2⟩
    (periodicSobolevHnDx Lx Ly s).comp (periodicHigherSobolevWeight a g ha) =
      (periodicHigherSobolevWeight a₀ g h₀).comp (periodicSobolevHnDx Lx Ly s) +
        (periodicHigherSobolevWeight a₁ gx h₁).comp (periodicSobolevHnRestrict Lx Ly (Nat.le_succ s)) := by
  apply weight_derivative_commutator (periodicSobolevHnDx Lx Ly s) dxSmooth (periodicSobolevHnDx_on_smooth Lx Ly s)
  intro f u
  apply Subtype.ext
  funext z
  have h := (smooth_slice_derivative_x f.val f.prop.1 z.1 z.2).mul
    (smooth_slice_derivative_x u.val u.prop.1 z.1 z.2)
  exact (smooth_slice_derivative_x _ (f.prop.1.mul u.prop.1) z.1 z.2).unique h |>.trans (add_comm _ _)

/-- The factor commutator of a smooth coefficient multiplier is multiplication
by the factor derivative of the coefficient at the lower order. -/
theorem periodicHigherSobolevWeight_dy_commutator
    (a : PeriodicDerivativeIndex (s + 1) → Weight) (a₀ a₁ : PeriodicDerivativeIndex s → Weight)
    (g : Smooth)
    (ha : ∀ α, (a α : ℝ × ℝ → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) g.val)
    (h₀ : ∀ α, (a₀ α : ℝ × ℝ → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) g.val)
    (h₁ : ∀ α, (a₁ α : ℝ × ℝ → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) (partialY g.val)) :
    let gy : Smooth := ⟨partialY g.val, smooth_partialY _ g.prop.1,
      periodicXY_partialY _ Lx Ly g.prop.1 g.prop.2⟩
    (periodicSobolevHnDy Lx Ly s).comp (periodicHigherSobolevWeight a g ha) =
      (periodicHigherSobolevWeight a₀ g h₀).comp (periodicSobolevHnDy Lx Ly s) +
        (periodicHigherSobolevWeight a₁ gy h₁).comp (periodicSobolevHnRestrict Lx Ly (Nat.le_succ s)) := by
  apply weight_derivative_commutator (periodicSobolevHnDy Lx Ly s) dySmooth (periodicSobolevHnDy_on_smooth Lx Ly s)
  intro f u
  apply Subtype.ext
  funext z
  have h := (smooth_slice_derivative_y f.val f.prop.1 z.1 z.2).mul
    (smooth_slice_derivative_y u.val u.prop.1 z.1 z.2)
  exact (smooth_slice_derivative_y _ (f.prop.1.mul u.prop.1) z.1 z.2).unique h |>.trans (add_comm _ _)

/-- The higher multiplier commutes with removal of higher derivative
coordinates whenever the coefficients represent the same smooth weight. -/
theorem periodicHigherSobolevWeight_commutes_restrict {Lx Ly : ℝ} {r s : ℕ} (h : r ≤ s)
    (g : smoothPeriodicFunctions Lx Ly)
    (a : PeriodicDerivativeIndex s → Weight) (b : PeriodicDerivativeIndex r → Weight)
    (ha : ∀ α, (a α : ℝ × ℝ → ℝ) =ᵐ[(cellMeasure Lx).prod (cellMeasure Ly)]
      mixedPartial (α.val.1.val,α.val.2.val) g.val)
    (hb : ∀ α, (b α : ℝ × ℝ → ℝ) =ᵐ[(cellMeasure Lx).prod (cellMeasure Ly)]
      mixedPartial (α.val.1.val,α.val.2.val) g.val) :
    (periodicSobolevHnRestrict Lx Ly h).comp (periodicHigherSobolevWeight a g ha) =
      (periodicHigherSobolevWeight b g hb).comp (periodicSobolevHnRestrict Lx Ly h) := by
  let R := periodicSobolevHnRestrict Lx Ly h
  let M := periodicHigherSobolevWeight a g ha
  let N := periodicHigherSobolevWeight b g hb
  let F := R.comp M
  let G := N.comp R
  apply ContinuousLinearMap.ext
  intro u
  change F u = G u
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap Lx Ly s).induction_on u
    (isClosed_eq F.continuous G.continuous) fun v => ?_
  change R (M (smoothPeriodicHigherSobolevLinearMap Lx Ly s v)) =
    N (R (smoothPeriodicHigherSobolevLinearMap Lx Ly s v))
  simp only [M, N, R, periodicHigherSobolevWeight_on_smooth, periodicSobolevHnRestrict_on_smooth]

end
end DufetelleMath.MathematicalFinance

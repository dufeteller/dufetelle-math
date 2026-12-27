/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHigherSobolev
import DufetelleMath.MathematicalFinance.TangentMixedFluxCommutators
import DufetelleMath.MathematicalFinance.TangentTorusCurrents

/-! Explicit bounds for the mixed derivative remainders of the two physical currents. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff ENNReal

namespace DufetelleMath.MathematicalFinance

private theorem repeatedPartialX_partialY (f : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (m : ℕ) :
    repeatedPartialX m (partialY f) = partialY (repeatedPartialX m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change partialX (repeatedPartialX m (partialY f)) = partialY (partialX (repeatedPartialX m f))
    rw [ih, smooth_partialX_partialY_commute _ (repeatedPartialX_smooth m f sf)]

/-- The factor derivative commutes with every mixed derivative of a smooth field. -/
theorem mixedPartial_partialY (f : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (m n : ℕ) :
    mixedPartial (m,n) (partialY f) = partialY (mixedPartial (m,n) f) := by
  have move (n : ℕ) : repeatedPartialY n (partialY f) = partialY (repeatedPartialY n f) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change partialY (repeatedPartialY n (partialY f)) = partialY (partialY (repeatedPartialY n f))
      rw [ih]
  change repeatedPartialX m (repeatedPartialY n (partialY f)) = partialY (repeatedPartialX m (repeatedPartialY n f))
  rw [move, repeatedPartialX_partialY _ (repeatedPartialY_smooth n f sf)]

/-- Mixed derivatives distribute over sums of smooth fields. -/
theorem mixedPartial_add_fields (f g : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f)
    (sg : ContDiff ℝ ∞ g) (m n : ℕ) :
    mixedPartial (m,n) (f + g) = mixedPartial (m,n) f + mixedPartial (m,n) g := by
  have addY (n : ℕ) : repeatedPartialY n (f + g) = repeatedPartialY n f + repeatedPartialY n g := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change partialY (repeatedPartialY n (f + g)) = partialY (repeatedPartialY n f) + partialY (repeatedPartialY n g)
      rw [ih]
      exact partialY_test_add _ _ (repeatedPartialY_smooth n f sf) (repeatedPartialY_smooth n g sg)
  have addX (f g : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) (m : ℕ) :
      repeatedPartialX m (f + g) = repeatedPartialX m f + repeatedPartialX m g := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change partialX (repeatedPartialX m (f + g)) = partialX (repeatedPartialX m f) + partialX (repeatedPartialX m g)
      rw [ih]
      exact partialX_test_add _ _ (repeatedPartialX_smooth m f sf) (repeatedPartialX_smooth m g sg)
  change repeatedPartialX m (repeatedPartialY n (f + g)) = repeatedPartialX m (repeatedPartialY n f) +
    repeatedPartialX m (repeatedPartialY n g)
  rw [addY, addX _ _ (repeatedPartialY_smooth n f sf) (repeatedPartialY_smooth n g sg)]

/-- The factor remainder after subtraction of the leading mixed derivative
is the commutator of its diffusion multiplier plus the differentiated drift term. -/
theorem mixedPartial_tangentFactorCurrent_remainder (d : TorusLSVData)
    (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (m n : ℕ) :
    let a := fun z : ℝ × ℝ => d.eta z.2 ^ 2 / 2
    let b := tangentFactorRemainderMultiplier d
    mixedPartial (m,n) (tangentFactorCurrent d u) - tangentPrincipalFactorCurrent d (mixedPartial (m,n) u) =
      (mixedPartial (m,n) (a * partialY u) - a * mixedPartial (m,n) (partialY u)) +
      mixedPartial (m,n) (b * u) := by
  intro a b
  let E := fun z : ℝ × ℝ => d.eta z.2 ^ 2
  have sE : ContDiff ℝ ∞ E := (d.seta.comp contDiff_snd).pow 2
  have sa : ContDiff ℝ ∞ a := sE.div_const 2
  have sb : ContDiff ℝ ∞ b := ((smooth_partialY E sE).div_const 2).sub (d.sb.comp contDiff_snd)
  have hcurr : tangentFactorCurrent d u = a * partialY u + b * u := by
    funext ⟨x,y⟩
    exact tangent_vertical_current_decomposition E (liftY d.b) u (sE.of_le (by simp))
      (su.of_le (by simp)) x y
  have ep : tangentPrincipalFactorCurrent d (mixedPartial (m,n) u) = a * partialY (mixedPartial (m,n) u) := rfl
  have sadd : ContDiff ℝ ∞ (a * partialY u) := sa.mul (smooth_partialY _ su)
  have sbdd : ContDiff ℝ ∞ (b * u) := sb.mul su
  rw [hcurr, ep, mixedPartial_add_fields _ _ sadd sbdd, mixedPartial_partialY u su m n]
  abel

/-- The non-leading indices in the mixed Leibniz rule, with an arbitrary
family of bounds for the differentiated input. -/
def mixedFluxLeibnizRemainder (m n : ℕ) (A U : ℕ → ℕ → ℝ) : ℝ :=
  let term (j i : ℕ) := ((m.choose i : ℝ) * (n.choose j : ℝ)) * (A i j * U (m - i) (n - j))
  (∑ i ∈ Finset.range m, term 0 (i + 1)) +
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range (m + 1), term (j + 1) i

/-- The order-`(m,n)` product estimate adds the leading term to the
nonzero coefficient indices of the mixed Leibniz rule. -/
theorem lpNorm_mixedPartial_mul_le (a u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (su : ContDiff ℝ ∞ u) (m n : ℕ) (A : ℕ → ℕ → ℝ)
    (ha : ∀ i ≤ m, ∀ j ≤ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |mixedPartial (i,j) a z| ≤ A i j) :
    let μ := rectangleMeasure 1 1
    let U (i j : ℕ) := lpNorm (mixedPartial (i,j) u) 2 μ
    lpNorm (mixedPartial (m,n) (a * u)) 2 μ ≤ mixedFluxLeibnizRemainder m n A U + A 0 0 * U m n := by
  intro μ U
  let Du := mixedPartial (m,n) u
  let D := mixedPartial (m,n) (a * u)
  have su' : ContDiff ℝ ∞ Du := mixedPartial_smooth _ _ su
  have sprod : ContDiff ℝ ∞ (a * u) := sa.mul su
  have sD : ContDiff ℝ ∞ D := mixedPartial_smooth _ _ sprod
  have a0 : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |a z| ≤ A 0 0 := ha 0 (Nat.zero_le m) 0 (Nat.zero_le n)
  have a0' : 0 ≤ A 0 0 := (abs_nonneg _).trans (a0 (0,0)
    ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩)
  change lpNorm D 2 μ ≤ _
  have e : D = (D - a * Du) + a * Du := by abel
  calc
    lpNorm D 2 μ = lpNorm ((D - a * Du) + a * Du) 2 μ := congrArg (lpNorm · 2 μ) e
    _ ≤ lpNorm (D - a * Du) 2 μ + lpNorm (a * Du) 2 μ :=
      lpNorm_add_le (rectangle_continuous_memLp_two 1 1 _ (sD.continuous.sub (sa.continuous.mul su'.continuous)))
        (by norm_num)
    _ ≤ _ := add_le_add (lpNorm_mixedPartial_mul_commutator_le a u sa su m n A ha)
      (tangent_multiplier_norm_rectangle_le 1 1 a Du (A 0 0) sa.continuous su'.continuous a0' a0)

/-- Explicit `L²` bound for the differentiated factor current after
subtraction of the principal current. The drift budget includes its
undifferentiated multiplier term. -/
theorem lpNorm_tangentFactorCurrent_remainder_le (d : TorusLSVData)
    (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (m n : ℕ) (A B : ℕ → ℕ → ℝ)
    (ha : ∀ i ≤ m, ∀ j ≤ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |mixedPartial (i,j) (fun w : ℝ × ℝ => d.eta w.2 ^ 2 / 2) z| ≤ A i j)
    (hb : ∀ i ≤ m, ∀ j ≤ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |mixedPartial (i,j) (tangentFactorRemainderMultiplier d) z| ≤ B i j) :
    let μ := rectangleMeasure 1 1
    let U (i j : ℕ) := lpNorm (mixedPartial (i,j) u) 2 μ
    let Uy (i j : ℕ) := lpNorm (mixedPartial (i,j) (partialY u)) 2 μ
    lpNorm (mixedPartial (m,n) (tangentFactorCurrent d u) -
      tangentPrincipalFactorCurrent d (mixedPartial (m,n) u)) 2 μ ≤
      mixedFluxLeibnizRemainder m n A Uy + (mixedFluxLeibnizRemainder m n B U + B 0 0 * U m n) := by
  intro μ U Uy
  let a := fun z : ℝ × ℝ => d.eta z.2 ^ 2 / 2
  let b := tangentFactorRemainderMultiplier d
  let v := partialY u
  let E := fun z : ℝ × ℝ => d.eta z.2 ^ 2
  have sE : ContDiff ℝ ∞ E := (d.seta.comp contDiff_snd).pow 2
  have sa : ContDiff ℝ ∞ a := sE.div_const 2
  have sb : ContDiff ℝ ∞ b := ((smooth_partialY E sE).div_const 2).sub (d.sb.comp contDiff_snd)
  have sv : ContDiff ℝ ∞ v := smooth_partialY _ su
  have svp : ContDiff ℝ ∞ (a * v) := sa.mul sv
  have hC : ContDiff ℝ ∞ (mixedPartial (m,n) (a * v) - a * mixedPartial (m,n) v) :=
    (mixedPartial_smooth _ _ svp).sub (sa.mul (mixedPartial_smooth _ _ sv))
  rw [mixedPartial_tangentFactorCurrent_remainder d u su m n]
  exact (lpNorm_add_le (rectangle_continuous_memLp_two 1 1 _ hC.continuous) (by norm_num)).trans
    (add_le_add (lpNorm_mixedPartial_mul_commutator_le a v sa sv m n A ha)
      (lpNorm_mixedPartial_mul_le b u sb su m n B hb))

private theorem mixedPartial_sub_fields (f g : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f)
    (sg : ContDiff ℝ ∞ g) (m n : ℕ) :
    mixedPartial (m,n) (f - g) = mixedPartial (m,n) f - mixedPartial (m,n) g := by
  have h := mixedPartial_add_fields (f - g) g (sf.sub sg) sg m n
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

/-- The price derivative commutes with every mixed derivative of a smooth field. -/
theorem mixedPartial_partialX (f : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (m n : ℕ) :
    mixedPartial (m,n) (partialX f) = partialX (mixedPartial (m,n) f) := by
  have moveY (n : ℕ) : repeatedPartialY n (partialX f) = partialX (repeatedPartialY n f) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change partialY (repeatedPartialY n (partialX f)) = partialX (partialY (repeatedPartialY n f))
      rw [ih, smooth_partialX_partialY_commute _ (repeatedPartialY_smooth n f sf)]
  have moveX (f : ℝ × ℝ → ℝ) (m : ℕ) :
      repeatedPartialX m (partialX f) = partialX (repeatedPartialX m f) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change partialX (repeatedPartialX m (partialX f)) = partialX (partialX (repeatedPartialX m f))
      rw [ih]
  change repeatedPartialX m (repeatedPartialY n (partialX f)) = partialX (repeatedPartialX m (repeatedPartialY n f))
  rw [moveY, moveX]

private theorem smooth_tangentFibreOperator (L : ℝ) (a b u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (tangentFibreOperator L a b u) :=
  sa.mul ((smooth_marginal L _ (sb.mul su)).comp contDiff_fst)

/-- The non-principal mixed derivative of the price current consists of
three commutators on differentiated inputs and three differentiated
terms acting on the original input. -/
theorem mixedPartial_tangentPriceCurrent_remainder (d : TorusLSVData) (hy : d.Ly = 1)
    (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (m n : ℕ) :
    let a := fun z : ℝ × ℝ => d.aw z / 2
    let C := tangentMixedMultiplier d
    let P := fun z : ℝ × ℝ => d.P z / 2
    let k := tangentMomentKernel d.Ly d.p d.V
    let A := tangentPriceRemainderMultiplier d
    let Q := tangentPriceRemainderMeanMultiplier d
    let M := mixedPartial (m,n)
    let K := tangentFibreOperator 1
    let localX := M (a * partialX u) - a * M (partialX u)
    let localY := M (C * partialY u) - C * M (partialY u)
    let fibre := M (K P k (partialX u)) - K P k (M (partialX u))
    M (tangentPriceCurrent d u) - tangentPrincipalPriceCurrent d (M u) =
      localX + localY - fibre + M (A * u) - M (K Q k u) - M (K P (partialX k) u) := by
  intro a C P k A Q M K localX localY fibre
  have sa : ContDiff ℝ ∞ a := d.smooth_aw.div_const 2
  have sC : ContDiff ℝ ∞ C :=
    (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
  have sP : ContDiff ℝ ∞ P := (d.smooth_aw.mul d.sp).div_const 2
  have sk : ContDiff ℝ ∞ k := (d.smooth_w.sub contDiff_const).div
    (d.smooth_q.comp contDiff_fst) fun z => (d.q_pos z.1).ne'
  have sA : ContDiff ℝ ∞ A :=
    (((smooth_partialX _ d.smooth_aw).add d.smooth_aw).div_const 2).add (smooth_partialY C sC)
  have sQ : ContDiff ℝ ∞ Q :=
    (((smooth_partialX _ (d.smooth_aw.mul d.sp)).add (d.smooth_aw.mul d.sp)).add
      (smooth_partialY _ (sC.mul d.sp))).div_const 2
  have hcurr : tangentPriceCurrent d u = a * partialX u + C * partialY u - K P k (partialX u) + A * u -
      K Q k u - K P (partialX k) u := by
    funext ⟨x,y⟩
    have he := tangent_horizontal_current_decomposition d.Ly d.aw C d.p k u
      (d.smooth_aw.of_le (by simp)) (sC.of_le (by simp)) (d.sp.of_le (by simp))
      (sk.of_le (by simp)) (su.of_le (by simp)) x y
    change tangentPriceCurrent d u (x,y) = _ at he
    rw [he]
    dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, a, P, A, Q, K, tangentFibreOperator,
      tangentMomentDirection, tangentPriceRemainderMultiplier, tangentPriceRemainderMeanMultiplier]
    rw [hy]
    dsimp only [C, TorusLSVData.P]
    rw [show partialX d.P (x,y) = partialX (fun w => d.aw w * d.p w) (x,y) from rfl]
    ring
  have ep : tangentPrincipalPriceCurrent d (M u) =
      a * partialX (M u) + C * partialY (M u) - K P k (partialX (M u)) := by
    funext z
    simp only [tangentPrincipalPriceCurrent, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, a, C, K, P, k,
      tangentFibreOperator, TorusLSVData.P, hy]
    ring
  have sx : ContDiff ℝ ∞ (partialX u) := smooth_partialX u su
  have sy : ContDiff ℝ ∞ (partialY u) := smooth_partialY u su
  have p1 : ContDiff ℝ ∞ (a * partialX u) := sa.mul sx
  have p2 : ContDiff ℝ ∞ (C * partialY u) := sC.mul sy
  have p3 : ContDiff ℝ ∞ (K P k (partialX u)) := smooth_tangentFibreOperator 1 P k _ sP sk sx
  have p4 : ContDiff ℝ ∞ (A * u) := sA.mul su
  have p5 : ContDiff ℝ ∞ (K Q k u) := smooth_tangentFibreOperator 1 Q k u sQ sk su
  have p6 : ContDiff ℝ ∞ (K P (partialX k) u) :=
    smooth_tangentFibreOperator 1 P _ u sP (smooth_partialX k sk) su
  have p12 : ContDiff ℝ ∞ (a * partialX u + C * partialY u) := p1.add p2
  have p123 : ContDiff ℝ ∞ (a * partialX u + C * partialY u - K P k (partialX u)) := p12.sub p3
  have p1234 : ContDiff ℝ ∞ (a * partialX u + C * partialY u - K P k (partialX u) + A * u) := p123.add p4
  have p12345 : ContDiff ℝ ∞ (a * partialX u + C * partialY u - K P k (partialX u) + A * u - K Q k u) := p1234.sub p5
  dsimp only [localX, localY, fibre, M]
  dsimp only [M] at ep
  rw [hcurr, ep, mixedPartial_sub_fields _ _ p12345 p6, mixedPartial_sub_fields _ _ p1234 p5,
    mixedPartial_add_fields _ _ p123 p4, mixedPartial_sub_fields _ _ p12 p3,
    mixedPartial_add_fields _ _ p1 p2, ← mixedPartial_partialX u su m n, ← mixedPartial_partialY u su m n]
  abel

private def fibrePriceLeibnizRemainder (m : ℕ) (A B U : ℕ → ℝ) : ℝ :=
  let term (j k : ℕ) := (m.choose j : ℝ) * ((m - j).choose k : ℝ) * (A j * B k * U (m - j - k))
  (∑ k ∈ Finset.range m, term 0 (k + 1)) +
    ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (m - (j + 1) + 1), term (j + 1) k

private def fibreFluxCommutatorBound (m n : ℕ) (A B : ℕ → ℕ → ℝ) (U : ℕ → ℝ) : ℝ :=
  fibrePriceLeibnizRemainder m (fun i => A i n) (fun i => B i 0) U +
    (if n = 0 then 0 else (A 0 n * B 0 0 + A 0 0 * B 0 n) * U m)

private def fibreFluxDerivativeBound (m n : ℕ) (A B : ℕ → ℕ → ℝ) (U : ℕ → ℝ) : ℝ :=
  fibrePriceLeibnizRemainder m (fun i => A i n) (fun i => B i 0) U + A 0 n * B 0 0 * U m

private abbrev unitRectangle := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
private noncomputable abbrev μ := rectangleMeasure 1 1

private theorem lpNorm_mixedPartial_fibre_le (a b u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u) (m n : ℕ)
    (A B : ℕ → ℕ → ℝ)
    (ha : ∀ i ≤ m, ∀ j ≤ n, ∀ z ∈ unitRectangle, |mixedPartial (i,j) a z| ≤ A i j)
    (hb : ∀ i ≤ m, ∀ j ≤ n, ∀ z ∈ unitRectangle, |mixedPartial (i,j) b z| ≤ B i j) :
    lpNorm (mixedPartial (m,n) (tangentFibreOperator 1 a b u)) 2 μ ≤
      fibreFluxDerivativeBound m n A B (fun i => lpNorm (repeatedPartialX i u) 2 μ) := by
  let an := repeatedPartialY n a
  let um := repeatedPartialX m u
  let D := repeatedPartialX m (tangentFibreOperator 1 an b u)
  let K := tangentFibreOperator 1 an b um
  have san : ContDiff ℝ ∞ an := repeatedPartialY_smooth n a sa
  have sum : ContDiff ℝ ∞ um := repeatedPartialX_smooth m u su
  have sD : ContDiff ℝ ∞ D := repeatedPartialX_smooth m _ (smooth_tangentFibreOperator 1 an b u san sb su)
  have sK : ContDiff ℝ ∞ K := smooth_tangentFibreOperator 1 an b um san sb sum
  have e : mixedPartial (m,n) (tangentFibreOperator 1 a b u) = D :=
    congrArg (repeatedPartialX m) (repeatedPartialY_tangentFibreOperator 1 a b u sa sb su n)
  have eD : D = (D - K) + K := by abel
  calc
    _ = lpNorm ((D - K) + K) 2 μ := congrArg (lpNorm · 2 μ) (e.trans eD)
    _ ≤ lpNorm (D - K) 2 μ + lpNorm K 2 μ :=
      lpNorm_add_le (rectangle_continuous_memLp_two 1 1 _ (sD.continuous.sub sK.continuous)) (by norm_num)
    _ ≤ _ := add_le_add
      (lpNorm_tangentFibreOperator_priceCommutator_le an b u san sb su m
        (fun i => A i n) (fun i => B i 0) (fun i hi => ha i hi n le_rfl) (fun i hi => hb i hi 0 (Nat.zero_le n)))
      (lpNorm_tangentFibreOperator_le an b um (A 0 n) (B 0 0) san.continuous sb.continuous sum.continuous
        (ha 0 (Nat.zero_le m) n le_rfl) (hb 0 (Nat.zero_le m) 0 (Nat.zero_le n)))

private theorem tangentCurrentCoefficientVector_smooth (d : TorusLSVData) (i : Fin 9) :
    ContDiff ℝ ∞ (fun z => tangentCurrentCoefficientVector d z i) := by
  let k := tangentMomentKernel d.Ly d.p d.V
  let C := tangentMixedMultiplier d
  let E := fun z : ℝ × ℝ => d.eta z.2 ^ 2
  have sk : ContDiff ℝ ∞ k := (d.smooth_w.sub contDiff_const).div
    (d.smooth_q.comp contDiff_fst) fun z => (d.q_pos z.1).ne'
  have sC : ContDiff ℝ ∞ C :=
    (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
  have sE : ContDiff ℝ ∞ E := (d.seta.comp contDiff_snd).pow 2
  fin_cases i
  · exact d.smooth_aw.div_const 2
  · exact sC
  · exact d.smooth_P.div_const 2
  · exact sk
  · exact smooth_partialX k sk
  · exact (((smooth_partialX _ d.smooth_aw).add d.smooth_aw).div_const 2).add (smooth_partialY C sC)
  · exact (((smooth_partialX _ d.smooth_P).add d.smooth_P).add (smooth_partialY _ (sC.mul d.sp))).div_const 2
  · exact sE.div_const 2
  · exact ((smooth_partialY E sE).div_const 2).sub (d.sb.comp contDiff_snd)

/-- The sum of the six explicit coefficient budgets for the remainder of
a mixed derivative of the price current. The coefficient indices follow
`tangentCurrentCoefficientVector`. -/
noncomputable def tangentPhysicalPriceRemainderBound (m n : ℕ) (B : Fin 9 → ℕ → ℕ → ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  let U (v : ℝ × ℝ → ℝ) (i j : ℕ) := lpNorm (mixedPartial (i,j) v) 2 μ
  let V (v : ℝ × ℝ → ℝ) (i : ℕ) := lpNorm (repeatedPartialX i v) 2 μ
  mixedFluxLeibnizRemainder m n (B 0) (U (partialX u)) +
    mixedFluxLeibnizRemainder m n (B 1) (U (partialY u)) +
    fibreFluxCommutatorBound m n (B 2) (B 3) (V (partialX u)) +
    (mixedFluxLeibnizRemainder m n (B 5) (U u) + B 5 0 0 * U u m n) +
    fibreFluxDerivativeBound m n (B 6) (B 3) (V u) +
    fibreFluxDerivativeBound m n (B 2) (B 4) (V u)

private theorem lpNorm_priceTerms_le (A C P F Q R : ℝ × ℝ → ℝ)
    (hA : MemLp A 2 μ) (hC : MemLp C 2 μ) (hP : MemLp P 2 μ) (hF : MemLp F 2 μ) (hQ : MemLp Q 2 μ) :
    lpNorm (A + C - P + F - Q - R) 2 μ ≤
      lpNorm A 2 μ + lpNorm C 2 μ + lpNorm P 2 μ + lpNorm F 2 μ + lpNorm Q 2 μ + lpNorm R 2 μ := by
  have p : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have mAC := hA.add hC
  have mACP := mAC.sub hP
  have mACPF := mACP.add hF
  have mACPFQ := mACPF.sub hQ
  have h₁ := lpNorm_sub_le mACPFQ (g := R) p
  have h₂ := lpNorm_sub_le mACPF (g := Q) p
  have h₃ := lpNorm_add_le mACP (g := F) p
  have h₄ := lpNorm_sub_le mAC (g := P) p
  have h₅ := lpNorm_add_le hA (g := C) p
  linarith only [h₁,h₂,h₃,h₄,h₅]

set_option maxHeartbeats 1400000 in
/-- The differentiated price current remainder is controlled by jets of its
local and separated fibre coefficients, on the unit torus. -/
theorem lpNorm_tangentPriceCurrent_remainder_le (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u 1 1)
    (m n : ℕ) (B : Fin 9 → ℕ → ℕ → ℝ)
    (hB : ∀ k i, i ≤ m → ∀ j, j ≤ n → ∀ z ∈ unitRectangle,
      |mixedPartial (i,j) (fun w => tangentCurrentCoefficientVector d w k) z| ≤ B k i j) :
    lpNorm (mixedPartial (m,n) (tangentPriceCurrent d u) -
      tangentPrincipalPriceCurrent d (mixedPartial (m,n) u)) 2 μ ≤ tangentPhysicalPriceRemainderBound m n B u := by
  let c (i : Fin 9) := fun z => tangentCurrentCoefficientVector d z i
  let M := mixedPartial (m,n)
  let K := tangentFibreOperator 1
  let ux := partialX u
  let uy := partialY u
  let A := M (c 0 * ux) - c 0 * M ux
  let C := M (c 1 * uy) - c 1 * M uy
  let P := M (K (c 2) (c 3) ux) - K (c 2) (c 3) (M ux)
  let F := M (c 5 * u)
  let Q := M (K (c 6) (c 3) u)
  let R := M (K (c 2) (c 4) u)
  have e : M (tangentPriceCurrent d u) - tangentPrincipalPriceCurrent d (M u) = A + C - P + F - Q - R :=
    mixedPartial_tangentPriceCurrent_remainder d hy u su m n
  have sc (i : Fin 9) : ContDiff ℝ ∞ (c i) := tangentCurrentCoefficientVector_smooth d i
  have sx : ContDiff ℝ ∞ ux := smooth_partialX u su
  have sy : ContDiff ℝ ∞ uy := smooth_partialY u su
  have pk : PeriodicXY (c 3) 1 1 := by
    have h : PeriodicXY (c 3) d.Lx d.Ly :=
      (d.per_w.map (· - 1)).div (periodic_liftX _ _ _ d.per_q)
    rwa [hx,hy] at h
  have px : PeriodicXY ux 1 1 := periodicXY_partialX u 1 1 su pu
  have sA : ContDiff ℝ ∞ A :=
    (mixedPartial_smooth _ _ ((sc 0).mul sx)).sub ((sc 0).mul (mixedPartial_smooth _ _ sx))
  have sC : ContDiff ℝ ∞ C :=
    (mixedPartial_smooth _ _ ((sc 1).mul sy)).sub ((sc 1).mul (mixedPartial_smooth _ _ sy))
  have sP : ContDiff ℝ ∞ P :=
    (mixedPartial_smooth _ _ (smooth_tangentFibreOperator 1 _ _ ux (sc 2) (sc 3) sx)).sub
      (smooth_tangentFibreOperator 1 _ _ (M ux) (sc 2) (sc 3) (mixedPartial_smooth _ _ sx))
  have sF : ContDiff ℝ ∞ F := mixedPartial_smooth _ _ ((sc 5).mul su)
  have sQ : ContDiff ℝ ∞ Q := mixedPartial_smooth _ _ (smooth_tangentFibreOperator 1 _ _ u (sc 6) (sc 3) su)
  have mp (v : ℝ × ℝ → ℝ) (sv : ContDiff ℝ ∞ v) : MemLp v 2 μ :=
    rectangle_continuous_memLp_two 1 1 _ sv.continuous
  let U (v : ℝ × ℝ → ℝ) (i j : ℕ) := lpNorm (mixedPartial (i,j) v) 2 μ
  let V (v : ℝ × ℝ → ℝ) (i : ℕ) := lpNorm (repeatedPartialX i v) 2 μ
  have hA : lpNorm A 2 μ ≤ mixedFluxLeibnizRemainder m n (B 0) (U ux) :=
    lpNorm_mixedPartial_mul_commutator_le (c 0) ux (sc 0) sx m n (B 0) (hB 0)
  have hC : lpNorm C 2 μ ≤ mixedFluxLeibnizRemainder m n (B 1) (U uy) :=
    lpNorm_mixedPartial_mul_commutator_le (c 1) uy (sc 1) sy m n (B 1) (hB 1)
  have hP : lpNorm P 2 μ ≤ fibreFluxCommutatorBound m n (B 2) (B 3) (V ux) :=
    lpNorm_tangentFibreOperator_mixedCommutator_le (c 2) (c 3) ux (sc 2) (sc 3) sx pk px
      m n (fun i => B 2 i n) (fun i => B 3 i 0) (B 2 0 0) (B 3 0 n)
      (fun i hi => hB 2 i hi n le_rfl) (fun i hi => hB 3 i hi 0 (Nat.zero_le n))
      (hB 2 0 (Nat.zero_le m) 0 (Nat.zero_le n)) (hB 3 0 (Nat.zero_le m) n le_rfl)
  have hF : lpNorm F 2 μ ≤ mixedFluxLeibnizRemainder m n (B 5) (U u) + B 5 0 0 * U u m n :=
    lpNorm_mixedPartial_mul_le (c 5) u (sc 5) su m n (B 5) (hB 5)
  have hQ : lpNorm Q 2 μ ≤ fibreFluxDerivativeBound m n (B 6) (B 3) (V u) :=
    lpNorm_mixedPartial_fibre_le (c 6) (c 3) u (sc 6) (sc 3) su m n (B 6) (B 3) (hB 6) (hB 3)
  have hR : lpNorm R 2 μ ≤ fibreFluxDerivativeBound m n (B 2) (B 4) (V u) :=
    lpNorm_mixedPartial_fibre_le (c 2) (c 4) u (sc 2) (sc 4) su m n (B 2) (B 4) (hB 2) (hB 4)
  change lpNorm (M (tangentPriceCurrent d u) - tangentPrincipalPriceCurrent d (M u)) 2 μ ≤ _
  rw [e]
  exact (lpNorm_priceTerms_le A C P F Q R (mp A sA) (mp C sC) (mp P sP) (mp F sF) (mp Q sQ)).trans
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hA hC) hP) hF) hQ) hR)

/-- The order bound on a classical mixed derivative gives its coordinate
bound in the corresponding periodic Sobolev graph norm. -/
theorem lpNorm_mixedPartial_le_smoothPeriodicHigherSobolev_norm (s : ℕ)
    (u : smoothPeriodicFunctions 1 1) (i j : ℕ) (h : i + j ≤ s) :
    lpNorm (mixedPartial (i,j) u.val) 2 μ ≤ ‖smoothPeriodicHigherSobolevLinearMap 1 1 s u‖ := by
  let α : PeriodicDerivativeIndex s :=
    ⟨(⟨i, by omega⟩,⟨j, by omega⟩), h⟩
  let U := smoothPeriodicHigherSobolevLinearMap 1 1 s u
  have eqμ : μ = (cellMeasure 1).prod (cellMeasure 1) := by simp [μ, rectangleMeasure, cellMeasure]
  have he : U.val α =ᵐ[(cellMeasure 1).prod (cellMeasure 1)] mixedPartial (i,j) u.val :=
    smoothPeriodicHigherSobolevJet_coe 1 1 s u α
  have normeq : ‖U.val α‖ = lpNorm (mixedPartial (i,j) u.val) 2 μ := by
    rw [eqμ, Lp.norm_def, lpNorm, eLpNorm_congr_ae he]
  rw [← normeq]
  exact norm_le_pi_norm U.val α

/-- The non-leading Leibniz terms only use input derivatives below the
commutator order. A common bound for these derivatives factors out. -/
theorem mixedFluxLeibnizRemainder_le_mul (m n : ℕ) (A U : ℕ → ℕ → ℝ) (N : ℝ)
    (ha : ∀ i ≤ m, ∀ j ≤ n, 0 ≤ A i j)
    (hu : ∀ i ≤ m, ∀ j ≤ n, i + j < m + n → U i j ≤ N) :
    mixedFluxLeibnizRemainder m n A U ≤ mixedFluxLeibnizRemainder m n A (fun _ _ => 1) * N := by
  let w (j i : ℕ) := (m.choose i : ℝ) * (n.choose j : ℝ)
  have w0 (j i : ℕ) : 0 ≤ w j i := by dsimp only [w]; positivity
  have term (j i : ℕ) (hi : i ≤ m) (hj : j ≤ n) (hp : 0 < i + j) :
      w j i * (A i j * U (m - i) (n - j)) ≤ w j i * (A i j * 1) * N := by
    rw [mul_one, mul_assoc (w j i) (A i j) N]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hu (m - i) (Nat.sub_le _ _) (n - j) (Nat.sub_le _ _) (by omega)) (ha i hi j hj)) (w0 j i)
  dsimp only [mixedFluxLeibnizRemainder]
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  refine add_le_add (Finset.sum_le_sum fun i hi => ?_) (Finset.sum_le_sum fun j hj => ?_)
  · exact term 0 (i + 1) (Finset.mem_range.mp hi) (Nat.zero_le n) (by omega)
  · refine Finset.sum_le_sum fun i hi => ?_
    exact term (j + 1) i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (Finset.mem_range.mp hj) (by omega)

private theorem fibrePriceLeibnizRemainder_le_mul (m : ℕ) (A B U : ℕ → ℝ) (N : ℝ)
    (ha : ∀ i ≤ m, 0 ≤ A i) (hb : ∀ j ≤ m, 0 ≤ B j)
    (hu : ∀ i < m, U i ≤ N) :
    fibrePriceLeibnizRemainder m A B U ≤ fibrePriceLeibnizRemainder m A B (fun _ => 1) * N := by
  let w (j k : ℕ) := (m.choose j : ℝ) * ((m-j).choose k : ℝ)
  have w0 (j k : ℕ) : 0 ≤ w j k := by dsimp only [w]; positivity
  have term (j k : ℕ) (hj : j ≤ m) (hk : k ≤ m-j) (hjk : 0 < j+k) :
      w j k * (A j * B k * U (m-j-k)) ≤ w j k * (A j * B k * 1) * N := by
    rw [mul_one, mul_assoc (w j k) (A j * B k) N]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu (m-j-k) (by omega))
      (mul_nonneg (ha j hj) (hb k (hk.trans (Nat.sub_le _ _))))) (w0 j k)
  dsimp only [fibrePriceLeibnizRemainder]
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  refine add_le_add (Finset.sum_le_sum fun k hk => ?_) (Finset.sum_le_sum fun j hj => ?_)
  · exact term 0 (k+1) (Nat.zero_le m) (by simpa using Finset.mem_range.mp hk) (by omega)
  · have hj' := Finset.mem_range.mp hj
    exact Finset.sum_le_sum fun k hk => term (j+1) k hj' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (by omega)

private theorem fibreFluxCommutatorBound_le_mul (m n : ℕ) (A B : ℕ → ℕ → ℝ) (U : ℕ → ℝ) (N : ℝ)
    (ha : ∀ i ≤ m, ∀ j ≤ n, 0 ≤ A i j) (hb : ∀ i ≤ m, ∀ j ≤ n, 0 ≤ B i j)
    (hu : ∀ i < m+n, U i ≤ N) :
    fibreFluxCommutatorBound m n A B U ≤ fibreFluxCommutatorBound m n A B (fun _ => 1) * N := by
  unfold fibreFluxCommutatorBound
  rw [add_mul (fibrePriceLeibnizRemainder m (fun i => A i n) (fun i => B i 0) (fun _ => 1))]
  refine add_le_add (fibrePriceLeibnizRemainder_le_mul m _ _ _ _
    (fun i hi => ha i hi n le_rfl) (fun i hi => hb i hi 0 (Nat.zero_le _)) (fun i hi => hu i (by omega))) ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [ite_eq_right hn, mul_one]
    exact mul_le_mul_of_nonneg_left (hu m (by omega))
      (add_nonneg (mul_nonneg (ha 0 (Nat.zero_le _) n le_rfl) (hb 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
        (mul_nonneg (ha 0 (Nat.zero_le _) 0 (Nat.zero_le _)) (hb 0 (Nat.zero_le _) n le_rfl)))

private theorem fibreFluxDerivativeBound_le_mul (m n : ℕ) (A B : ℕ → ℕ → ℝ) (U : ℕ → ℝ) (N : ℝ)
    (ha : ∀ i ≤ m, ∀ j ≤ n, 0 ≤ A i j) (hb : ∀ i ≤ m, ∀ j ≤ n, 0 ≤ B i j)
    (hu : ∀ i ≤ m, U i ≤ N) :
    fibreFluxDerivativeBound m n A B U ≤ fibreFluxDerivativeBound m n A B (fun _ => 1) * N := by
  unfold fibreFluxDerivativeBound
  rw [add_mul, mul_one]
  exact add_le_add (fibrePriceLeibnizRemainder_le_mul m _ _ _ _
    (fun i hi => ha i hi n le_rfl) (fun i hi => hb i hi 0 (Nat.zero_le _)) (fun i hi => hu i hi.le))
      (mul_le_mul_of_nonneg_left (hu m le_rfl)
        (mul_nonneg (ha 0 (Nat.zero_le _) n le_rfl) (hb 0 (Nat.zero_le _) 0 (Nat.zero_le _))))

private theorem mixedPartial_priceShift (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (i j : ℕ) :
    mixedPartial (i,j) (partialX u) = mixedPartial (i+1,j) u :=
  mixedPartial_partialX u su i j

private theorem mixedPartial_factorShift (u : ℝ × ℝ → ℝ) (i j : ℕ) :
    mixedPartial (i,j) (partialY u) = mixedPartial (i,j+1) u := by
  have move (j : ℕ) : repeatedPartialY j (partialY u) = repeatedPartialY (j+1) u := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg partialY ih
  exact congrArg (repeatedPartialX i) (move j)

/-- The factor remainder constant for a single multiindex. Derivative
norms are represented by one, so only coefficient jet bounds enter. -/
def tangentPhysicalFactorCoefficientBudget (m n : ℕ) (B : Fin 9 → ℕ → ℕ → ℝ) : ℝ :=
  mixedFluxLeibnizRemainder m n (B 7) (fun _ _ => 1) +
    (mixedFluxLeibnizRemainder m n (B 8) (fun _ _ => 1) + B 8 0 0)

/-- The price remainder constant for a single multiindex. Local and
fibre coefficient budgets follow `tangentCurrentCoefficientVector`. -/
def tangentPhysicalPriceCoefficientBudget (m n : ℕ) (B : Fin 9 → ℕ → ℕ → ℝ) : ℝ :=
  mixedFluxLeibnizRemainder m n (B 0) (fun _ _ => 1) +
    mixedFluxLeibnizRemainder m n (B 1) (fun _ _ => 1) +
    fibreFluxCommutatorBound m n (B 2) (B 3) (fun _ => 1) +
    (mixedFluxLeibnizRemainder m n (B 5) (fun _ _ => 1) + B 5 0 0) +
    fibreFluxDerivativeBound m n (B 6) (B 3) (fun _ => 1) +
    fibreFluxDerivativeBound m n (B 2) (B 4) (fun _ => 1)

private theorem nonneg_coefficientJetBound (d : TorusLSVData) (m n : ℕ) (B : Fin 9 → ℕ → ℕ → ℝ)
    (hB : ∀ k i, i ≤ m → ∀ j, j ≤ n → ∀ z ∈ unitRectangle,
      |mixedPartial (i,j) (fun w => tangentCurrentCoefficientVector d w k) z| ≤ B k i j) :
    ∀ k i, i ≤ m → ∀ j, j ≤ n → 0 ≤ B k i j :=
  fun k i hi j hj => (abs_nonneg _).trans (hB k i hi j hj (0,0)
    ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩)

/-- The factor remainder for a multiindex is bounded by the coefficient
budget times the order-`s` Sobolev norm, once the multiindex has order at
most `s`. -/
theorem lpNorm_tangentFactorCurrent_remainder_le_sobolev (d : TorusLSVData) (s m n : ℕ)
    (h : m+n ≤ s) (u : smoothPeriodicFunctions 1 1) (B : Fin 9 → ℕ → ℕ → ℝ)
    (hB : ∀ k i, i ≤ m → ∀ j, j ≤ n → ∀ z ∈ unitRectangle,
      |mixedPartial (i,j) (fun w => tangentCurrentCoefficientVector d w k) z| ≤ B k i j) :
    lpNorm (mixedPartial (m,n) (tangentFactorCurrent d u.val) -
      tangentPrincipalFactorCurrent d (mixedPartial (m,n) u.val)) 2 μ ≤
      tangentPhysicalFactorCoefficientBudget m n B * ‖smoothPeriodicHigherSobolevLinearMap 1 1 s u‖ := by
  let N := ‖smoothPeriodicHigherSobolevLinearMap 1 1 s u‖
  let U (i j : ℕ) := lpNorm (mixedPartial (i,j) u.val) 2 μ
  let Uy (i j : ℕ) := lpNorm (mixedPartial (i,j) (partialY u.val)) 2 μ
  have uBound (i j : ℕ) (hi : i+j ≤ s) : U i j ≤ N := lpNorm_mixedPartial_le_smoothPeriodicHigherSobolev_norm s u i j hi
  have hy i j (hc : i+j < m+n) : Uy i j ≤ N := by
    dsimp only [Uy]
    rw [mixedPartial_factorShift]
    exact uBound i (j+1) (by omega)
  have h0 := nonneg_coefficientJetBound d m n B hB
  have bound := lpNorm_tangentFactorCurrent_remainder_le d u.val u.prop.1 m n (B 7) (B 8) (hB 7) (hB 8)
  refine bound.trans ?_
  change _ ≤ tangentPhysicalFactorCoefficientBudget m n B * N
  unfold tangentPhysicalFactorCoefficientBudget
  simp only [add_mul]
  exact add_le_add (mixedFluxLeibnizRemainder_le_mul m n _ Uy N (h0 7) (fun i _ j _ => hy i j))
    (add_le_add (mixedFluxLeibnizRemainder_le_mul m n _ U N (h0 8) (fun i _ j _ hij => uBound i j (by omega)))
      (mul_le_mul_of_nonneg_left (uBound m n h) (h0 8 0 (Nat.zero_le _) 0 (Nat.zero_le _))))

set_option maxHeartbeats 1300000 in
/-- The price remainder for a multiindex is bounded by the coefficient
budget times the order-`s` Sobolev norm, once the multiindex has order at
most `s`. -/
theorem lpNorm_tangentPriceCurrent_remainder_le_sobolev (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (s m n : ℕ) (h : m+n ≤ s) (u : smoothPeriodicFunctions 1 1) (B : Fin 9 → ℕ → ℕ → ℝ)
    (hB : ∀ k i, i ≤ m → ∀ j, j ≤ n → ∀ z ∈ unitRectangle,
      |mixedPartial (i,j) (fun w => tangentCurrentCoefficientVector d w k) z| ≤ B k i j) :
    lpNorm (mixedPartial (m,n) (tangentPriceCurrent d u.val) -
      tangentPrincipalPriceCurrent d (mixedPartial (m,n) u.val)) 2 μ ≤
      tangentPhysicalPriceCoefficientBudget m n B * ‖smoothPeriodicHigherSobolevLinearMap 1 1 s u‖ := by
  let N := ‖smoothPeriodicHigherSobolevLinearMap 1 1 s u‖
  let U (v : ℝ × ℝ → ℝ) (i j : ℕ) := lpNorm (mixedPartial (i,j) v) 2 μ
  let V (v : ℝ × ℝ → ℝ) (i : ℕ) := lpNorm (repeatedPartialX i v) 2 μ
  have uBound (i j : ℕ) (hi : i+j ≤ s) : U u.val i j ≤ N := lpNorm_mixedPartial_le_smoothPeriodicHigherSobolev_norm s u i j hi
  have hx' i j (hc : i+j < m+n) : U (partialX u.val) i j ≤ N := by
    dsimp only [U]
    rw [mixedPartial_priceShift u.val u.prop.1]
    exact uBound (i+1) j (by omega)
  have hy' i j (hc : i+j < m+n) : U (partialY u.val) i j ≤ N := by
    dsimp only [U]
    rw [mixedPartial_factorShift]
    exact uBound i (j+1) (by omega)
  have hix i (hi : i < m+n) : V (partialX u.val) i ≤ N := hx' i 0 (by omega)
  have hu i (hi : i ≤ m) : V u.val i ≤ N := uBound i 0 (by omega)
  have h0 := nonneg_coefficientJetBound d m n B hB
  refine (lpNorm_tangentPriceCurrent_remainder_le d hx hy u.val u.prop.1 u.prop.2 m n B hB).trans ?_
  change tangentPhysicalPriceRemainderBound m n B u.val ≤ tangentPhysicalPriceCoefficientBudget m n B * N
  unfold tangentPhysicalPriceRemainderBound tangentPhysicalPriceCoefficientBudget
  simp only [add_mul]
  have hA := mixedFluxLeibnizRemainder_le_mul m n _ (U (partialX u.val)) N (h0 0) (fun i _ j _ => hx' i j)
  have hC := mixedFluxLeibnizRemainder_le_mul m n _ (U (partialY u.val)) N (h0 1) (fun i _ j _ => hy' i j)
  have hP := fibreFluxCommutatorBound_le_mul m n _ _ _ N (h0 2) (h0 3) hix
  have hF := add_le_add (mixedFluxLeibnizRemainder_le_mul m n _ (U u.val) N (h0 5)
      (fun i _ j _ hij => uBound i j (by omega)))
    (mul_le_mul_of_nonneg_left (uBound m n h) (h0 5 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
  have hQ := fibreFluxDerivativeBound_le_mul m n _ _ _ N (h0 6) (h0 3) hu
  have hR := fibreFluxDerivativeBound_le_mul m n _ _ _ N (h0 2) (h0 4) hu
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hA hC) hP) hF) hQ) hR

/-- The order-`s` remainder constant `R_s` in Appendix A. The sum
includes the two current remainders for every mixed spatial derivative. -/
def tangentPhysicalFluxRemainderBudget (s : ℕ) (B : Fin 9 → ℕ → ℕ → ℝ) : ℝ :=
  ∑ α : PeriodicDerivativeIndex s,
    (tangentPhysicalPriceCoefficientBudget α.val.1.val α.val.2.val B +
      tangentPhysicalFactorCoefficientBudget α.val.1.val α.val.2.val B)

set_option maxHeartbeats 1300000 in
/-- The sum of the actual mixed current remainders is controlled by one
explicit coefficient constant times the order-`s` periodic Sobolev norm. -/
theorem lpNorm_tangentPhysicalFlux_remainders_sum_le (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (s : ℕ) (u : smoothPeriodicFunctions 1 1) (B : Fin 9 → ℕ → ℕ → ℝ)
    (hB : ∀ k i j, i+j ≤ s → ∀ z ∈ unitRectangle,
      |mixedPartial (i,j) (fun w => tangentCurrentCoefficientVector d w k) z| ≤ B k i j) :
    let M (α : PeriodicDerivativeIndex s) := mixedPartial (α.val.1.val,α.val.2.val)
    (∑ α : PeriodicDerivativeIndex s,
      (lpNorm (M α (tangentPriceCurrent d u.val) - tangentPrincipalPriceCurrent d (M α u.val)) 2 μ +
        lpNorm (M α (tangentFactorCurrent d u.val) - tangentPrincipalFactorCurrent d (M α u.val)) 2 μ)) ≤
      tangentPhysicalFluxRemainderBudget s B * ‖smoothPeriodicHigherSobolevLinearMap 1 1 s u‖ := by
  intro M
  unfold tangentPhysicalFluxRemainderBudget
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  let i := α.val.1.val
  let j := α.val.2.val
  have hij : i+j ≤ s := α.prop
  have hα k r (hr : r ≤ i) t (ht : t ≤ j) := hB k r t ((Nat.add_le_add hr ht).trans hij)
  rw [add_mul]
  exact add_le_add (lpNorm_tangentPriceCurrent_remainder_le_sobolev d hx hy s i j hij u B hα)
    (lpNorm_tangentFactorCurrent_remainder_le_sobolev d s i j hij u B hα)

end DufetelleMath.MathematicalFinance

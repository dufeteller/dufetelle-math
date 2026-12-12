import DufetelleMath.MathematicalFinance.TangentMixedFluxCommutators
import DufetelleMath.MathematicalFinance.TangentTorusCurrents

/-! Decomposition of the mixed derivative of the physical factor current. -/

open MeasureTheory Set LSV
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

private theorem repeatedPartialX_partialY (f : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (m : ℕ) :
    repeatedPartialX m (partialY f) = partialY (repeatedPartialX m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change partialX (repeatedPartialX m (partialY f)) = partialY (partialX (repeatedPartialX m f))
    rw [ih, smooth_partialX_partialY_commute _ (repeatedPartialX_smooth m f sf)]

private theorem mixedPartial_partialY (f : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (m n : ℕ) :
    mixedPartial (m,n) (partialY f) = partialY (mixedPartial (m,n) f) := by
  have move (n : ℕ) : repeatedPartialY n (partialY f) = partialY (repeatedPartialY n f) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change partialY (repeatedPartialY n (partialY f)) = partialY (partialY (repeatedPartialY n f))
      rw [ih]
  change repeatedPartialX m (repeatedPartialY n (partialY f)) = partialY (repeatedPartialX m (repeatedPartialY n f))
  rw [move, repeatedPartialX_partialY _ (repeatedPartialY_smooth n f sf)]

private theorem mixedPartial_add_fields (f g : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f)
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

private theorem lpNorm_mixedPartial_mul_le (a u : ℝ × ℝ → ℝ)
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

end DufetelleMath.MathematicalFinance

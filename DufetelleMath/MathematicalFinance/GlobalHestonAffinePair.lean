import DufetelleMath.MathematicalFinance.GlobalHestonRiccati
import DufetelleMath.MathematicalFinance.HestonAffineCharacteristicStopped

/-! Global affine Heston coefficients with a uniformly bounded backward test. -/

open Complex MeasureTheory Set
open scoped Interval

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace DufetelleMath.MathematicalFinance

/-- The Riccati coefficient and its immigration integral exist on the
whole nonnegative real time axis. Their affine exponential has modulus
at most one for every nonnegative factor state. -/
theorem exists_global_hestonAffinePair {κ θ ξ ρ a u : ℝ} (hκ : 0 ≤ κ) (hθ : 0 ≤ θ)
    (hρ : |ρ| ≤ 1) (z₀ : ℂ) (h₀ : z₀.re ≤ 0) :
    ∃ A B : ℝ → ℂ, A 0 = 0 ∧ B 0 = z₀ ∧
      (∀ t ≥ 0, HasDerivAt A (((κ*θ : ℝ) : ℂ)*B t) t ∧
        HasDerivAt B (hestonCharacteristicRiccati κ ξ ρ a u (B t)) t ∧ (A t).re ≤ 0 ∧ (B t).re ≤ 0) ∧
      ∀ t ≥ 0, ∀ X Y : ℝ, 0 ≤ Y → ‖Complex.exp (I*(u : ℂ)*(X : ℂ)+A t+B t*(Y : ℂ))‖ ≤ 1 := by
  obtain ⟨B,hB₀,hCont,hDer,hRe⟩ := exists_global_hestonRiccati (ξ := ξ) (a := a) (u := u) hκ hρ z₀ h₀
  let B' (t : ℝ) := B (max 0 t)
  have hB' : Continuous B' := continuousOn_univ.mp
    (hCont.comp (continuous_const.max continuous_id).continuousOn (fun t _ => le_max_left (0 : ℝ) t))
  have hSame (t : ℝ) (ht : 0 ≤ t) : B' t = B t := congrArg B (max_eq_right ht)
  let A (t : ℝ) := ((κ*θ : ℝ) : ℂ)*(∫ s in (0 : ℝ)..t, B' s)
  have hA₀ : A 0 = 0 := by simp only [A,intervalIntegral.integral_same,mul_zero]
  have hARe (t : ℝ) (ht : 0 ≤ t) : (A t).re ≤ 0 :=
    re_hestonAffineImmigration_nonpos hB' (mul_nonneg hκ hθ)
      (T := t) (fun s hs => (congrArg Complex.re (hSame s hs.1)).trans_le (hRe s hs.1).1)
      ⟨ht,le_rfl⟩
  refine ⟨A,B,hA₀,hB₀,?_,?_⟩
  · intro t ht
    have hDerA : HasDerivAt A (((κ*θ : ℝ) : ℂ)*B t) t := by
      have h := (hB'.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul (((κ*θ : ℝ) : ℂ))
      exact (hSame t ht) ▸ h
    exact ⟨hDerA,hDer t ht,hARe t ht,(hRe t ht).1⟩
  · intro t ht X Y hY
    exact norm_hestonAffineCharacteristicTest_le_one hY (hARe t ht) (hRe t ht).1 u X

end DufetelleMath.MathematicalFinance

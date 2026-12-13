import DufetelleMath.MathematicalFinance.ExpOUMomentPriceKernels
import Mathlib.Probability.Martingale.Basic

/-! Generator bounds for the CIR and exp-OU factors under the
normalized equity tilt, and call-put parity. -/

open MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The square-root factor's tilted drift is bounded above by its
immigration rate under nonpositive correlation. -/
theorem cir_equityTilt_lyapunov_bound {κ θ ξ ρ b y : ℝ} (hκ : 0 ≤ κ) (hξ : 0 ≤ ξ)
    (hρ : ρ ≤ 0) (hy : 0 ≤ y) :
    κ*(θ-y)+ρ*ξ*Real.sqrt b*y ≤ κ*θ := by
  have hTilt : ρ*ξ*Real.sqrt b*y ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hρ hξ) (Real.sqrt_nonneg b)) hy
  nlinarith only [hTilt,mul_nonneg hκ hy]

/-- The product (y e^{y/2}) has a global lower bound, which controls
the added OU drift when the correlation is nonpositive. -/
theorem neg_two_le_mul_exp_half (y : ℝ) : -2 ≤ y*Real.exp (y/2) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y/2)) (Real.exp_pos (y/2)).le
  rw [← Real.exp_add,show -y/2+y/2 = 0 by ring,Real.exp_zero] at h
  nlinarith only [h,Real.exp_pos (y/2)]

/-- Applying the exp-OU tilted generator to (1+y^2) gives a uniform
upper bound on the positive leverage band, including negative states. -/
theorem expOU_equityTilt_lyapunov_bound {κ η ρ θ b bUpper var y : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hρ : ρ ≤ 0) (hVar : 0 ≤ var) (hb : b ≤ bUpper) :
    η^2+2*y*(-κ*y+ρ*η*Real.sqrt (b*max θ 0)*Real.exp (-var/4)*Real.exp (y/2)) ≤
      η^2+4*(-ρ)*η*Real.sqrt (bUpper*max θ 0) := by
  let C := (-ρ)*η*Real.sqrt (b*max θ 0)*Real.exp (-var/4)
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (mul_nonneg (neg_nonneg.mpr hρ) hη) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  have hCB : C ≤ (-ρ)*η*Real.sqrt (bUpper*max θ 0) := by
    have hexp : Real.exp (-var/4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hUp := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hb (le_max_right θ 0))
    calc
      _ ≤ ((-ρ)*η*Real.sqrt (b*max θ 0))*1 :=
        mul_le_mul_of_nonneg_left hexp
          (mul_nonneg (mul_nonneg (neg_nonneg.mpr hρ) hη) (Real.sqrt_nonneg _))
      _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left hUp (mul_nonneg (neg_nonneg.mpr hρ) hη)
  have hExp := mul_le_mul_of_nonneg_left (neg_two_le_mul_exp_half y) hC
  have hD := mul_nonneg hκ (sq_nonneg y)
  dsimp only [C] at hExp hCB
  nlinarith only [hD,hExp,hCB]

/-- The uniform upper bound for the generator acting on (1+y^2)
with the normalized exp-OU factor and the equity-measure drift. -/
theorem expOU_normalized_equityTilt_lyapunov_bound {κ η ρ θ b bUpper var y : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hρ : ρ ≤ 0) (hθ : 0 ≤ θ)
    (hVar : 0 ≤ var) (hb₀ : 0 ≤ b) (hb : b ≤ bUpper) :
    η^2+2*y*(-κ*y+ρ*η*Real.sqrt (b*expOUNormalizedFactor θ var y)) ≤
      η^2+4*(-ρ)*η*Real.sqrt (bUpper*θ) := by
  have he : Real.sqrt (b*expOUNormalizedFactor θ var y) =
      Real.sqrt (b*θ)*Real.exp (-var/4)*Real.exp (y/2) := by
    unfold expOUNormalizedFactor
    rw [← mul_assoc,Real.sqrt_mul (mul_nonneg hb₀ hθ),← Real.exp_half]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [he]
  simpa only [max_eq_left hθ,mul_assoc] using
    (expOU_equityTilt_lyapunov_bound (θ := θ) (var := var) (y := y) hκ hη hρ hVar hb)

/-- Call-put parity in units of the forward for a normalized
martingale. Integrability follows from the martingale's first moment. -/
theorem forward_call_sub_put_eq_of_martingale {ι Ω : Type*} [Preorder ι] [OrderBot ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hX : Martingale X ℱ μ) (hInit : ∀ᵐ ω ∂μ, X ⊥ ω = 1)
    (t : ι) (K : ℝ) :
    (∫ ω, max (X t ω-K) 0 ∂μ) - (∫ ω, max (K-X t ω) 0 ∂μ) = 1-K := by
  have hMean : (∫ ω, X t ω ∂μ) = 1 := by
    have h := hX.setIntegral_eq (show ⊥ ≤ t from bot_le) (s := univ) MeasurableSet.univ
    rw [setIntegral_univ,setIntegral_univ] at h
    exact h.symm.trans ((integral_congr_ae hInit).trans (by simp))
  have hLin : Integrable (fun ω => X t ω-K) μ :=
    (hX.integrable t).sub (integrable_const K)
  have hCall : Integrable (fun ω => max (X t ω-K) 0) μ := hLin.pos_part
  have hPut : Integrable (fun ω => max (K-X t ω) 0) μ :=
    ((integrable_const K).sub (hX.integrable t)).pos_part
  calc
    _ = ∫ ω, max (X t ω-K) 0 - max (K-X t ω) 0 ∂μ := (integral_sub hCall hPut).symm
    _ = ∫ ω, X t ω-K ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro ω
      change max (X t ω-K) 0-max (K-X t ω) 0 = X t ω-K
      by_cases h : K ≤ X t ω
      · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),sub_zero]
      · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),
          max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
        ring
    _ = 1-K := by
      rw [show (∫ ω, X t ω-K ∂μ) = (∫ ω, X t ω ∂μ) - (∫ _ : Ω, K ∂μ) from
        integral_sub (hX.integrable t) (integrable_const K),hMean]
      simp

end DufetelleMath.MathematicalFinance

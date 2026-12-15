import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The primitive of the flat perturbation used in the calendar counterexample. -/

open Filter Set MeasureTheory
open scoped Topology Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The right-hand flat profile is zero before activation. -/
noncomputable def flatCalendarProfile (h : ℝ) : ℝ :=
  expNegInvGlue ((max h 0)^2)

theorem flatCalendarProfile_pos {h : ℝ} (hh : 0 < h) : 0 < flatCalendarProfile h := by
  unfold flatCalendarProfile
  rw [max_eq_left hh.le]
  exact expNegInvGlue.pos_of_pos (by positivity)

theorem continuous_flatCalendarProfile : Continuous flatCalendarProfile :=
  (expNegInvGlue.contDiff (n := 1)).continuous.comp ((continuous_id.max continuous_const).pow 2)

private theorem hasDerivAt_flatCalendarProfile {h : ℝ} (hh : 0 < h) :
    HasDerivAt flatCalendarProfile (flatCalendarProfile h*(2/h^3)) h := by
  have he : flatCalendarProfile =ᶠ[𝓝 h] fun z => Real.exp (-(1/z^2)) := by
    filter_upwards [Ioi_mem_nhds hh] with z (hz : 0 < z)
    rw [flatCalendarProfile,max_eq_left hz.le,expNegInvGlue,ite_eq_right (not_le_of_gt (sq_pos_of_pos hz)),
      one_div]
  have hP : HasDerivAt (fun z : ℝ => z^2) (2*h) h := by
    convert (hasDerivAt_id h).pow 2 using 1
    · funext z
      rfl
    · simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  have hN := ((hP.inv (pow_ne_zero _ hh.ne')).neg).exp
  refine (?_ : HasDerivAt (fun z => Real.exp (-(1/z^2))) (flatCalendarProfile h*(2/h^3)) h)
    |>.congr_of_eventuallyEq he
  rw [he.self_of_nhds]
  convert hN using 1
  · funext z
    change Real.exp (-(1/z^2)) = Real.exp (-(z^2)⁻¹)
    rw [one_div]
  · change Real.exp (-(1/h^2))*(2/h^3) =
      Real.exp (-(h^2)⁻¹)*(-(-(2*h)/(h^2)^2))
    rw [one_div]
    field_simp [hh.ne']

/-- The integral introducing the price difference in the flat-jet
example is asymptotic to `h³ * exp(-1/h²) / 2` from the right. -/
theorem tendsto_flatCalendarProfile_integral_ratio :
    Tendsto (fun h => (∫ t in (0:ℝ)..h, flatCalendarProfile t)/
      (h^3*flatCalendarProfile h/2)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  let F := fun h : ℝ => ∫ t in (0:ℝ)..h, flatCalendarProfile t
  let G := fun h : ℝ => h^3*flatCalendarProfile h/2
  let K := fun h : ℝ => 1+(3:ℝ)/2*h^2
  have h₁ : ∀ᶠ h : ℝ in 𝓝[>] 0, HasDerivAt F (flatCalendarProfile h) h :=
    Eventually.of_forall fun h => (continuous_flatCalendarProfile.integral_hasStrictDerivAt 0 h).hasDerivAt
  have h₂ : ∀ᶠ h : ℝ in 𝓝[>] 0, HasDerivAt G (flatCalendarProfile h*K h) h := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hCube : HasDerivAt (fun z : ℝ => z^3) (3*h^2) h := by
      convert (hasDerivAt_id h).pow 3 using 1
      · funext z
        rfl
      · simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one]
    have he := (hCube.mul (hasDerivAt_flatCalendarProfile hh)).div_const 2
    convert he using 1
    dsimp only [K]
    field_simp [hh.ne']
    ring
  have hNZ : ∀ᶠ h : ℝ in 𝓝[>] 0, flatCalendarProfile h*K h ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact (mul_pos (flatCalendarProfile_pos hh) (by dsimp only [K]; positivity)).ne'
  have hNF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (continuous_flatCalendarProfile.integral_hasStrictDerivAt 0 0).hasDerivAt.continuousAt
    simpa only [intervalIntegral.integral_same,F] using h.tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hNG : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Continuous G := ((continuous_id.pow 3).mul continuous_flatCalendarProfile).div_const 2
    simpa only [G,zero_pow (by norm_num : (3:ℕ) ≠ 0),zero_mul,zero_div] using
      h.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hK : Tendsto K (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h : Continuous K := by dsimp only [K]; fun_prop
    simpa only [K,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,add_zero] using
      h.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hRatio : Tendsto (fun h => flatCalendarProfile h/(flatCalendarProfile h*K h))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
    refine (show Tendsto (fun h => (K h)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 1) by
      simpa only [inv_one] using hK.inv₀ one_ne_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [← one_div,mul_comm (flatCalendarProfile h)]
    simpa only [one_mul] using
      (mul_div_mul_right 1 (K h) (flatCalendarProfile_pos hh).ne').symm
  exact HasDerivAt.lhopital_zero_nhdsGT h₁ h₂ hNZ hNF hNG hRatio

end DufetelleMath.MathematicalFinance

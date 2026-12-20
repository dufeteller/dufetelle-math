import Foundations.Probability.BoundedStoppedMartingale
import DufetelleMath.MathematicalFinance.HestonAffineCharacteristic

/-! Passage from the stopped affine test to the exact characteristic identity. -/

open Complex Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- The nonpositive real Riccati coefficient bounds the modulus of the
backward affine test by one for every nonnegative factor value. -/
theorem norm_hestonAffineCharacteristicTest_le_one {a b : ℂ} {Y : ℝ} (hY : 0 ≤ Y)
    (ha : a.re ≤ 0) (hb : b.re ≤ 0) (u X : ℝ) :
    ‖Complex.exp (I*(u : ℂ)*(X : ℂ)+a+b*(Y : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp,Real.exp_le_one_iff]
  have hRe : (I*(u : ℂ)*(X : ℂ)+a+b*(Y : ℂ)).re = a.re+b.re*Y := by
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,ofReal_re,ofReal_im,I_re,I_im]
    ring
  rw [hRe]
  exact add_nonpos ha (mul_nonpos_of_nonpos_of_nonneg hb hY)

/-- When immigration is the integral of a Riccati coefficient in the left
half-plane, the immigration exponent also has nonpositive real part. -/
theorem re_hestonAffineImmigration_nonpos {B : ℝ → ℂ} (hB : Continuous B)
    {T κ θ : ℝ} (hκθ : 0 ≤ κ*θ) (hRe : ∀ t ∈ Icc 0 T, (B t).re ≤ 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (((κ*θ : ℝ) : ℂ)*(∫ s in (0 : ℝ)..t, B s)).re ≤ 0 := by
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have he : (∫ s in (0 : ℝ)..t, B s).re = ∫ s in (0 : ℝ)..t, (B s).re := by
    change Complex.reCLM (∫ s in (0 : ℝ)..t, B s) = _
    exact (Complex.reCLM.intervalIntegral_comp_comm (hB.intervalIntegrable _ _)).symm
  rw [he]
  apply mul_nonpos_of_nonneg_of_nonpos hκθ
  rw [intervalIntegral.integral_of_le ht.1]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hRe s ⟨hs.1.le,hs.2.trans ht.2⟩

/-- The stopped affine characteristic identities extend to the terminal
condition after exhausting the stops. The stated martingales are the
local Itô certificates for the affine test. -/
theorem condExp_hestonAffineCharacteristic_of_stopped_tests
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 ≤ T) {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    (X Y : Icc (0 : ℝ) T → Ω → ℝ) (hX : StronglyAdapted ℱ X) (hY : StronglyAdapted ℱ Y)
    (hPos : ∀ᵐ w ∂μ, ∀ t, 0 ≤ Y t w)
    (A B : ℝ → ℂ) (hA : ∀ t ∈ Icc 0 T, (A t).re ≤ 0) (hB : ∀ t ∈ Icc 0 T, (B t).re ≤ 0)
    (hA₀ : A 0 = 0) (u : ℝ)
    (σ : ℕ → Ω → Icc (0 : ℝ) T)
    (hExh : ∀ᵐ w ∂μ, ∃ N : ℕ, ∀ n ≥ N, (σ n w).val = T) :
    let tT : Icc (0 : ℝ) T := ⟨T,hT,le_rfl⟩
    let F (t : Icc (0 : ℝ) T) (w : Ω) := Complex.exp
      (I*(u : ℂ)*(X t w : ℂ)+A (T-t.val)+B (T-t.val)*(Y t w : ℂ))
    (∀ n, Martingale (fun t w => F (min t (σ n w)) w) ℱ μ) →
    ∀ s, μ[(fun w => Complex.exp (I*(u : ℂ)*(X tT w : ℂ)+B 0*(Y tT w : ℂ))) | ℱ s] =ᵐ[μ] F s := by
  intro tT F hStop s
  let : Fact (0 ≤ T) := ⟨hT⟩
  have hFa : StronglyAdapted ℱ F := by
    intro t
    have hX' := Complex.continuous_ofReal.comp_stronglyMeasurable (hX t)
    have hY' := Complex.continuous_ofReal.comp_stronglyMeasurable (hY t)
    exact Complex.continuous_exp.comp_stronglyMeasurable
      (((stronglyMeasurable_const.mul hX').add stronglyMeasurable_const).add (stronglyMeasurable_const.mul hY'))
  have hNorm : ∀ᵐ w ∂μ, ∀ t, ‖F t w‖ ≤ 1 := by
    filter_upwards [hPos] with w hw t
    have ht : T-t.val ∈ Icc 0 T := ⟨sub_nonneg.mpr t.prop.2,sub_le_self _ t.prop.1⟩
    exact norm_hestonAffineCharacteristicTest_le_one (hw t) (hA _ ht) (hB _ ht) u (X t w)
  have hEnd : ∀ᵐ w ∂μ, ∃ N : ℕ, ∀ n ≥ N, σ n w = ⊤ :=
    hExh.mono fun _ ⟨N,hN⟩ => ⟨N,fun n hn => Subtype.ext (hN n hn)⟩
  have hM := DufetelleMath.Probability.martingale_of_ae_bounded_exhausting_stops hFa 1 hNorm σ hEnd hStop
  have h := hM.condExp_ae_eq (show s ≤ tT from s.prop.2)
  simpa only [F,tT,sub_self,hA₀,add_zero] using h

end DufetelleMath.MathematicalFinance

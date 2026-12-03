import LSV.Heston.Approximation.ScalarMarginal
import LSV.Heston.CIR.UniformMoments
import LSV.Heston.Estimates.EntropyTransfer
import LSV.TimewiseUniformConditionalBudgets
import LSV.Classical.WholeSpaceCoefficientOccupation

/-! Conditional budgets on the selected outer approximations. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open OriginalLSVCoefficientValues HestonPreparation

private theorem weighted_exponential_integrable
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (c : ℝ) :
    Integrable (fun w : ℝ × (ℝ × ℝ) => Real.exp (c * w.2.2) * G.curve.density w)
      ((compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))) := by
  let Q := G.curve
  have hi := fixed_approximation_factor_exponential_occupation G hpos c
  have hocc := Q.occupation
  change compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel G.curve.law G.curve.continuous = _ at hocc
  rw [hocc, integrable_withDensity_iff Q.measurable.ennreal_ofReal
    (ae_of_all _ (fun w => ENNReal.ofReal_lt_top))] at hi
  change Integrable (fun w : ℝ × (ℝ × ℝ) => Real.exp (c * w.2.2) * Q.density w)
    ((compactTimeMeasure (regularized_coefficients A P n).T).prod volume)
  simpa only [ENNReal.toReal_ofReal (Q.nonnegative _)] using hi

private theorem exponential_density_slice
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (c : ℝ) :
    ∀ᵐ t ∂compactTimeMeasure A.T,
      (∫ z, Real.exp (c * z.2) * G.curve.density (t,z) ∂volume) =
        ∫ z, Real.exp (c * z.2) ∂(G.curve.law t : Measure (ℝ × ℝ)) := by
  filter_upwards [G.curve.density_slices] with t ht
  rw [ht, integral_withDensity_ofReal volume (fun z => G.curve.density (t,z))
    (G.curve.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable
    (ae_of_all _ (fun z => G.curve.nonnegative (t,z)))]
  exact integral_congr_ae (ae_of_all _ (fun z => by simp [mul_comm]))

private theorem power_exp_weight (c z : ℝ) : Real.exp z ^ c = Real.exp (c * z) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]

private theorem inverse_power_exp_weight (c z : ℝ) :
    (Real.exp z)⁻¹ ^ c = Real.exp (-c * z) := by
  rw [← Real.exp_neg, power_exp_weight, mul_neg, neg_mul]

/-- At each admissible order the same bound applies to the two calibrated
ratio moments and both conditional product moments. -/
theorem conditional_ratio_budgets
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (β : ℝ) (hβ : 1 ≤ β) (hβν : β < P.nu) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      let q := wholeSpaceFactorIntegral Q.density
      let V := fun z : ℝ × ℝ => Real.exp z.2
      ∀ᵐ t ∂compactTimeMeasure A.T,
      let p := fun z : ℝ × ℝ => Q.density (t,z)
      let M := fun x : ℝ => d.wholeSpaceConditionalMoment Q.density (t,x)
      let K := fun x => M x * Calibration.conditionalMoment (ν := (volume : Measure ℝ))
        p (fun z => (V z)⁻¹) (fun u => q (t,u)) x - 1
      Integrable (fun z => (V z/M z.1)^β*p z) (volume : Measure (ℝ × ℝ)) ∧
      Integrable (fun z => ((V z/M z.1)⁻¹)^β*p z) (volume : Measure (ℝ × ℝ)) ∧
      (∫ z, (V z/M z.1)^β*p z ∂(volume : Measure (ℝ × ℝ))) ≤ B ∧
      (∫ z, ((V z/M z.1)⁻¹)^β*p z ∂(volume : Measure (ℝ × ℝ))) ≤ B ∧
      (∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ K x) ∧
      Integrable (fun x => q (t,x)*(1+K x)^β) volume ∧
      Integrable (fun x => q (t,x)*(K x)^β) volume ∧
      (∫ x, q (t,x)*(1+K x)^β ∂volume) ≤ B ∧
      (∫ x, q (t,x)*(K x)^β ∂volume) ≤ B := by
  intro G
  let b := (1 + P.nu/β)/2
  let a := b/(b-1)
  obtain ⟨hb,hβb,_⟩ := admissible_inverse_holder P.nu β hβ hβν
  have hab : a.HolderConjugate b := (holder_exponent_pair b hb).symm
  have hβ0 : 0 < β := by linarith
  have hβa0 : 0 < β*a := mul_pos hβ0 hab.pos
  have hβb0 : 0 < β*b := mul_pos hβ0 hab.symm.pos
  obtain ⟨hpowers,hinv⟩ := cir_uniform_moments A P μ hpos hprice hpositive hinverse
  obtain ⟨U,hU,hUp⟩ := hpowers (β*a) hβa0
  obtain ⟨N,hN,hNp⟩ := hinv (β*b) hβb0 hβb
  let C := U^(1/a) * N^(1/b)
  refine ⟨C, mul_nonneg (Real.rpow_nonneg hU _) (Real.rpow_nonneg hN _), ?_⟩
  intro n Q d q V
  let τ := compactTimeMeasure A.T
  let v := fun w : ℝ × (ℝ × ℝ) => Real.exp w.2.2
  let σ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hp : Integrable Q.density (τ.prod σ) := by
    simp only [σ, ← Measure.volume_eq_prod]
    exact Q.integrable
  have hq : Measurable q := by
    change Measurable (fun tx : ℝ × ℝ => ∫ y,
      Q.density (tx.1,(tx.2,y)) ∂(volume : Measure ℝ))
    exact (Q.measurable.comp (by fun_prop :
      Measurable (fun w : (ℝ × ℝ) × ℝ => (w.1.1,(w.1.2,w.2))))).stronglyMeasurable.integral_prod_right'.measurable
  have hv : Measurable v := by dsimp [v]; fun_prop
  have hq0 : ∀ᵐ tx ∂τ.prod volume, 0 < q tx := (G n).fluxes.core.marginal_positive
  have hip : Integrable (fun w => v w ^ (β*a) * Q.density w) (τ.prod σ) := by
    simpa only [v, σ, power_exp_weight, ← Measure.volume_eq_prod] using
      weighted_exponential_integrable (G n) hpos (β*a)
  have hin : Integrable (fun w => (v w)⁻¹ ^ (β*b) * Q.density w) (τ.prod σ) := by
    simpa only [v, σ, inverse_power_exp_weight, ← Measure.volume_eq_prod] using
      weighted_exponential_integrable (G n) hpos (-(β*b))
  have hR : ∀ᵐ t ∂τ,
      (∫ z, v (t,z) ^ (β*a) * Q.density (t,z) ∂σ)^(1/a) *
      (∫ z, (v (t,z))⁻¹ ^ (β*b) * Q.density (t,z) ∂σ)^(1/b) ≤ C := by
    filter_upwards [exponential_density_slice (G n) (β*a),
      exponential_density_slice (G n) (-(β*b)),
      ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := A.T))]
      with t h₁ h₂ ht
    simp only [v, σ, ← Measure.volume_eq_prod]
    simp_rw [power_exp_weight, inverse_power_exp_weight]
    rw [h₁,h₂]
    exact mul_le_mul
      (Real.rpow_le_rpow (integral_nonneg (fun _ => (Real.exp_pos _).le))
        (hUp n t ht).2 (one_div_nonneg.mpr hab.pos.le))
      (Real.rpow_le_rpow (integral_nonneg (fun _ => (Real.exp_pos _).le))
        (hNp n t ht).2 (one_div_nonneg.mpr hab.symm.pos.le))
      (Real.rpow_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le)) _)
      (Real.rpow_nonneg hU _)
  have h := timewise_uniform_conditional_budgets
    (τ := τ) (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    Q.density v q β a b hβ hab hp (ae_of_all _ Q.nonnegative) Q.measurable hv hq
    (fun _ => Real.exp_pos _) hq0 (ae_of_all _ (fun _ => rfl)) hip hin C hR
  have hM := Measure.ae_ae_of_ae_prod (G n).fluxes.core.conditional_identification
  filter_upwards [h,hM] with t ht hm
  dsimp only at ht ⊢
  let p := fun z : ℝ × ℝ => Q.density (t,z)
  let m := Calibration.conditionalMoment (ν := (volume : Measure ℝ)) p V (fun x => q (t,x))
  let M := fun x => d.wholeSpaceConditionalMoment Q.density (t,x)
  have hm' : M =ᵐ[volume] m := hm
  let k := fun x => m x * Calibration.conditionalMoment (ν := (volume : Measure ℝ)) p
    (fun z => (V z)⁻¹) (fun u => q (t,u)) x - 1
  let K := fun x => M x * Calibration.conditionalMoment (ν := (volume : Measure ℝ)) p
    (fun z => (V z)⁻¹) (fun u => q (t,u)) x - 1
  have hK : k =ᵐ[volume] K := hm'.symm.mono (fun x hx => by dsimp [k,K]; rw [hx])
  have hmProd : (fun z : ℝ × ℝ => m z.1) =ᵐ[σ] (fun z => M z.1) :=
    Measure.quasiMeasurePreserving_fst.ae hm'.symm
  have hw : (fun z => (V z/m z.1)^β*p z) =ᵐ[σ]
      (fun z => (V z/M z.1)^β*p z) :=
    hmProd.mono (fun z hz => by dsimp only at hz ⊢; rw [hz])
  have hwi : (fun z => ((V z/m z.1)⁻¹)^β*p z) =ᵐ[σ]
      (fun z => ((V z/M z.1)⁻¹)^β*p z) :=
    hmProd.mono (fun z hz => by dsimp only at hz ⊢; rw [hz])
  have hk₁ : (fun x => q (t,x)*(1+k x)^β) =ᵐ[volume]
      (fun x => q (t,x)*(1+K x)^β) := hK.mono (fun x hx => by dsimp only; rw [hx])
  have hk₀ : (fun x => q (t,x)*(k x)^β) =ᵐ[volume]
      (fun x => q (t,x)*(K x)^β) := hK.mono (fun x hx => by dsimp only; rw [hx])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.volume_eq_prod]
    exact ht.1.congr hw
  · rw [Measure.volume_eq_prod]
    exact ht.2.1.congr hwi
  · rw [Measure.volume_eq_prod, ← integral_congr_ae hw]
    exact ht.2.2.1
  · rw [Measure.volume_eq_prod, ← integral_congr_ae hwi]
    exact ht.2.2.2.1
  · filter_upwards [ht.2.2.2.2.1,hK] with x hx he
    change 0 ≤ K x
    rw [← he]
    exact hx
  · exact ht.2.2.2.2.2.1.congr hk₁
  · exact ht.2.2.2.2.2.2.1.congr hk₀
  · rw [← integral_congr_ae hk₁]
    exact ht.2.2.2.2.2.2.2.1
  · rw [← integral_congr_ae hk₀]
    exact ht.2.2.2.2.2.2.2.2


/-- A single moment order strictly between one and the Feller index, used for
the unbounded drift and covariance entries of the approximating path laws. -/
def cirTightnessExponent (P : CIRParameters) : ℝ := (1 + P.nu)/2

theorem cirTightnessExponent_bounds (P : CIRParameters) :
    1 < cirTightnessExponent P ∧ cirTightnessExponent P < P.nu := by
  have h := P.one_lt_nu
  unfold cirTightnessExponent
  constructor <;> linarith

private theorem occupation_bound_of_slices
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (f : ℝ × (ℝ × ℝ) → ℝ)
    (hf : Measurable f) (hf0 : ∀ t ∈ Icc 0 A.T, ∀ z, 0 ≤ f (t,z)) (C : ℝ)
    (hC : ∀ᵐ t ∂compactTimeMeasure A.T,
      Integrable (fun z => f (t,z) * G.curve.density (t,z)) volume ∧
      (∫ z, f (t,z) * G.curve.density (t,z) ∂volume) ≤ C) :
    let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel G.curve.law G.curve.continuous
    Integrable f Ω ∧ (∫ w, f w ∂Ω) ≤ A.T*C := by
  intro Ω
  let Q := G.curve
  let k := narrowContinuousKernel Q.law Q.continuous
  let l := fun t => ∫ z, f (t,z) ∂(k t)
  have hl : Measurable l := hf.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have h_slices : ∀ᵐ t ∂compactTimeMeasure A.T,
      Integrable (fun z => f (t,z)) (k t) ∧ l t ≤ C := by
    filter_upwards [hC,Q.density_slices] with t ht he
    change (k t) = _ at he
    have hpm : Measurable (fun z : ℝ×ℝ => Q.density (t,z)) :=
      Q.measurable.comp (measurable_const.prodMk measurable_id)
    have hp0 : ∀ᵐ z ∂(volume : Measure (ℝ×ℝ)), 0 ≤ Q.density (t,z) :=
      ae_of_all _ (fun z => Q.nonnegative (t,z))
    constructor
    · rw [he, integrable_withDensity_iff hpm.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
      simpa only [ENNReal.toReal_ofReal (Q.nonnegative _)] using ht.1
    · dsimp [l]
      rw [he, integral_withDensity_ofReal volume (fun z => Q.density (t,z)) hpm.aemeasurable hp0]
      simpa only [smul_eq_mul, mul_comm] using ht.2
  have htime : ∀ᵐ t ∂compactTimeMeasure A.T, t ∈ Icc 0 A.T :=
    ae_restrict_mem measurableSet_Icc
  have hlI : Integrable l (compactTimeMeasure A.T) := by
    apply (integrable_const C).mono' hl.aestronglyMeasurable
    filter_upwards [h_slices,htime] with t ht htT
    have hl0 : 0 ≤ l t := integral_nonneg (hf0 t htT)
    simpa only [Real.norm_of_nonneg hl0] using ht.2
  have heq : l =ᵐ[compactTimeMeasure A.T] fun t => ∫ z, ‖f (t,z)‖ ∂(k t) := by
    filter_upwards [htime] with t ht
    exact integral_congr_ae (ae_of_all _ (fun z => (Real.norm_of_nonneg (hf0 t ht z)).symm))
  have hi : Integrable f Ω := by
    apply (Measure.integrable_compProd_iff hf.aestronglyMeasurable).2
    exact ⟨h_slices.mono (fun _ h => h.1), hlI.congr heq⟩
  refine ⟨hi, ?_⟩
  rw [Measure.integral_compProd hi]
  calc
    _ ≤ ∫ _ : ℝ, C ∂(compactTimeMeasure A.T) :=
      integral_mono_ae hlI (integrable_const C) (h_slices.mono (fun _ h => h.2))
    _ = _ := by
      simp [compactTimeMeasure, integral_const, measureReal_def, Real.volume_Icc, A.T_pos.le]

private theorem one_add_exp_power (s z : ℝ) (hs : 0 ≤ s) :
    (1+Real.exp z)^s ≤ (2:ℝ)^s * (1+Real.exp (s*z)) := by
  by_cases h : Real.exp z ≤ 1
  · have hb : 1+Real.exp z ≤ 2 := by linarith
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1+Real.exp z) hb hs
    exact hh.trans (le_mul_of_one_le_right (Real.rpow_nonneg (by norm_num) _)
      (le_add_of_nonneg_right (Real.exp_pos _).le))
  · have hb : 1+Real.exp z ≤ 2*Real.exp z := by linarith [le_of_not_ge h]
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1+Real.exp z) hb hs
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, power_exp_weight] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (Real.rpow_nonneg (by norm_num) _))

private theorem drift_power_dom (P : CIRParameters) (n : ℕ) (s z : ℝ) (hs : 0 ≤ s) :
    |regularizedDrift P.kappa P.theta P.xi (epsilon n) (Real.exp z)|^s ≤
      ((P.kappa+P.kappa*P.theta)^s*(2:ℝ)^s) * (1+Real.exp (-s*z)) := by
  let b := regularizedDrift P.kappa P.theta P.xi (epsilon n) (Real.exp z)
  let B := P.kappa+P.kappa*P.theta
  have hk := P.kappa_pos
  have hθ := P.theta_pos
  have hν : P.xi^2/2 ≤ P.kappa*P.theta := by linarith [P.feller]
  have hlow : -P.kappa ≤ b :=
    regularized_drift_lower P.kappa P.theta P.xi (epsilon n) (Real.exp z) hν
      (Real.exp_pos _) (epsilon_pos n)
  have hhigh : b ≤ P.kappa*P.theta*Real.exp (-z) := by
    change regularizedDrift P.kappa P.theta P.xi (epsilon n) (Real.exp z) ≤ _
    simpa only [Real.exp_neg, div_eq_mul_inv] using
      regularized_drift_upper P.kappa P.theta P.xi (epsilon n) (Real.exp z) hk.le
        (Real.exp_pos _) (epsilon_pos n)
  have hK : 0 ≤ P.kappa*P.theta := mul_nonneg hk.le hθ.le
  have hB : 0 ≤ B := add_nonneg hk.le hK
  have hbound : |b| ≤ B*(1+Real.exp (-z)) := by
    apply abs_le.mpr
    constructor
    · dsimp [B]
      nlinarith only [hlow,hK,mul_nonneg hB (Real.exp_nonneg (-z))]
    · dsimp [B]
      nlinarith only [hhigh,hK,hk,mul_nonneg hk.le (Real.exp_nonneg (-z))]
  calc
    _ ≤ (B*(1+Real.exp (-z)))^s := Real.rpow_le_rpow (abs_nonneg _) hbound hs
    _ ≤ _ := by
      rw [Real.mul_rpow hB (by positivity)]
      have hh := mul_le_mul_of_nonneg_left (one_add_exp_power s (-z) hs) (Real.rpow_nonneg hB s)
      simpa only [mul_assoc, mul_neg, neg_mul, B] using hh

private theorem factor_variance_power_dom (P : CIRParameters) (n : ℕ) (s z : ℝ)
    (hs : 0 ≤ s) :
    ((regularizedEta P.xi (epsilon n) (Real.exp z))^2)^s ≤
      (P.xi^2)^s * Real.exp (-s*z) := by
  rw [regularized_eta_square P.xi (epsilon n) (Real.exp z) (epsilon_pos n) (Real.exp_pos _)]
  have he := (epsilon_pos n).le
  have hh : P.xi^2/(Real.exp z+epsilon n) ≤ P.xi^2/Real.exp z :=
    div_le_div_of_nonneg_left (sq_nonneg _) (Real.exp_pos _) (le_add_of_nonneg_right he)
  refine (Real.rpow_le_rpow (by positivity) hh hs).trans_eq ?_
  rw [Real.div_rpow (sq_nonneg _) (Real.exp_pos _).le, power_exp_weight, neg_mul, Real.exp_neg, div_eq_mul_inv]

/-- These are the three power budgets used to control the path law. They hold
on the selected occupation measures at one common order strictly above one. -/
theorem cir_outer_generator_power_budgets
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    let s := cirTightnessExponent P
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
      let fA := fun w => (d.wholeSpaceEffectiveVariance Q.density w)^s
      let fb := fun w : ℝ × (ℝ × ℝ) => |d.b (w.1,w.2.2)|^s
      let fe := fun w : ℝ × (ℝ × ℝ) => (d.eta (w.1,w.2.2)^2)^s
      Integrable fA Ω ∧ Integrable fb Ω ∧ Integrable fe Ω ∧
      (∫ w, fA w ∂Ω) ≤ B ∧ (∫ w, fb w ∂Ω) ≤ B ∧ (∫ w, fe w ∂Ω) ≤ B := by
  intro s G
  obtain ⟨hs,hsν⟩ := cirTightnessExponent_bounds P
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  obtain ⟨C,hC,h⟩ := conditional_ratio_budgets A P μ hpos hprice hpositive hinverse
    s (show 1 ≤ s from hs.le) hsν
  obtain ⟨N,hN,hiN⟩ := (cir_uniform_moments A P μ hpos hprice hpositive hinverse).2
    s (show 0 < s from zero_lt_one.trans hs) hsν
  let D := (P.kappa+P.kappa*P.theta)^s * (2:ℝ)^s
  let E := (P.xi^2)^s
  let V := A.amax^s
  have ha := A.amin_pos
  have hle := A.amin_le_amax
  have hD : 0 ≤ D := by
    have hk := P.kappa_pos
    have hθ := P.theta_pos
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by norm_num) _)
  have hE : 0 ≤ E := Real.rpow_nonneg (sq_nonneg _) _
  have hV : 0 ≤ V := Real.rpow_nonneg (ha.le.trans hle) _
  let M := V*C + D*(1+N) + E*(1+N)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨A.T*M, mul_nonneg A.T_pos.le hM, ?_⟩
  intro n Q d Ω fA fb fe
  have hm : Measurable (d.wholeSpaceEffectiveVariance Q.density) :=
    ((d.a_measurable.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      d.ell_measurable.exp).div ((G n).fluxes.core.conditional_measurable.comp
        (measurable_fst.prodMk measurable_snd.fst))
  have hcont : Continuous (fun x : ℝ => x^s) :=
    continuous_id.rpow_const (fun _ => Or.inr hs0)
  have hfm : Measurable fA := hcont.measurable.comp hm
  have hbm : Measurable fb := hcont.measurable.comp
    (continuous_abs.measurable.comp (d.b_measurable.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hem : Measurable fe := hcont.measurable.comp
    ((d.eta_measurable.comp (measurable_fst.prodMk measurable_snd.snd)).pow_const 2)
  have hf0 : ∀ t ∈ Icc 0 A.T, ∀ z, 0 ≤ fA (t,z) := fun t ht z =>
    Real.rpow_nonneg (Q.effectiveVariance_positive (G n).fluxes (t,z) ht).le _
  have hb0 : ∀ w, 0 ≤ fb w := fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have he0 : ∀ w, 0 ≤ fe w := fun _ => Real.rpow_nonneg (sq_nonneg _) _
  have hA_budget : ∀ᵐ t ∂compactTimeMeasure A.T,
      Integrable (fun z => fA (t,z)*Q.density (t,z)) volume ∧
      (∫ z, fA (t,z)*Q.density (t,z) ∂volume) ≤ M := by
    filter_upwards [h n, ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := A.T))]
      with t hr ht
    let w := fun z : ℝ × ℝ => Real.exp z.2 / d.wholeSpaceConditionalMoment Q.density (t,z.1)
    have hdom (z : ℝ × ℝ) : fA (t,z) ≤ V*w z^s := by
      have ha₀ : 0 ≤ d.a (t,z.1) := (d.a_bounds t ht z.1).1.trans' ha.le
      have hw₀ : 0 ≤ w z := div_nonneg (Real.exp_pos _).le
        ((G n).fluxes.core.conditional_positive _).le
      change ((d.a (t,z.1)*Real.exp z.2) / d.wholeSpaceConditionalMoment Q.density (t,z.1))^s ≤ _
      rw [mul_div_assoc, Real.mul_rpow ha₀ hw₀]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha₀ (d.a_bounds t ht z.1).2 hs0)
        (Real.rpow_nonneg hw₀ _)
    have hi : Integrable (fun z => V*(w z^s * Q.density (t,z))) volume := hr.1.const_mul V
    have hp : Integrable (fun z => fA (t,z)*Q.density (t,z)) volume := by
      refine hi.mono' (((hfm.comp (measurable_const.prodMk measurable_id)).mul
        (Q.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable) ?_
      exact ae_of_all _ (fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (hf0 t ht z) (Q.nonnegative (t,z)))]
        calc
          _ ≤ (V*w z^s)*Q.density (t,z) := mul_le_mul_of_nonneg_right (hdom z) (Q.nonnegative _)
          _ = _ := mul_assoc ..)
    refine ⟨hp, ?_⟩
    have hb := integral_mono hp hi (fun z => by
      dsimp only
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hdom z) (Q.nonnegative _))
    rw [integral_const_mul] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left hr.2.2.1 hV).trans (by
      dsimp only [M]; linarith [mul_nonneg hD (by linarith : 0 ≤ 1+N),
        mul_nonneg hE (by linarith : 0 ≤ 1+N)]))
  have hfactor (f : ℝ×(ℝ×ℝ) → ℝ) (hf : Measurable f) (hf0 : ∀ w, 0 ≤ f w)
      (K : ℝ) (hK : 0 ≤ K) (hKM : K*(1+N) ≤ M)
      (hfK : ∀ w, f w ≤ K*(1+Real.exp (-s*w.2.2))) :
      ∀ᵐ t ∂compactTimeMeasure A.T,
        Integrable (fun z => f (t,z)*Q.density (t,z)) volume ∧
        (∫ z, f (t,z)*Q.density (t,z) ∂volume) ≤ M := by
    have hi := weighted_exponential_integrable (G n) hpos (-s)
    filter_upwards [exponential_density_slice (G n) (-s), Q.unit_slices,
      (integrable_prod_iff hi.aestronglyMeasurable).1 hi |>.1,
      (integrable_prod_iff Q.integrable.aestronglyMeasurable).1 Q.integrable |>.1,
      ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := A.T))]
      with t h₁ hmass hi₁ hip ht
    have hiK : Integrable (fun z => K*(Q.density (t,z)+
        Real.exp (-s*z.2)*Q.density (t,z))) volume := (hip.add hi₁).const_mul K
    have hj (z : ℝ × ℝ) : f (t,z)*Q.density (t,z) ≤
        K*(Q.density (t,z)+Real.exp (-s*z.2)*Q.density (t,z)) := by
      have hh := mul_le_mul_of_nonneg_right (hfK (t,z)) (Q.nonnegative (t,z))
      convert hh using 1 <;> ring
    have hp : Integrable (fun z => f (t,z)*Q.density (t,z)) volume :=
      hiK.mono' (((hf.comp (measurable_const.prodMk measurable_id)).mul
        (Q.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (ae_of_all _ (fun z => by
          rw [Real.norm_of_nonneg (mul_nonneg (hf0 (t,z)) (Q.nonnegative (t,z)))]
          exact hj z))
    refine ⟨hp, (integral_mono hp hiK hj).trans ?_⟩
    rw [integral_const_mul, integral_add hip hi₁, hmass, h₁]
    exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) (hiN n t ht).2) hK).trans hKM
  have hMb : D*(1+N) ≤ M := by
    dsimp only [M]
    linarith [mul_nonneg hV hC, mul_nonneg hE (by linarith : 0 ≤ 1+N)]
  have hMe : E*(1+N) ≤ M := by
    dsimp only [M]
    linarith [mul_nonneg hV hC, mul_nonneg hD (by linarith : 0 ≤ 1+N)]
  have hwA := occupation_bound_of_slices (G n) fA hfm hf0 M hA_budget
  have hwb := occupation_bound_of_slices (G n) fb hbm (fun t _ z => hb0 (t,z)) M
    (hfactor fb hbm hb0 D hD hMb (fun w => drift_power_dom P n s w.2.2 hs0))
  have hwe := occupation_bound_of_slices (G n) fe hem (fun t _ z => he0 (t,z)) M
    (hfactor fe hem he0 E hE hMe (fun w => (factor_variance_power_dom P n s w.2.2 hs0).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hE)))
  exact ⟨hwA.1,hwb.1,hwe.1,hwA.2,hwb.2,hwe.2⟩

end
end LSV.Heston

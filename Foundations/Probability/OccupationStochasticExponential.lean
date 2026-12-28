/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.OccupationClosedInterval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! Single-path occupation budgets for stochastic-exponential moments. -/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- The drift and quadratic-variation costs on a single path are
controlled by the occupation weighted by the instantaneous variance.
The indicator uses exactly the same spot in both coefficients. -/
theorem singlePathOccupation_multiplier_bounds
    {ι X : Type*} [MeasurableSpace ι] (μ : Measure ι) (K : Set X) (spot : ι → X)
    (V B D : ι → ℝ) {b d : ℝ}
    (hV : Integrable V μ) (hV₀ : ∀ᵐ s ∂μ, 0 ≤ V s)
    (hK : MeasurableSet (spot ⁻¹' K))
    (hB : Integrable (fun s => B s*V s) μ)
    (hD : Integrable (fun s => (D s)^2*V s) μ)
    (hNorm : ∀ᵐ s ∂μ, |B s| ≤ b ∧ |D s| ≤ d)
    (hSupport : ∀ᵐ s ∂μ, spot s ∉ K → B s = 0 ∧ D s = 0) :
    let Θ := ∫ s in spot ⁻¹' K, V s ∂μ
    let G := ∫ s, B s*V s ∂μ
    let Q := ∫ s, (D s)^2*V s ∂μ
    0 ≤ Θ ∧ |G| ≤ b*Θ ∧ 0 ≤ Q ∧ Q ≤ d^2*Θ ∧
      |G-Q/2| ≤ (b+d^2/2)*Θ := by
  intro Θ G Q
  let E := spot ⁻¹' K
  have hV' : Integrable (E.indicator V) μ := hV.indicator hK
  have hV₀' : 0 ≤ᵐ[μ] E.indicator V := hV₀.mono fun s hs =>
    indicator_nonneg (fun _ _ => hs) s
  have hΘ : 0 ≤ Θ := by
    rw [show Θ = ∫ s, E.indicator V s ∂μ by exact (integral_indicator hK).symm]
    exact integral_nonneg_of_ae hV₀'
  have hDom : ∀ᵐ s ∂μ, |B s*V s| ≤ b*E.indicator V s ∧
      (D s)^2*V s ≤ d^2*E.indicator V s := by
    filter_upwards [hV₀,hNorm,hSupport] with s hsV hsN hsK
    by_cases hs : s ∈ E
    · rw [indicator_of_mem hs,abs_mul,abs_of_nonneg hsV]
      exact ⟨mul_le_mul_of_nonneg_right hsN.1 hsV,
        mul_le_mul_of_nonneg_right
          (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsN.2 2) hsV⟩
    · obtain ⟨hB₀,hD₀⟩ := hsK hs
      simp [indicator_of_notMem hs,hB₀,hD₀]
  have hG : |G| ≤ b*Θ := calc
    _ ≤ ∫ s, |B s*V s| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ s, b*E.indicator V s ∂μ :=
      integral_mono_ae hB.abs (hV'.const_mul _) (hDom.mono fun _ hs => hs.1)
    _ = _ := by rw [integral_const_mul,integral_indicator hK]
  have hQ₀ : 0 ≤ Q := integral_nonneg_of_ae (hV₀.mono fun s hs =>
    mul_nonneg (sq_nonneg (D s)) hs)
  have hQ : Q ≤ d^2*Θ := calc
    _ ≤ ∫ s, d^2*E.indicator V s ∂μ :=
      integral_mono_ae hD (hV'.const_mul _) (hDom.mono fun _ hs => hs.2)
    _ = _ := by rw [integral_const_mul,integral_indicator hK]
  refine ⟨hΘ,hG,hQ₀,hQ,?_⟩
  calc
    _ ≤ |G| + |Q/2| := abs_sub _ _
    _ ≤ b*Θ+d^2*Θ/2 := by rw [abs_of_nonneg (by positivity : 0 ≤ Q/2)]; linarith only [hG,hQ]
    _ = _ := by ring

/-- The real exponential moment of a nonnegative factorially bounded
occupation has the geometric-series bound on its open range. -/
theorem integrable_exp_occupation_and_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Θ : Ω → ℝ≥0) (hΘ : Measurable Θ) (O c : ℝ≥0)
    (hMom : ∀ n : ℕ, (∫⁻ x, (Θ x : ℝ≥0∞)^n ∂μ) ≤
      (n.factorial : ℝ≥0∞) * (O : ℝ≥0∞)^n)
    (hcO : c*O < 1) :
    Integrable (fun x => Real.exp ((c : ℝ)*(Θ x : ℝ))) μ ∧
      (∫ x, Real.exp ((c : ℝ)*(Θ x : ℝ)) ∂μ) ≤ (1-(c : ℝ)*(O : ℝ))⁻¹ := by
  let e := fun x => Real.exp ((c : ℝ)*(Θ x : ℝ))
  let R := (1-(c : ℝ)*(O : ℝ))⁻¹
  have hMom' (n : ℕ) :
      (∫⁻ x, (Θ x : ℝ≥0∞)^n ∂μ) ≤ 1*(n.factorial : ℝ≥0∞)*(O : ℝ≥0∞)^n := by
    simpa only [one_mul] using hMom n
  have h := lintegral_pow_exp_le_of_factorial_moment_bound μ Θ hΘ O c 1 hMom' 0
  simp only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,zero_add,pow_one] at h
  have hcOℝ : (c : ℝ)*(O : ℝ) < 1 := by exact_mod_cast hcO
  have hRpos : 0 < R := inv_pos.mpr (sub_pos.mpr hcOℝ)
  have hR : ENNReal.ofReal R = (1-(c : ℝ≥0∞)*(O : ℝ≥0∞))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (sub_pos.mpr hcOℝ),ENNReal.ofReal_sub _ (by positivity)]
    simp [ENNReal.ofReal_mul (show (0 : ℝ) ≤ c by exact c.coe_nonneg)]
  have hBound : (∫⁻ x, ENNReal.ofReal (e x) ∂μ) ≤ ENNReal.ofReal R :=
    h.trans_eq hR.symm
  have heM : Measurable e := Real.measurable_exp.comp (hΘ.coe_nnreal_real.const_mul (c : ℝ))
  have he₀ : 0 ≤ᵐ[μ] e := ae_of_all _ fun _ => Real.exp_nonneg _
  have heI : Integrable e μ := by
    refine ⟨heM.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm,lintegral_enorm_of_ae_nonneg he₀]
    exact hBound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨heI, (ENNReal.ofReal_le_ofReal_iff hRpos.le).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal heI he₀]

/-- The factorial estimate for an actual continuous-path occupation
applies to the finite real time integral on the same strike band. -/
theorem exists_closedBandOccupation_factorial_budget
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ (inferInstance : MeasurableSpace Ω))
    (X V : ℝ → Ω → ℝ) (hX : Measurable (Function.uncurry X))
    (hV : Measurable (Function.uncurry V))
    (hXad : ∀ t, Measurable[ℱ t] (X t)) (hVad : ∀ t, Measurable[ℱ t] (V t))
    (hXC : ∀ w, Continuous (fun t => X t w)) (hVC : ∀ w, Continuous (fun t => V t w))
    (hV₀ : ∀ t w, 0 ≤ V t w)
    {a b s T : ℝ} (hab : a ≤ b) (hST : s ≤ T) (c : ℝ≥0)
    (hSmoothBudget : ∀ (g : ℝ → ℝ), Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      ∀ t ≤ T, ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        (∫⁻ w in A, ENNReal.ofReal (∫ u in t..T, V u w*g (X u w)) ∂μ)
          ≤ ENNReal.ofReal ((c : ℝ)*∫ x, g x)*μ A) :
    ∃ Θ : Ω → ℝ≥0, Measurable Θ ∧
      (∀ w, (Θ w : ℝ) =
        ∫ t in Icc s T ∩ (fun u => X u w) ⁻¹' Icc a b, V t w) ∧
      ∀ n : ℕ, (∫⁻ w, (Θ w : ℝ≥0∞)^n ∂μ) ≤
        (n.factorial : ℝ≥0∞)*(ENNReal.ofReal ((c : ℝ)*(b-a)))^n := by
  let G := fun t w => V t w*(Icc a b).indicator (fun _ : ℝ => (1 : ℝ)) (X t w)
  let Θenn := fun w => ∫⁻ t in Icc s T, ENNReal.ofReal (G t w)
  let Θ := fun w => (Θenn w).toNNReal
  have hG : Measurable (Function.uncurry G) :=
    hV.mul ((measurable_const.indicator measurableSet_Icc).comp hX)
  have hMeas : Measurable Θenn := by
    have hm : Measurable (fun p : Ω × ℝ => ENNReal.ofReal (G p.2 p.1)) :=
      hG.ennreal_ofReal.comp measurable_swap
    exact hm.lintegral_prod_right' (ν := volume.restrict (Icc s T))
  have hIdent (w : Ω) :
      Θenn w = ENNReal.ofReal (∫ t in Icc s T ∩ (fun u => X u w) ⁻¹' Icc a b, V t w) := by
    let E := (fun u => X u w) ⁻¹' Icc a b
    have hE : MeasurableSet E := (hXC w).measurable measurableSet_Icc
    have hPt (t : ℝ) : G t w = E.indicator (fun u => V u w) t := by
      by_cases ht : X t w ∈ Icc a b
      · rw [show G t w = V t w * _ from rfl, indicator_of_mem ht,
          indicator_of_mem (show t ∈ E from ht),mul_one]
      · rw [show G t w = V t w * _ from rfl, indicator_of_notMem ht,
          indicator_of_notMem (show t ∉ E from ht),mul_zero]
    have hIV : Integrable (fun u => V u w) (volume.restrict (Icc s T)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hST (by simp)).1
        ((hVC w).intervalIntegrable _ _)
    have hI : Integrable (fun u => G u w) (volume.restrict (Icc s T)) := by
      simpa only [hPt] using hIV.indicator hE
    have hG₀ : 0 ≤ᵐ[volume.restrict (Icc s T)] fun u => G u w := ae_of_all _ fun u => by
      change 0 ≤ G u w
      rw [hPt]
      exact indicator_nonneg (fun z _ => hV₀ z w) u
    dsimp only [Θenn]
    rw [← ofReal_integral_eq_lintegral_ofReal hI hG₀]
    simp_rw [hPt]
    rw [integral_indicator hE,Measure.restrict_restrict hE,inter_comm]
  have hFin (w : Ω) : Θenn w ≠ ∞ := by rw [hIdent]; exact ENNReal.ofReal_ne_top
  have hCoerce (w : Ω) : (Θ w : ℝ≥0∞) = Θenn w :=
    ENNReal.coe_toNNReal (hFin w)
  refine ⟨Θ,hMeas.ennreal_toNNReal,fun w => ?_, fun n => ?_⟩
  · have hw := congrArg ENNReal.toReal (hIdent w)
    simpa only [Θ, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_ofReal (integral_nonneg fun t => hV₀ t w)] using hw
  · have h := lintegral_closedInterval_occupation_pow_le_factorial μ ℱ X V hX hV hXad
      hVad hXC hVC hV₀ hab T c.coe_nonneg hSmoothBudget n s hST Set.univ MeasurableSet.univ
    simpa only [hCoerce,Θenn,G,Measure.restrict_univ, measure_univ,one_mul] using h

/-- An occupation bound controls positive and inverse moments of a
stochastic-exponential multiplier on one physical path. The sign of
the moment is carried by ε. Only the exponential of the localized
occupation is used for the quadratic-variation budget. -/
theorem integral_stochasticExponential_le_of_occupation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M Q G Θ : Ω → ℝ)
    (hM : AEStronglyMeasurable M μ) (hQ : AEStronglyMeasurable Q μ)
    (hG : AEStronglyMeasurable G μ) (hΘ : AEStronglyMeasurable Θ μ)
    {ε p B D : ℝ} (hε : |ε| ≤ 1) (hp : 0 ≤ p)
    (hBudget : ∀ᵐ x ∂μ, 0 ≤ Θ x ∧ |G x| ≤ B*Θ x ∧ 0 ≤ Q x ∧ Q x ≤ D*Θ x)
    (hExp : Integrable (fun x => exp (2*(ε*p)*M x-2*(ε*p)^2*Q x)) μ)
    (hUnit : (∫ x, exp (2*(ε*p)*M x-2*(ε*p)^2*Q x) ∂μ) ≤ 1) :
    let c := 2*p*B + (2*p^2+p)*D
    Integrable (fun x => exp (c*Θ x)) μ →
      Integrable (fun x => exp (ε*p*(M x+G x-Q x/2))) μ ∧
      (∫ x, exp (ε*p*(M x+G x-Q x/2)) ∂μ) ≤ √(∫ x, exp (c*Θ x) ∂μ) := by
  intro c hOcc
  let u := fun x => exp (ε*p*M x-(ε*p)^2*Q x)
  let v := fun x => exp (c*Θ x/2)
  let f := fun x => exp (ε*p*(M x+G x-Q x/2))
  have huM : AEStronglyMeasurable u μ :=
    continuous_exp.comp_aestronglyMeasurable
      ((hM.const_mul (ε*p)).sub (hQ.const_mul ((ε*p)^2)))
  have hvM : AEStronglyMeasurable v μ :=
    continuous_exp.comp_aestronglyMeasurable
      (by simpa only [div_eq_mul_inv] using (hΘ.const_mul c).mul_const ((2 : ℝ)⁻¹))
  have huSq (x : Ω) : u x ^ 2 = exp (2*(ε*p)*M x-2*(ε*p)^2*Q x) := by
    rw [show u x = exp (ε*p*M x-(ε*p)^2*Q x) from rfl,pow_two,← exp_add]
    congr 1
    ring
  have hvSq (x : Ω) : v x ^ 2 = exp (c*Θ x) := by
    rw [show v x = exp (c*Θ x/2) from rfl,pow_two,← exp_add]
    congr 1
    ring
  have hu := (memLp_two_iff_integrable_sq huM).mpr (by simpa only [huSq] using hExp)
  have hv := (memLp_two_iff_integrable_sq hvM).mpr (by simpa only [hvSq] using hOcc)
  have hefSq : ε^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hε 2
  have hq : (ε*p)^2-ε*p/2 ≤ p^2+p/2 := by
    have he : -ε ≤ 1 := (neg_le_abs _).trans hε
    have he₁ := mul_le_mul_of_nonneg_right hefSq (sq_nonneg p)
    have he₂ := mul_le_mul_of_nonneg_right he hp
    nlinarith only [he₁,he₂]
  have hDom : ∀ᵐ x ∂μ, f x ≤ u x*v x := by
    filter_upwards [hBudget] with x hx
    have hG₀ : ε*p*G x ≤ p*B*Θ x := by
      have h₁ := le_abs_self (ε*p*G x)
      rw [abs_mul,abs_mul,abs_of_nonneg hp] at h₁
      calc
        _ ≤ |ε| * p * |G x| := h₁
        _ ≤ 1 * p * |G x| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε hp) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left hx.2.1 hp
    have hQ₀ : ((ε*p)^2-ε*p/2)*Q x ≤ (p^2+p/2)*D*Θ x :=
      (mul_le_mul_of_nonneg_right hq hx.2.2.1).trans
        ((mul_le_mul_of_nonneg_left hx.2.2.2 (by positivity)).trans_eq (by ring))
    dsimp only [f,u,v]
    rw [← exp_add]
    apply exp_le_exp.mpr
    dsimp only [c]
    nlinarith only [hG₀,hQ₀]
  have hfM : AEStronglyMeasurable f μ := continuous_exp.comp_aestronglyMeasurable
    (by simpa only [div_eq_mul_inv, Pi.add_apply, Pi.sub_apply] using
      (((hM.add hG).sub (hQ.mul_const ((2 : ℝ)⁻¹))).const_mul (ε*p)))
  have huv := hu.integrable_mul hv
  have hf : Integrable f μ := huv.mono' hfM (hDom.mono fun x hx =>
    by
      change |exp (ε*p*(M x+G x-Q x/2))| ≤ u x * v x
      rwa [abs_of_pos (exp_pos _)])
  refine ⟨hf,(integral_mono_ae hf huv hDom).trans ?_⟩
  have hCS :
      (∫ x, u x*v x ∂μ) ≤ √(∫ x, u x^2 ∂μ) * √(∫ x, v x^2 ∂μ) := by
    simpa only [Real.rpow_two,Real.sqrt_eq_rpow,one_div] using
      integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := u) (g := v)
        Real.HolderConjugate.two_two
        (ae_of_all μ fun x => exp_nonneg (ε*p*M x-(ε*p)^2*Q x))
        (ae_of_all μ fun x => exp_nonneg (c*Θ x/2))
        (by simpa using hu) (by simpa using hv)
  simp only [huSq,hvSq] at hCS
  exact hCS.trans ((mul_le_mul_of_nonneg_right (show √(∫ x, exp (2*(ε*p)*M x-2*(ε*p)^2*Q x) ∂μ) ≤ 1 from
      (sqrt_le_sqrt hUnit).trans_eq sqrt_one)
    (sqrt_nonneg _)).trans_eq (one_mul _))

/-- Fatou transfers any common finite bound for nonnegative
localized variables to the physical limit, including integrability. -/
theorem integrable_nonnegative_of_ae_tendsto_of_integral_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℕ → Ω → ℝ) (f : Ω → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hF : ∀ n, Integrable (F n) μ) (hfM : AEStronglyMeasurable f μ)
    (hF₀ : ∀ n, 0 ≤ᵐ[μ] F n) (hf₀ : 0 ≤ᵐ[μ] f)
    (hLim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hBound : ∀ n, (∫ x, F n x ∂μ) ≤ R) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ R := by
  let G := fun n x => ENNReal.ofReal (F n x)
  have hLt : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (ENNReal.ofReal (f x))) :=
    hLim.mono fun _ hx => (ENNReal.continuous_ofReal.tendsto _).comp hx
  have hG (n : ℕ) : (∫⁻ x, G n x ∂μ) ≤ ENNReal.ofReal R := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hF n) (hF₀ n)]
    exact ENNReal.ofReal_le_ofReal (hBound n)
  have hFatou : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal R := calc
    _ = ∫⁻ x, liminf (fun n => G n x) atTop ∂μ :=
      lintegral_congr_ae (hLt.mono fun _ hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, G n x ∂μ) atTop :=
      lintegral_liminf_le' fun n => (hF n).aemeasurable.ennreal_ofReal
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal R) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall hG)
    _ = _ := liminf_const _
  have hfI : Integrable f μ := by
    refine ⟨hfM, ?_⟩
    rw [hasFiniteIntegral_iff_enorm,lintegral_enorm_of_ae_nonneg hf₀]
    exact hFatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfI, (ENNReal.ofReal_le_ofReal_iff hR).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hfI hf₀]

/-- A factorial occupation envelope provides the same explicit
bound on positive and inverse moments. For a drift budget B
and a diffusion-derivative budget d, take D = d². -/
theorem integral_stochasticExponential_le_of_factorial_occupation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M Q G : Ω → ℝ) (Θ : Ω → ℝ≥0) (hΘ : Measurable Θ)
    (hM : AEStronglyMeasurable M μ) (hQ : AEStronglyMeasurable Q μ)
    (hG : AEStronglyMeasurable G μ)
    {ε p B D : ℝ} (hε : |ε| ≤ 1) (hp : 0 ≤ p) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hBudget : ∀ᵐ x ∂μ, |G x| ≤ B*(Θ x : ℝ) ∧ 0 ≤ Q x ∧ Q x ≤ D*(Θ x : ℝ))
    (hExp : Integrable (fun x => Real.exp (2*(ε*p)*M x-2*(ε*p)^2*Q x)) μ)
    (hUnit : (∫ x, Real.exp (2*(ε*p)*M x-2*(ε*p)^2*Q x) ∂μ) ≤ 1)
    (O : ℝ≥0)
    (hMom : ∀ n : ℕ, (∫⁻ x, (Θ x : ℝ≥0∞)^n ∂μ) ≤
      (n.factorial : ℝ≥0∞)*(O : ℝ≥0∞)^n) :
    let c := 2*p*B + (2*p^2+p)*D
    c*(O : ℝ) < 1 →
      Integrable (fun x => Real.exp (ε*p*(M x+G x-Q x/2))) μ ∧
      (∫ x, Real.exp (ε*p*(M x+G x-Q x/2)) ∂μ) ≤ Real.sqrt ((1-c*(O : ℝ))⁻¹) := by
  intro c hc
  let cNN : ℝ≥0 := ⟨c, by dsimp only [c]; positivity⟩
  have hcNN : cNN*O < 1 := by exact_mod_cast hc
  obtain ⟨hI,hE⟩ := integrable_exp_occupation_and_le μ Θ hΘ O cNN hMom hcNN
  obtain ⟨hJ,hJbound⟩ :=
    integral_stochasticExponential_le_of_occupation μ M Q G (fun x => (Θ x : ℝ))
      hM hQ hG hΘ.coe_nnreal_real.aestronglyMeasurable hε hp
      (hBudget.mono fun x hx => ⟨(Θ x).coe_nonneg,hx⟩) hExp hUnit hI
  exact ⟨hJ,hJbound.trans (Real.sqrt_le_sqrt hE)⟩

end DufetelleMath.Probability

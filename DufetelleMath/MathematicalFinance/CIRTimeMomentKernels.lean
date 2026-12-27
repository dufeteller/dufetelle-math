/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.MarkedItoChronologicalCovariance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Moments of a CIR factor represented by its integrating factor. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance
open LSV

/-- The conditional mean of a CIR factor given by its mild equation.
The initial value is the long-run mean. -/
theorem condExp_cir_mild {d : OriginalLSVCoefficientValues}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) mΩ} {J : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : Martingale J ℱ μ) (Y : Icc (0 : ℝ) d.T → Ω → ℝ) (κ θ : ℝ)
    (hMild : ∀ s, Y s =ᵐ[μ] fun ω => θ + Real.exp (-κ*s.1) * J s ω)
    {s t : Icc (0 : ℝ) d.T} (hst : s ≤ t) :
    μ[Y t | ℱ s] =ᵐ[μ] fun ω => θ + Real.exp (-κ*(t.1-s.1)) * (Y s ω-θ) := by
  let c := Real.exp (-κ*t.1)
  have hc : Integrable (fun ω : Ω => θ) μ := integrable_const _
  have hI : Integrable (fun ω => c * J t ω) μ := (hJ.integrable t).const_mul _
  have hE := condExp_congr_ae (m := ℱ s) (hMild t)
  have hAdd := condExp_add (m := ℱ s) hc hI
  have hScale := condExp_smul c (J t) (ℱ s) (μ := μ)
  have hConst := condExp_const (m := ℱ s) (μ := μ) (ℱ.le s) θ
  refine hE.trans (hAdd.trans ?_)
  filter_upwards [hScale,hJ.condExp_ae_eq hst,hMild s] with ω hs hω hy
  have hEq : Real.exp (-κ*(t.1-s.1)) * Real.exp (-κ*s.1) = c := by
    rw [← Real.exp_add]
    unfold c
    congr 1
    ring
  change (μ[(fun _ : Ω => θ) | ℱ s]) ω + (μ[c • J t | ℱ s]) ω =
    θ + Real.exp (-κ*(t.1-s.1)) * (Y s ω-θ)
  rw [hConst, hs, Pi.smul_apply, smul_eq_mul, hω, hy, add_sub_cancel_left, ← mul_assoc, hEq]

/-- Every marginal of the mild CIR factor has mean θ when the
finite-energy driving martingale starts at zero. -/
theorem integral_cir_mild_eq_mean {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J) (hJM : Martingale J ℱ μ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (Y : Icc (0 : ℝ) d.T → Ω → ℝ) (κ θ : ℝ)
    (hMild : ∀ s, Y s =ᵐ[μ] fun ω => θ + Real.exp (-κ*s.1) * J s ω)
    (t : Icc (0 : ℝ) d.T) :
    (∫ ω, Y t ω ∂μ) = θ := by
  let z : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have h0 := finiteEnergyIto_initial_zero (hT := hT) hJ hW hQ hW₂
  have hm : (∫ ω, J t ω ∂μ) = 0 := by
    calc
      _ = ∫ ω, J z ω ∂μ := (integral_condExp (f := J t) (ℱ.le z)).symm.trans
        (integral_congr_ae (hJM.condExp_ae_eq (show z ≤ t from t.2.1)))
      _ = 0 := (integral_congr_ae h0).trans (integral_zero Ω ℝ)
  rw [integral_congr_ae (hMild t),
    integral_add (f := fun _ => θ) (g := fun ω => Real.exp (-κ*t.1) * J t ω)
      (integrable_const _) ((hJM.integrable t).const_mul _),
    integral_const_mul, hm, mul_zero, add_zero, integral_const, probReal_univ, one_smul]

private theorem integral_exp_rate {a t : ℝ} (ha : a ≠ 0) (ht : 0 ≤ t) :
    (∫ r in 0..t, Real.exp (a*r)) = (Real.exp (a*t)-1)/a := by
  let G := fun r => Real.exp (a*r)/a
  have hDeriv (r : ℝ) : HasDerivAt G (Real.exp (a*r)) r := by
    have hh := ((Real.hasDerivAt_exp (a*r)).comp r ((hasDerivAt_id r).const_mul a)).div_const a
    change HasDerivAt G (Real.exp (a*r) * (a*1) / a) r at hh
    convert hh using 1
    field_simp [ha]
  have hCont : Continuous G := by dsimp only [G]; fun_prop
  have hIntegrable : IntervalIntegrable (fun r => Real.exp (a*r)) volume 0 t :=
    (show Continuous (fun r => Real.exp (a*r)) from by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hCont.continuousOn
    (fun r _ => hDeriv r) hIntegrable]
  dsimp only [G]
  rw [mul_zero,Real.exp_zero,sub_div]

/-- The covariance of the two mild CIR factor values has the exact
Heston time kernel. The integrand of the integrating-factor martingale
is the physical CIR square-root coefficient. -/
theorem integral_cir_mild_centered_covariance {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J) (hJM : Martingale J ℱ μ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (Y : Icc (0 : ℝ) d.T → Ω → ℝ) {κ : ℝ} (hκ : 0 < κ) (θ ξ : ℝ)
    (hMild : ∀ s, Y s =ᵐ[μ] fun ω => θ + Real.exp (-κ*s.1) * J s ω)
    (hPos : ∀ s, ∀ᵐ ω ∂μ, 0 ≤ Y s ω)
    (hF : ∀ r (hr : r ∈ Icc 0 d.T), F r =ᵐ[μ] fun ω =>
      ξ * Real.exp (κ*r) * Real.sqrt (Y ⟨r,hr⟩ ω))
    {s t : Icc (0 : ℝ) d.T} (hst : s ≤ t) :
    (∫ ω, (Y s ω-θ) * (Y t ω-θ) ∂μ) =
      Real.exp (-κ*(t.1-s.1)) * (θ*ξ^2*(1-Real.exp (-2*κ*s.1))/(2*κ)) := by
  have hPrefix := timeLaw_memLp_prefix μ d.T s.1 s.2.2 F hJ.integrand_memLp
  have hTime : (∫ ω, (J s ω)^2 ∂μ) =
      θ*ξ^2 * ((Real.exp (2*κ*s.1)-1)/(2*κ)) := by
    rw [hJ.isometry (hT := hT) hW hQ hW₂ s,
      integral_integral_swap (f := fun ω r => (F r ω)^2) hPrefix.integrable_sq,
      ← integral_exp_rate (a := 2*κ) (by exact mul_ne_zero (by norm_num) hκ.ne') s.2.1,
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le s.2.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    let u : Icc (0 : ℝ) d.T := ⟨r,hr.1.le,hr.2.trans s.2.2⟩
    have hMean := integral_cir_mild_eq_mean (hT := hT) hJ hJM hW hQ hW₂ Y κ θ hMild u
    calc
      _ = ∫ ω, (ξ^2*Real.exp (2*κ*r)) * Y u ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [hF r u.2,hPos u] with ω hω hY
        rw [hω, mul_pow, mul_pow, Real.sq_sqrt hY,
          show Real.exp (κ*r)^2 = Real.exp (2*κ*r) by rw [pow_two, ← Real.exp_add]; congr 1; ring]
      _ = _ := by rw [integral_const_mul, hMean]; ring
  have hm : (∫ ω, J s ω * J t ω ∂μ) = ∫ ω, (J s ω)^2 ∂μ := by
    simp_rw [mul_comm (J s _), sq]
    exact integral_martingale_mul_measurable_at hJM hst (hJM.stronglyMeasurable s)
      (hJ.integral_memLp s) (hJ.integral_memLp t)
  have he : (∫ ω, (Y s ω-θ) * (Y t ω-θ) ∂μ) =
      (Real.exp (-κ*s.1)*Real.exp (-κ*t.1)) * (∫ ω, J s ω * J t ω ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hMild s,hMild t] with ω hs ht
    rw [hs,ht]
    ring
  rw [he,hm,hTime]
  have hES : Real.exp (-κ*s.1) * Real.exp (-κ*t.1) =
      Real.exp (-κ*(t.1-s.1)) * Real.exp (-2*κ*s.1) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hOne : Real.exp (-2*κ*s.1) * Real.exp (2*κ*s.1) = 1 := by
    rw [← Real.exp_add, show -2*κ*s.1+2*κ*s.1 = 0 by ring, Real.exp_zero]
  rw [hES]
  calc
    _ = Real.exp (-κ*(t.1-s.1)) * (θ*ξ^2*
      (Real.exp (-2*κ*s.1) * Real.exp (2*κ*s.1) - Real.exp (-2*κ*s.1))/(2*κ)) := by ring
    _ = _ := by rw [hOne]

/-- The factor half-moment and crossed kernel of the mild Heston CIR
factor. The crossed integrand has its physical coefficient
`ξ exp(-κ(t-s)) √Y_s`. -/
theorem cir_mild_priceKernels {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J) (hJM : Martingale J ℱ μ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (Y : Icc (0 : ℝ) d.T → Ω → ℝ) {κ : ℝ} (hκ : 0 < κ) (θ ξ ρ : ℝ)
    (hMild : ∀ s, Y s =ᵐ[μ] fun ω => θ + Real.exp (-κ*s.1) * J s ω)
    (hPos : ∀ s, ∀ᵐ ω ∂μ, 0 ≤ Y s ω)
    (hF : ∀ r (hr : r ∈ Icc 0 d.T), F r =ᵐ[μ] fun ω =>
      ξ * Real.exp (κ*r) * Real.sqrt (Y ⟨r,hr⟩ ω))
    {s t : Icc (0 : ℝ) d.T} (hst : s ≤ t) :
    let w := Real.exp (-κ*(t.1-s.1))
    (∫ ω, Y s ω * Y t ω ∂μ)/2 =
      (θ^2+w*(θ*ξ^2*(1-Real.exp (-2*κ*s.1))/(2*κ)))/2 ∧
    -ρ * (∫ ω, Real.sqrt (Y s ω) * (ξ * w * Real.sqrt (Y s ω)) ∂μ) = -ρ*ξ*θ*w := by
  let w := Real.exp (-κ*(t.1-s.1))
  have hm (r : Icc (0 : ℝ) d.T) : (∫ ω, Y r ω ∂μ) = θ :=
    integral_cir_mild_eq_mean (hT := hT) hJ hJM hW hQ hW₂ Y κ θ hMild r
  have hY₂ (r : Icc (0 : ℝ) d.T) : MemLp (Y r) 2 μ :=
    ((memLp_const θ).add ((hJ.integral_memLp r).const_mul (Real.exp (-κ*r.1)))).ae_eq
      (hMild r).symm
  have hc := integral_cir_mild_centered_covariance (hT := hT) hJ hJM hW hQ hW₂
    Y hκ θ ξ hMild hPos hF hst
  refine ⟨?_,?_⟩
  · have hExpand (ω : Ω) : Y s ω * Y t ω =
        (Y s ω-θ) * (Y t ω-θ) + θ*Y s ω + θ*Y t ω - θ^2 := by ring
    simp_rw [hExpand]
    have hsI : Integrable (fun ω => θ*Y s ω) μ :=
      ((hY₂ s).integrable one_le_two).const_mul θ
    have htI : Integrable (fun ω => θ*Y t ω) μ :=
      ((hY₂ t).integrable one_le_two).const_mul θ
    have hC : Integrable (fun ω => (Y s ω-θ) * (Y t ω-θ)) μ :=
      ((hY₂ s).sub (memLp_const θ)).integrable_mul ((hY₂ t).sub (memLp_const θ))
    rw [integral_sub (f := fun ω => (Y s ω-θ) * (Y t ω-θ) + θ*Y s ω + θ*Y t ω)
      (g := fun _ => θ^2) ((hC.add hsI).add htI) (integrable_const _),
      integral_add (f := fun ω => (Y s ω-θ) * (Y t ω-θ) + θ*Y s ω)
        (g := fun ω => θ*Y t ω) (hC.add hsI) htI,
      integral_add (f := fun ω => (Y s ω-θ) * (Y t ω-θ)) (g := fun ω => θ*Y s ω) hC hsI,
      integral_const_mul, integral_const_mul, hm s, hm t, hc, integral_const, probReal_univ, one_smul]
    ring
  · have he : (∫ ω, Real.sqrt (Y s ω) * (ξ*w*Real.sqrt (Y s ω)) ∂μ) =
        ξ*w * (∫ ω, Y s ω ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hPos s] with ω hω
      calc
        _ = ξ*w*(Real.sqrt (Y s ω))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hω]
    rw [he,hm s]
    ring

end DufetelleMath.MathematicalFinance

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedItoCovariance
import LSV.OrthogonalFiniteEnergyIto
import Foundations.Analysis.BochnerL2Representation
import DufetelleMath.MathematicalFinance.OrderedSquarePriceKernels
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Chronological covariance of the log-return martingale with a factor value. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance
open LSV DufetelleMath.Analysis

/-- A square-integrable test at an earlier time pairs with a martingale
through its value at that earlier time. -/
theorem integral_martingale_mul_measurable_at
    {Ω T : Type*} [mΩ : MeasurableSpace Ω] [Preorder T]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration T mΩ}
    {J : T → Ω → ℝ} (hJ : Martingale J ℱ μ) {s t : T} (hst : s ≤ t)
    {V : Ω → ℝ} (hV : StronglyMeasurable[ℱ s] V)
    (hV₂ : MemLp V 2 μ) (hJt : MemLp (J t) 2 μ) :
    (∫ ω, J t ω * V ω ∂μ) = ∫ ω, J s ω * V ω ∂μ := by
  change (∫ ω, ((J t) * V) ω ∂μ) = _
  rw [← integral_condExp (f := J t * V) (ℱ.le s)]
  apply integral_congr_ae
  filter_upwards [condExp_mul_of_stronglyMeasurable_right hV (hJt.integrable_mul hV₂)
    (hJ.integrable t), hJ.condExp_ae_eq hst] with ω hw hc
  change (μ[J t * V | ℱ s]) ω = (μ[J t | ℱ s]) ω * V ω at hw
  rw [hw, hc]

/-- The finite-energy stochastic integral starts at zero almost surely. -/
theorem finiteEnergyIto_initial_zero
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2 - t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) :
    J ⟨0, le_rfl, hT.le⟩ =ᵐ[μ] 0 := by
  let z : Icc (0 : ℝ) d.T := ⟨0, le_rfl, hT.le⟩
  have h := hJ.isometry (hT := hT) hW hQ hW₂ z
  change (∫ ω, (J z ω)^2 ∂μ) = ∫ ω, (∫ τ in Ioc (0 : ℝ) 0, (F τ ω)^2) ∂μ at h
  simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure, integral_zero] at h
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg (J z ω))
    (hJ.integral_memLp z).integrable_sq).mp h
  exact hae.mono fun ω hω => sq_eq_zero_iff.mp hω

private theorem integral_mul_zero_of_ae_zero_left
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {J A : Ω → ℝ}
    (hJ : J =ᵐ[μ] 0) : (∫ ω, J ω * A ω ∂μ) = 0 := by
  calc
    _ = ∫ _ : Ω, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hJ] with ω hω
      rw [show J ω = 0 from hω, zero_mul]
    _ = 0 := integral_zero Ω ℝ

private theorem integral_martingale_mul_factor_split
    {Ω T : Type*} [mΩ : MeasurableSpace Ω] [Preorder T]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration T mΩ}
    {J : T → Ω → ℝ} (hJ : Martingale J ℱ μ) {z s u : T}
    (hzs : z ≤ s) (hsu : s ≤ u) (hJz : J z =ᵐ[μ] 0)
    (hJs : MemLp (J s) 2 μ) (hJu : MemLp (J u) 2 μ)
    {A V X : Ω → ℝ} (hA : StronglyMeasurable[ℱ z] A) (hV : StronglyMeasurable[ℱ s] V)
    (hA₂ : MemLp A 2 μ) (hV₂ : MemLp V 2 μ) (hX₂ : MemLp X 2 μ)
    (hRep : V =ᵐ[μ] A + X) :
    (∫ ω, J u ω * V ω ∂μ) = ∫ ω, J s ω * X ω ∂μ := by
  have hZero : (∫ ω, J s ω * A ω ∂μ) = 0 :=
    (integral_martingale_mul_measurable_at hJ hzs hA hA₂ hJs).trans
      (integral_mul_zero_of_ae_zero_left hJz)
  have hRep' : (∫ ω, J s ω * V ω ∂μ) = ∫ ω, J s ω * (A ω + X ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hRep] with ω hω
    exact congrArg (J s ω * ·) hω
  rw [integral_martingale_mul_measurable_at hJ hsu hV hV₂ hJu, hRep']
  simp_rw [mul_add]
  rw [integral_add (f := fun ω => J s ω * A ω) (g := fun ω => J s ω * X ω)
    (hJs.integrable_mul hA₂) (hJs.integrable_mul hX₂), hZero, zero_add]

/-- A square-integrable factor value with an initial contribution and
a stochastic representation against the same Brownian driver only
pairs with the part of the price martingale before its observation. -/
theorem integral_finiteEnergyIto_mul_factor_eq_chronological
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F L : ℝ → Ω → ℝ}
    {J K : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W L K) (hJM : Martingale J ℱ μ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2 - t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) {s u : Icc (0 : ℝ) d.T} (hsu : s ≤ u)
    {A V : Ω → ℝ} (hA : StronglyMeasurable[ℱ ⟨0, le_rfl, hT.le⟩] A)
    (hV : StronglyMeasurable[ℱ s] V) (hA₂ : MemLp A 2 μ) (hV₂ : MemLp V 2 μ)
    (hRep : V =ᵐ[μ] A + K s) :
    (∫ ω, J u ω * V ω ∂μ) = ∫ τ in Ioc 0 s.1, ∫ ω, F τ ω * L τ ω ∂μ := by
  rw [integral_martingale_mul_factor_split hJM (show (⟨0, le_rfl, hT.le⟩ : Icc (0 : ℝ) d.T) ≤ s
    from s.2.1) hsu (finiteEnergyIto_initial_zero (hT := hT) hJ hW hQ hW₂)
    (hJ.integral_memLp s) (hJ.integral_memLp u) hA hV hA₂ hV₂ (hK.integral_memLp s) hRep]
  have hF := timeLaw_memLp_prefix μ d.T s.1 s.2.2 F hJ.integrand_memLp
  have hL := timeLaw_memLp_prefix μ d.T s.1 s.2.2 L hK.integrand_memLp
  exact (hJ.covariance_identity (hT := hT) hK hW hQ hW₂ s).trans
    (integral_integral_swap (f := fun ω τ => F τ ω * L τ ω) (hF.integrable_mul hL))

/-- The orthogonal martingale leg makes no contribution when its product
with the factor's representing martingale is a martingale. This retains
a random initial factor value and a later terminal time of the return. -/
theorem integral_orthogonal_martingale_mul_factor_zero
    {Ω T : Type*} [mΩ : MeasurableSpace Ω] [Preorder T]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration T mΩ}
    {J K : T → Ω → ℝ} (hJ : Martingale J ℱ μ)
    (hOrth : Martingale (fun t ω => J t ω * K t ω) ℱ μ)
    {z s u : T} (hzs : z ≤ s) (hsu : s ≤ u) (hJz : J z =ᵐ[μ] 0)
    (hJs : MemLp (J s) 2 μ) (hJu : MemLp (J u) 2 μ)
    {A V : Ω → ℝ} (hA : StronglyMeasurable[ℱ z] A) (hV : StronglyMeasurable[ℱ s] V)
    (hA₂ : MemLp A 2 μ) (hV₂ : MemLp V 2 μ) (hK₂ : MemLp (K s) 2 μ)
    (hRep : V =ᵐ[μ] A + K s) : (∫ ω, J u ω * V ω ∂μ) = 0 := by
  rw [integral_martingale_mul_factor_split hJ hzs hsu hJz hJs hJu hA hV hA₂ hV₂ hK₂ hRep]
  exact ((integral_condExp (f := fun ω => J s ω * K s ω) (ℱ.le z)).symm.trans
    (integral_congr_ae (hOrth.condExp_ae_eq hzs))).trans (integral_mul_zero_of_ae_zero_left hJz)

/-- The factor-pairing identity for a marked two-driver return. The
orthogonal leg drops out by the product martingale property. The signed
kernel is the finite-energy covariance with the factor representation. -/
theorem integral_markedIto_mul_factor_eq_kernel
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W Wperp : Icc (0 : ℝ) d.T → Ω → ℝ} {F L Fperp : ℝ → Ω → ℝ}
    {J K Z : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W L K) (hJM : Martingale J ℱ μ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2 - t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) {s u : Icc (0 : ℝ) d.T} (hsu : s ≤ u)
    (hZ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ Wperp Fperp Z)
    (hZa : StronglyAdapted ℱ Z) (hKa : StronglyAdapted ℱ K)
    (hWperp : Martingale Wperp ℱ μ)
    (hQperp : Martingale (fun t ω => (Wperp t ω)^2 - t.1) ℱ μ)
    (hWZ : Martingale (fun t ω => Wperp t ω * W t ω) ℱ μ)
    (hWperp₂ : ∀ t, MemLp (Wperp t) 2 μ)
    {A V : Ω → ℝ} (hA : StronglyMeasurable[ℱ ⟨0, le_rfl, hT.le⟩] A)
    (hV : StronglyMeasurable[ℱ s] V) (hA₂ : MemLp A 2 μ) (hV₂ : MemLp V 2 μ)
    (hRep : V =ᵐ[μ] A + K s) (ρ : ℝ) (g b : ℝ → ℝ) (factor : ℝ → Ω → ℝ)
    (hF : ∀ τ, F τ =ᵐ[μ] fun ω => (g τ * Real.sqrt (b τ)) * Real.sqrt (factor τ ω)) :
    (∫ ω, (ρ * J u ω + Real.sqrt (1-ρ^2) * Z u ω) * (g s.1 * b s.1 * V ω) ∂μ) =
      -(∫ τ in Ioc 0 s.1, g τ * g s.1 * b s.1 *
        (-ρ * ∫ ω, Real.sqrt (factor τ ω) * L τ ω ∂μ) * Real.sqrt (b τ)) := by
  have hSame := integral_finiteEnergyIto_mul_factor_eq_chronological (hT := hT)
    hJ hK hJM hW hQ hW₂ hsu hA hV hA₂ hV₂ hRep
  have hOrth := hZ.product_martingale_of_driver_product (hT := hT)
    hK hZa hKa hWperp hW hWZ hWperp₂ hW₂
  have hOther := integral_orthogonal_martingale_mul_factor_zero
    (hZ.martingale (hT := hT) hZa hWperp hWperp₂) hOrth
    (show (⟨0, le_rfl, hT.le⟩ : Icc (0 : ℝ) d.T) ≤ s from s.2.1) hsu
    (finiteEnergyIto_initial_zero (hT := hT) hZ hWperp hQperp hWperp₂)
    (hZ.integral_memLp s) (hZ.integral_memLp u) hA hV hA₂ hV₂ (hK.integral_memLp s) hRep
  have hJp : Integrable (fun ω => J u ω * V ω) μ := (hJ.integral_memLp u).integrable_mul hV₂
  have hZp : Integrable (fun ω => Z u ω * V ω) μ := (hZ.integral_memLp u).integrable_mul hV₂
  have hReorder (ω : Ω) : (ρ * J u ω + Real.sqrt (1-ρ^2) * Z u ω) * (g s.1 * b s.1 * V ω) =
      (ρ * (g s.1 * b s.1)) * (J u ω * V ω) +
        (Real.sqrt (1-ρ^2) * (g s.1 * b s.1)) * (Z u ω * V ω) := by ring
  simp_rw [hReorder]
  rw [integral_add (hJp.const_mul _) (hZp.const_mul _), integral_const_mul, integral_const_mul,
    hSame, hOther, mul_zero, add_zero, ← integral_const_mul, ← integral_neg]
  apply integral_congr_ae
  refine ae_of_all _ fun τ => ?_
  have hθ : (∫ ω, F τ ω * L τ ω ∂μ) =
      (g τ * Real.sqrt (b τ)) * (∫ ω, Real.sqrt (factor τ ω) * L τ ω ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hF τ] with ω hω
    rw [hω, mul_assoc]
  dsimp only
  rw [hθ]
  ring

/-- The diagonal term of the marked two-driver return satisfies the
isometry with variance weight `g² b m`. Both Itô legs use the same
integrand, and the product martingale of the drivers passes to that of
their integrals. -/
theorem integral_sq_markedIto_eq_diagonal
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W Wperp : Icc (0 : ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J Z : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hZ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ Wperp F Z)
    (hJa : StronglyAdapted ℱ J) (hZa : StronglyAdapted ℱ Z)
    (hW : Martingale W ℱ μ) (hWperp : Martingale Wperp ℱ μ)
    (hWZ : Martingale (fun t ω => W t ω * Wperp t ω) ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2 - t.1) ℱ μ)
    (hQperp : Martingale (fun t ω => (Wperp t ω)^2 - t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hWperp₂ : ∀ t, MemLp (Wperp t) 2 μ)
    (u : Icc (0 : ℝ) d.T) {ρ : ℝ} (hρ : ρ^2 ≤ 1) (g b : ℝ → ℝ)
    (factor : ℝ → Ω → ℝ) (hb : ∀ τ ∈ Ioc 0 u.1, 0 ≤ b τ)
    (hFactor : ∀ τ, ∀ᵐ ω ∂μ, 0 ≤ factor τ ω)
    (hF : ∀ τ, F τ =ᵐ[μ] fun ω => (g τ * Real.sqrt (b τ)) * Real.sqrt (factor τ ω)) :
    (∫ ω, (ρ * J u ω + Real.sqrt (1-ρ^2) * Z u ω)^2 ∂μ) =
      ∫ τ in Ioc 0 u.1, (g τ)^2 * b τ * (∫ ω, factor τ ω ∂μ) := by
  let z : Icc (0 : ℝ) d.T := ⟨0, le_rfl, hT.le⟩
  have hProd := hJ.product_martingale_of_driver_product (hT := hT)
    hZ hJa hZa hW hWperp hWZ hW₂ hWperp₂
  have hZero : (∫ ω, J u ω * Z u ω ∂μ) = 0 :=
    ((integral_condExp (f := fun ω => J u ω * Z u ω) (ℱ.le z)).symm.trans
      (integral_congr_ae (hProd.condExp_ae_eq (show z ≤ u from u.2.1)))).trans
        (integral_mul_zero_of_ae_zero_left (finiteEnergyIto_initial_zero (hT := hT) hJ hW hQ hW₂))
  let a := Real.sqrt (1-ρ^2)
  have he (ω : Ω) : (ρ * J u ω + a * Z u ω)^2 =
      ρ^2 * (J u ω)^2 + (2 * ρ * a) * (J u ω * Z u ω) + a^2 * (Z u ω)^2 := by ring
  change (∫ ω, (ρ * J u ω + a * Z u ω)^2 ∂μ) = _
  simp_rw [he]
  have hJp : Integrable (fun ω => (J u ω)^2) μ := (hJ.integral_memLp u).integrable_sq
  have hZp : Integrable (fun ω => (Z u ω)^2) μ := (hZ.integral_memLp u).integrable_sq
  have hCross : Integrable (fun ω => J u ω * Z u ω) μ :=
    (hJ.integral_memLp u).integrable_mul (hZ.integral_memLp u)
  have hUnit : ρ^2 + a^2 = 1 := by
    rw [show a^2 = 1-ρ^2 from Real.sq_sqrt (sub_nonneg.mpr hρ)]
    ring
  rw [integral_add (f := fun ω => ρ^2 * (J u ω)^2 + (2 * ρ * a) * (J u ω * Z u ω))
    (g := fun ω => a^2 * (Z u ω)^2)
    ((hJp.const_mul _).add (hCross.const_mul _)) (hZp.const_mul _),
    integral_add (f := fun ω => ρ^2 * (J u ω)^2) (g := fun ω => (2 * ρ * a) * (J u ω * Z u ω))
      (hJp.const_mul _) (hCross.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hZero, mul_zero, add_zero,
    hJ.isometry (hT := hT) hW hQ hW₂, hZ.isometry (hT := hT) hWperp hQperp hWperp₂,
    ← add_mul, hUnit, one_mul]
  have hPrefix := timeLaw_memLp_prefix μ d.T u.1 u.2.2 F hJ.integrand_memLp
  rw [integral_integral_swap (f := fun ω τ => (F τ ω)^2) hPrefix.integrable_sq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hF τ, hFactor τ] with ω hω hωPos
  rw [hω, mul_pow, mul_pow, Real.sq_sqrt (hb τ hτ), Real.sq_sqrt hωPos]

/-- The expected square of the actual marked log return agrees with
the ordered kernel price. The Bochner drift represents the pathwise
time integral by its L² integrability and the time-law identification. -/
theorem integral_sq_markedReturn_eq_market_kernels
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [SFinite ν] [NullSingletonClass ν]
    (R : Ω → ℝ) (N : Lp ℝ 2 μ) (V : ℝ → Lp ℝ 2 μ)
    (g b m : ℝ → ℝ) (B₂ C : ℝ × ℝ → ℝ)
    (G : ℝ → Ω → ℝ) (hG : Integrable (fun t => (g t * b t) • V t) ν)
    (hGpath : Integrable (fun z : ℝ × Ω => G z.1 z.2) (ν.prod μ))
    (hRep : ∀ᵐ t ∂ν, ((g t * b t) • V t : Lp ℝ 2 μ) =ᵐ[μ] G t)
    (hPath : ∀ᵐ ω ∂μ, R ω = N ω - (∫ t, G t ω ∂ν)/2)
    (hB₂ : ∀ s t, (∫ ω, V s ω * V t ω ∂μ) = 2 * B₂ (s,t))
    (hN : (∫ ω, (N ω)^2 ∂μ) = ∫ t, (g t)^2 * b t * m t ∂ν)
    (hC : Integrable (fun z => g z.1 * g z.2 * b z.2 * C z * Real.sqrt (b z.1)) (ν.prod ν))
    (hCross : ∀ᵐ t ∂ν, (∫ ω, N ω * ((g t * b t) • V t : Lp ℝ 2 μ) ω ∂μ) =
      -∫ s in Iio t, g s * g t * b t * C (s,t) * Real.sqrt (b s) ∂ν) :
    (∫ ω, (R ω)^2 ∂μ) = (∫ t, (g t)^2 * b t * m t ∂ν) +
      ∫ z in {z : ℝ × ℝ | z.1 < z.2}, g z.1 * g z.2 * b z.2 *
        (B₂ z * b z.1 + C z * Real.sqrt (b z.1)) ∂ν.prod ν := by
  let I := ∫ t, (g t * b t) • V t ∂ν
  have hI : (I : Ω → ℝ) =ᵐ[μ] fun ω => ∫ t, G t ω ∂ν :=
    integral_L2_ae_eq_pathwise _ hG _ hGpath hRep
  have hRI : (fun ω => R ω) =ᵐ[μ] (N-(1/2:ℝ) • I : Lp ℝ 2 μ) := by
    filter_upwards [hPath, hI, Lp.coeFn_sub N ((1/2:ℝ) • I), Lp.coeFn_smul (1/2:ℝ) I] with ω hr hi hs hm
    rw [hr, show (N-(1/2:ℝ) • I : Lp ℝ 2 μ) ω = N ω - ((1/2:ℝ) • I : Lp ℝ 2 μ) ω from hs,
      show ((1/2:ℝ) • I : Lp ℝ 2 μ) ω = (1/2:ℝ) • I ω from hm, hi, smul_eq_mul]
    ring
  have hPair (X Y : Lp ℝ 2 μ) : ⟪X,Y⟫_ℝ = ∫ ω, X ω * Y ω ∂μ := by
    simp only [L2.inner_def, Real.inner_apply]
  have hSq (X : Lp ℝ 2 μ) : ‖X‖^2 = ∫ ω, (X ω)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, hPair]
    simp only [sq]
  have hEq : (∫ ω, (R ω)^2 ∂μ) = ‖N-(1/2:ℝ) • I‖^2 := by
    rw [hSq]
    exact integral_congr_ae (hRI.mono fun ω hω => congrArg (·^2) hω)
  refine hEq.trans (sq_norm_markedForwardRate_eq_market_kernels ν N V g b m B₂ C hG ?_ ?_ hC ?_)
  · intro s t
    rw [hPair]
    exact hB₂ s t
  · rw [hSq]
    exact hN
  · simpa only [hPair] using hCross

end DufetelleMath.MathematicalFinance

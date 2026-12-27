/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFibrePivotJet

/-! Physical two-weight price jets and their representation by the mixed Leibniz sum. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- Uniform reconstructed products have the fibre estimates and weak tests
needed for inversion of the factor section isometry. -/
theorem IsCIRUniformProductJet.fibreJet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {τ : Measure ℝ} {n : ℕ} {B : ℝ}
    {z : ∀ i : ℤ, ℕ → Lp (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i))) 2 τ}
    {v w : ∀ i : ℤ, ℕ → Lp (Lp E 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i))) 2 τ}
    (h : IsCIRUniformProductJet z v n B w) :
    IsCIRFibreJet w n (cirPriceBandReconstructionBound * B) :=
  ⟨fun i => (h.localJet i).1,fun i j d hd => h.centers.mono fun _ ht => ht i j d hd,
    fun i => (h.localJet i).2.mono fun _ ht => ht.2⟩

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)

local notation "γ[" w "]" =>
  (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if w then 1+y else 1))
local notation "H[" w "]" => (Lp ℝ 2 γ[w] : Type)
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate j w
local notation "F[" j "," w "]" => (Lp H[w] 2 ω[j] : Type)
local notation "P[" j "," w "]" => (Lp ℝ 2 μ[j,w] : Type)
local notation "S[" j "," w "]" => cirProductPivotSections hν hr j w
local notation "R" => cirFactorFibreRestrictHeavy ν rate

variable {τ : Measure ℝ}
variable (heavy : Bool) {n : ℕ} {B : ℝ}
local notation "L[" j "," w "]" => cirFibrePivotTimeInverse (τ := τ) hν hr (j : ℝ) w
local notation "X[" b "]" => (∀ i : ℤ, ℕ → Lp F[(i : ℝ),b] 2 τ)
local notation "Y[" b "]" => (∀ i : ℤ, ℕ → Lp P[(i : ℝ),b] 2 τ)

local notation "Z" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 ω[(i : ℝ)]) 2 τ)
local notation "C" => cirPriceBandReconstructionBound

/-- An actual pivot jet for each weight with compatibility as physical
functions, before pairing the horizontal and vertical flux components. -/
structure IsCIRTwoWeightPivotJet (u : Y[false]) (v : Y[true]) (s : ℕ) (B₀ B₁ : ℝ) : Prop where
  light : IsCIRPivotJet ν rate false u (s+1) B₀
  heavyJet : IsCIRPivotJet ν rate true v s B₁
  agree : ∀ (i : ℤ) (d : ℕ), d ≤ s → ∀ᵐ t ∂τ, u i d t =ᵐ[μ[(i : ℝ),false]] v i d t

/-- After taking factor sections, each physical coordinate is the pointwise
order-d Leibniz sum for the input jets. -/
def IsCIRPivotProduct (z : Z) (v : X[heavy]) (n : ℕ) (u : Y[heavy]) : Prop :=
  ∀ᵐ t ∂τ, ∀ i : ℤ, ∀ d ≤ n,
    bochnerPriceJetProduct (z i) (v i) d t =ᵐ[volume] S[(i : ℝ),heavy] (u i d t)

private theorem pivotProduct_of_uniform {z : Z} {v w : X[heavy]}
    (h : IsCIRUniformProductJet z v n B w) :
    IsCIRPivotProduct hν hr heavy z v n (cirFibrePivotJet hν hr heavy w) := by
  apply ae_all_iff.mpr
  intro i
  have e (k : ℕ) := cirFibrePivotTimeInverse_section_ae hν hr (i : ℝ) heavy (w i k)
  filter_upwards [(h.localJet i).2,ae_all_iff.mpr e] with t ht et
  intro d hd
  exact (ht.1 d hd).trans (EventuallyEq.of_eq (congrArg (fun p : F[(i : ℝ),heavy] =>
    (p : ℝ → H[heavy])) (et d).symm))

/-- The two product jets are realized on joint price-factor pivots with the
same bounds and all interior test identities. -/
def HasCIRTwoWeightPivotProduct (z : Z) (v : X[false]) (v' : X[true]) (s : ℕ) (B₀ B₁ : ℝ) : Prop :=
  ∃ (u : Y[false]) (u' : Y[true]), IsCIRTwoWeightPivotJet u u' s B₀ B₁ ∧
    IsCIRPivotProduct hν hr false z v (s+1) u ∧ IsCIRPivotProduct hν hr true z v' s u'

variable [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

/-- Reconstruction costs only the already accounted-for band constant. -/
theorem hasCIRTwoWeightPivotProduct_of_fibres {z : Z} {v : X[false]} {v' : X[true]}
    {s : ℕ} {B₀ B₁ : ℝ} (h : HasCIRTwoWeightFibreProduct z v v' R s B₀ B₁) :
    HasCIRTwoWeightPivotProduct hν hr z v v' s (C*B₀) (C*B₁) := by
  obtain ⟨w,w',hw,hw',he⟩ := h
  refine ⟨cirFibrePivotJet hν hr false w,cirFibrePivotJet hν hr true w',?_,
    pivotProduct_of_uniform hν hr false hw,pivotProduct_of_uniform hν hr true hw'⟩
  exact ⟨isCIRPivotJet_of_fibres hν hr false hw.fibreJet,
    isCIRPivotJet_of_fibres hν hr true hw'.fibreJet,
    cirFibrePivotJet_restrictHeavy_ae hν hr (he.mono fun _ ht i => ht i i)⟩

end DufetelleMath.MathematicalFinance

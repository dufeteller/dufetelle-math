/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPurePairedCombination

/-! Joint price-factor representatives of the pure physical fluxes. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- A nonzero fixed factor recovers the scalar coefficient measurably by projection. -/
private theorem measurable_scalar_of_smul_ae {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {μ : Measure ℝ} (f : Lp X 2 μ) (g : X) (hg : 0 < ‖g‖)
    (a : ℝ → ℝ) (ha : ∀ᵐ x ∂μ, f x = a x • g) :
    ∃ r : ℝ → ℝ, Measurable r ∧ r =ᵐ[μ] a := by
  refine ⟨fun x => ⟪g, f x⟫_ℝ / ‖g‖^2, ?_, ?_⟩
  · exact ((innerSL ℝ g).continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable f)).measurable.div_const _
  filter_upwards [ha] with x hx
  rw [hx, inner_smul_right, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ (pow_ne_zero _ hg.ne')]

variable {ν rate T : ℝ} {hν : 1 < ν} {hr : 0 < rate} {hT : 0 ≤ T}

local notation "γ[" w "]" =>
  (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if w then 1+y else 1))
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate j w
local notation "P[" j "," w "]" => (Lp ℝ 2 μ[j,w] : Type)
local notation "S[" j "," w "]" => cirProductPivotSections hν hr j w
local notation "G[" b "]" => cirSquareRootGammaFibre hν hr b
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y[" b "]" => (∀ i : ℤ, ℕ → Lp P[(i : ℝ),b] 2 τ)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "D[" s "," z "]" => cirScalarBochnerJet hT s z

/-- The factor-section identity gives a joint formula even for an arbitrary scalar
coefficient. The measurable version needed by Fubini comes from the section itself. -/
theorem cirProductPivotSections_squareRoot_pointwise_ae {j : ℝ} {heavy : Bool}
    (v : P[j,heavy]) (a : ℝ → ℝ) (h : ∀ᵐ x ∂volume, S[j,heavy] v x = a x • G[heavy]) :
    ∀ᵐ z ∂μ[j,heavy], v z = a z.1 * Real.sqrt z.2 := by
  let _ : IsFiniteMeasure γ[heavy] := cirFactorEnergyMeasure_finite hν hr heavy
  have hg : 0 < ‖G[heavy]‖ := by
    rw [norm_cirSquareRootGammaFibre]
    have hν₀ := zero_lt_one.trans hν
    cases heavy <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> positivity
  have hac : ω[j] ≪ volume := withDensity_absolutelyContinuous _ _
  have hx : ∀ᵐ x ∂ω[j], S[j,heavy] v x = a x • G[heavy] := hac.ae_le h
  obtain ⟨r, hrm, hra⟩ := measurable_scalar_of_smul_ae (S[j,heavy] v) G[heavy] hg a hx
  have hv : ∀ᵐ z ∂(ω[j]).prod γ[heavy], v z = r z.1 * Real.sqrt z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ => v z = r z.1 * Real.sqrt z.2)
      (measurableSet_eq_fun (Lp.stronglyMeasurable v).measurable
        ((hrm.comp measurable_fst).mul (Real.continuous_sqrt.measurable.comp measurable_snd)))).mpr
    filter_upwards [hx, hra, cirProductPivotSections_apply_ae hν hr j heavy v] with x he ha hs
    filter_upwards [hs, Lp.coeFn_smul (a x) G[heavy], cirSquareRootGammaFibre_ae hν hr heavy]
      with y h₁ h₂ h₃
    rw [← h₁, he, h₂, Pi.smul_apply, smul_eq_mul, h₃, ha]
  filter_upwards [hv, (Measure.quasiMeasurePreserving_fst (ν := γ[heavy])).ae hra] with z hz ha
  exact hz.trans (congrArg (fun c => c * Real.sqrt z.2) ha)

/-- Pure pivot values on the original joint measure, at either weight. -/
theorem IsCIRPurePivotSource.pointwise_ae {heavy : Bool} {s : ℕ}
    {z : cirScalarBochnerJetDomain hT s} {b c : B} {u : Y[heavy]}
    (h : IsCIRPurePivotSource hν hr hT heavy s z b c u) (i : ℤ) :
    ∀ᵐ t ∂τ, ∀ᵐ θ ∂μ[(i : ℝ),heavy], u i 0 t θ =
      (b 0 t θ.1 * D[s,z] i 1 t θ.1 + c 0 t θ.1 * D[s,z] i 0 t θ.1) * Real.sqrt θ.2 := by
  filter_upwards [h i] with t ht
  exact cirProductPivotSections_squareRoot_pointwise_ae (hν := hν) (hr := hr) (u i 0 t)
    (fun x => b 0 t x * D[s,z] i 1 t x + c 0 t x * D[s,z] i 0 t x) ht

/-- At order zero the two flux components have simultaneous representative formulas. -/
theorem RealizesCIRFluxPair.pointwise_ae {heavy : Bool}
    [ι : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]
    {k : ℕ} {u : cirWeakFluxJet (T := T) hν hr heavy k} {f g : Y[heavy]}
    (h : RealizesCIRFluxPair (T := T) hν hr heavy k u f g)
    (i : ℤ) {φ ψ : ℝ → (ℝ × ℝ) → ℝ}
    (hf : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ[(i : ℝ),heavy], f i 0 t z = φ t z)
    (hg : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ[(i : ℝ),heavy], g i 0 t z = ψ t z) :
    ∀ᵐ t ∂τ, ∀ᵐ z ∂μ[(i : ℝ),heavy],
      (cirFluxJetCoord (T := T) hν hr heavy k u 0 i t).1 z = φ t z ∧
      (cirFluxJetCoord (T := T) hν hr heavy k u 0 i t).2 z = ψ t z := by
  have h₀ : cirFluxJetCoord (T := T) hν hr heavy k u 0 i = bochnerPair (f i 0) (g i 0) := h i 0
  rw [h₀]
  filter_upwards [bochnerPair_ae (f i 0) (g i 0), hf, hg] with t ht h₁ h₂
  filter_upwards [h₁, h₂] with z hz hw
  change bochnerPair (f i 0) (g i 0) t = (f i 0 t, g i 0 t) at ht
  rw [ht]
  exact ⟨hz, hw⟩

variable [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  {n : ℕ}

local notation "Z" => cirScalarBochnerJetDomain hT (n+1)
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "A" => cirFluxJetCoord (T := T) hν hr false (n+1)

/-- Both light flux representatives of a paired pure source on a common full-measure set. -/
theorem IsCIRPairedPureSource.light_pointwise_ae {z p : Z} {b c d e : B} {U : J}
    (h : @IsCIRPairedPureSource ν rate T hν hr hT ι₀ ι₁ n z p b c d e U) (j : ℤ) :
    ∀ᵐ t ∂τ, ∀ᵐ θ ∂μ[(j : ℝ),false],
      (A U.val.1 0 j t).1 θ =
        (b 0 t θ.1 * D[n+1,z] j 1 t θ.1 + c 0 t θ.1 * D[n+1,z] j 0 t θ.1) * Real.sqrt θ.2 ∧
      (A U.val.1 0 j t).2 θ =
        (d 0 t θ.1 * D[n+1,p] j 1 t θ.1 + e 0 t θ.1 * D[n+1,p] j 0 t θ.1) * Real.sqrt θ.2 := by
  obtain ⟨f,g,_,_,hp,_,hf,_,hg,_⟩ := h
  exact hp.pointwise_ae j (hf.pointwise_ae j) (hg.pointwise_ae j)

end DufetelleMath.MathematicalFinance

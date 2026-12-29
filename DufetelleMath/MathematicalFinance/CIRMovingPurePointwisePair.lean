/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPurePointwise

/-! Pointwise realization of both moving pure source components in the light graph. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
set_option backward.isDefEq.respectTransparency false
variable {ν rate T : ℝ} {hν : 1 < ν} {hr : 0 < rate} {hT : 0 ≤ T}
local notation "γ[" w "]" =>
  (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if w then 1+y else 1))
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate j w
local notation "P[" j "," w "]" => (Lp ℝ 2 μ[j,w] : Type)
local notation "S[" j "," w "]" => cirProductPivotSections hν hr j w
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y[" b "]" => (∀ i : ℤ, ℕ → Lp P[(i : ℝ),b] 2 τ)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "D[" s "," z "]" => cirScalarBochnerJet hT s z
variable {α : C(Icc (0:ℝ) T,ℝ)} {hα : ∀ t, α t ≤ rate/4}
local notation "G[" b "]" => cirMovingRootFibrePath hν hr α hα b
local notation "π₀" => projIcc 0 T hT

variable [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  {n : ℕ}

local notation "Z" => cirScalarBochnerJetDomain hT (n+1)
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "A" => cirFluxJetCoord (T := T) hν hr false (n+1)
local notation "R[" t "," y "]" => Real.exp (α (π₀ t)*y/2)*Real.sqrt y

/-- Simultaneous values of the two order-zero light source components. -/
theorem IsCIRMovingPairedPureSource.light_pointwise_ae {z p : Z} {b c d e : B} {U : J}
    (h : @IsCIRMovingPairedPureSource ν rate T hν hr hT ι₀ ι₁ n α hα z p b c d e U)
    (hb : ∀ t, Measurable (b 0 t)) (hc : ∀ t, Measurable (c 0 t))
    (hd : ∀ t, Measurable (d 0 t)) (he : ∀ t, Measurable (e 0 t)) (j : ℤ) :
    ∀ᵐ t ∂τ, ∀ᵐ θ ∂μ[(j : ℝ),false],
      (A U.val.1 0 j t).1 θ =
        (b 0 t θ.1 * D[n+1,z] j 1 t θ.1 + c 0 t θ.1 * D[n+1,z] j 0 t θ.1) * (R[t,θ.2]) ∧
      (A U.val.1 0 j t).2 θ =
        (d 0 t θ.1 * D[n+1,p] j 1 t θ.1 + e 0 t θ.1 * D[n+1,p] j 0 t θ.1) * (R[t,θ.2]) := by
  obtain ⟨f,g,_,_,hp,_,hf,_,hg,_⟩ := h
  exact hp.pointwise_ae j (hf.pointwise_ae hb hc j) (hg.pointwise_ae hd he j)

end DufetelleMath.MathematicalFinance

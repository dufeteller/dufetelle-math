/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetAgreement
import DufetelleMath.MathematicalFinance.CIRPairedMomentExistence

/-! Transport of nonnegative shifted pivots between all centers and both weights. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ}

/-- The additional heavy factor density preserves every light null set. -/
theorem cirEnergyMeasure_heavy_ac_light (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) :
    cirEnergyMeasure ν rate j true ≪ cirEnergyMeasure ν rate j false := by
  let _ : IsProbabilityMeasure (gammaMeasure ν rate) := isProbabilityMeasure_gammaMeasure hν hr
  rw [cirLightEnergyMeasure_eq_prod]
  exact Measure.AbsolutelyContinuous.prod (Measure.absolutelyContinuous_of_eq rfl)
    (withDensity_absolutelyContinuous _ _)

variable (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)

local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate (j : ℝ) w
local notation "ν₀" => zero_lt_one.trans hν
local notation "H[" j "," w "]" => (Lp ℝ 2 μ[j,w] : Type)

private theorem nonneg_one_add_pivot_changeCenter (i j : ℤ)
    (u : H[i,false]) (v : H[j,false])
    (he : cirEnergyPivot_changeCenter ν₀ hr false i j u = v)
    (hu : ∀ᵐ z ∂μ[i,false], 0 ≤ 1 + u z) : ∀ᵐ z ∂μ[j,false], 0 ≤ 1 + v z := by
  subst v
  have hc := cirEnergyMeasure_center_le ν₀ hr (i : ℝ) (j : ℝ) false
  have hv : cirEnergyPivot_changeCenter ν₀ hr false i j u =ᵐ[μ[j,false]] u :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hc u
  filter_upwards [hv,(Measure.absolutelyContinuous_of_le_smul hc).ae_le hu] with z hz h
  exact hz.symm ▸ h

variable [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ)

local notation "J" => @cirPairedEnergyJet ν rate T hν hr hT ι₀ ι₁ n
local notation "A[" j "," u "]" => cirEnergyJetCoord hν hr hT false (n+1) 0 j u
local notation "B[" j "," u "]" => cirEnergyJetCoord hν hr hT true n 0 j u

/-- At each fixed time the light inequality at the origin propagates to all centers,
including the heavy representatives of the same physical pair. -/
theorem cirPairedEnergyJet_nonneg_one_add_pivot (x : J) (t : Icc (0 : ℝ) T)
    (h : ∀ᵐ z ∂μ[((0 : ℤ) : ℝ),false], 0 ≤ 1 + (A[0,x.val.1]).val.1 t z) (j : ℤ) :
    (∀ᵐ z ∂μ[j,false], 0 ≤ 1 + (A[j,x.val.1]).val.1 t z) ∧
    (∀ᵐ z ∂μ[j,true], 0 ≤ 1 + (B[j,x.val.2]).val.1 t z) := by
  have h₀ := nonneg_one_add_pivot_changeCenter hν hr 0 j
    ((A[0,x.val.1]).val.1 t) ((A[j,x.val.1]).val.1 t)
    (cirUniformTimeEnergyFamily_pivot_changeCenter hν hr hT false (x.val.1.val.val 0) 0 j t) h
  refine ⟨h₀, (cirEnergyMeasure_heavy_ac_light ν₀ hr (j : ℝ)).ae_le ?_⟩
  have he : A[j,x.val.1] = cirTimeEnergy_restrictHeavy hν hr (j : ℝ) hT (B[j,x.val.2]) :=
    cirPairedEnergyJet_restrictHeavy hν hr hT n x j 0
  have hw : (A[j,x.val.1]).val.1 t =ᵐ[μ[j,false]] (B[j,x.val.2]).val.1 t := by
    rw [he]
    exact cirTimeEnergy_restrictHeavy_pivot_ae hν hr (j : ℝ) hT (B[j,x.val.2]) t
  filter_upwards [hw,h₀] with z hz hx
  exact hz ▸ hx

end DufetelleMath.MathematicalFinance

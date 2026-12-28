/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeGraphCenterMass
import DufetelleMath.MathematicalFinance.CIRTimeGraphCenterScore
import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerLoad

/-! A physical normalized flux load transports to each localization center. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

noncomputable local instance cirFluxLoadCenterGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFluxLoadCenterGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j k : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" i "]" => cirEnergyMeasure ν rate i heavy
local notation "V[" i "]" => (cirClosedEnergyGraph ν rate μ[i] : Type)
local notation "C[" i "," n "]" => cirClosedEnergyGraph_component ν rate μ[i] n
local notation "B[" i "]" => (Lp ℝ ⊤ μ[i] : Type)
local notation "H[" i "]" => (Lp ℝ 2 μ[i] : Type)
local notation "F[" i "]" => (H[i] × H[i])
local notation "Y[" i "]" => (V[i] →L[ℝ] ℝ)
local notation "B" => cirEnergyGraph_changeCenterTestAdjoint hν hr j k heavy
local notation "R" => cirEnergyGraph_changeCenterDual hν hr j k heavy
local notation "W" => cirPriceShiftWeight j (k-j)
local notation "Test[" i "," vert "," coef "]" =>
  cirEnergyFluxTestCoordinate hν hr i heavy vert (Lp.aestronglyMeasurable coef) (ae_norm_le_Lp_top coef)

/-- The factor and price test coordinates are multiplied by the exact
weight ratio under the transpose of the change of center. -/
theorem cirEnergyFluxTestCoordinate_changeCenter_ae (vert : Bool) (L₀ : B[j]) (L₁ : B[k])
    (hL : ∀ᵐ z ∂μ[j], L₀ z = L₁ z + if vert then 0 else cirPriceBandScore j z.1-cirPriceBandScore k z.1)
    (v : V[k]) : Test[j,vert,L₀] (B v) =ᵐ[μ[j]] fun z => W z.1*Test[k,vert,L₁] v z := by
  let w := cirClosedEnergyGraph_changeCenter ν₀ hr k j heavy v
  have hAC := Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr k j heavy)
  have hvw (i : Fin 3) : C[j,i] w =ᵐ[μ[j]] C[k,i] v :=
    cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr k j heavy i v
  let mulTest := cirClosedEnergyGraph_mulPrice_component_ae hν hr j heavy W
    (contDiff_cirPriceShiftWeight j (k-j)) (norm_cirPriceShiftWeight_le j (k-j))
    (norm_deriv_cirPriceShiftWeight_le j (k-j)) w
  have hs : C[j,0] (B v) =ᵐ[μ[j]] fun z => W z.1*C[k,0] v z := by
    filter_upwards [mulTest 0,hvw 0] with z h₀ h₁
    change C[j,0] (B v) z = W z.1*C[j,0] w z at h₀
    exact h₀.trans (congrArg (W z.1 * ·) h₁)
  have h₀ := cirEnergyFluxTestCoordinate_ae hν hr j heavy vert
    (Lp.aestronglyMeasurable L₀) (ae_norm_le_Lp_top L₀) (B v)
  have h₁ := hAC.ae_eq (cirEnergyFluxTestCoordinate_ae hν hr k heavy vert
    (Lp.aestronglyMeasurable L₁) (ae_norm_le_Lp_top L₁) v)
  cases vert
  · let m (z : ℝ × ℝ) := Real.sqrt (rate*z.2/ν)
    filter_upwards [h₀,h₁,mulTest 1,hvw 1,hvw 0,hs,hL] with z H₀ H₁ ht hx hs₀ hs₁ hL'
    change Test[j,false,L₀] (B v) z = C[j,1] (B v) z+L₀ z*m z*C[j,0] (B v) z at H₀
    change Test[k,false,L₁] v z = C[k,1] v z+L₁ z*m z*C[k,0] v z at H₁
    change C[j,1] (B v) z = W z.1*C[j,1] w z+deriv W z.1*m z*C[j,0] w z at ht
    simp only [Bool.false_eq_true,ite_false] at hL'
    rw [H₀,H₁,ht,hx,hs₀,hs₁,hL']
    have he := cirChangeCenter_testDerivative j k z.1 (cirPriceBandScore k z.1-L₁ z) (m z*C[k,0] v z) (C[k,1] v z)
    dsimp only at he
    linarith only [he]
  · filter_upwards [h₀,h₁,mulTest 2,hvw 2,hs,hL] with z H₀ H₁ ht hy hs' hL'
    change Test[j,true,L₀] (B v) z = C[j,2] (B v) z+L₀ z*Real.sqrt z.2*C[j,0] (B v) z at H₀
    change Test[k,true,L₁] v z = C[k,2] v z+L₁ z*Real.sqrt z.2*C[k,0] v z at H₁
    change C[j,2] (B v) z = W z.1*C[j,2] w z at ht
    simp only [ite_true,add_zero] at hL'
    rw [H₀,H₁,ht,hy,hs',hL']
    ring

/-- The transpose transfers the dual load of a common physical flux pair. -/
theorem cirPhysicalFluxPairSource_changeCenter (L₀ σ₀ : B[j]) (L₁ σ₁ : B[k])
    (f₀ : F[j]) (f₁ : F[k])
    (hL : ∀ᵐ z ∂μ[j], L₀ z = L₁ z+cirPriceBandScore j z.1-cirPriceBandScore k z.1)
    (hσ : σ₀ =ᵐ[μ[j]] σ₁) (hX : f₀.1 =ᵐ[μ[j]] f₁.1) (hY : f₀.2 =ᵐ[μ[j]] f₁.2) :
    R (cirPhysicalFluxPairSource hν hr j heavy L₀ σ₀ f₀) =
      cirPhysicalFluxPairSource hν hr k heavy L₁ σ₁ f₁ := by
  ext v
  change ⟪f₀.1,Test[j,false,L₀] (B v)⟫_ℝ+⟪f₀.2,Test[j,true,σ₀] (B v)⟫_ℝ =
    ⟪f₁.1,Test[k,false,L₁] v⟫_ℝ+⟪f₁.2,Test[k,true,σ₁] v⟫_ℝ
  have hPair (F : H[j]) (F' : H[k]) (G : H[j]) (G' : H[k])
      (hF : F =ᵐ[μ[j]] F') (hG : G =ᵐ[μ[j]] fun z => W z.1*G' z) : ⟪F,G⟫_ℝ = ⟪F',G'⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def]
    simp only [Real.inner_apply]
    rw [cirEnergy_integral_changeCenter ν₀ hr j k heavy]
    apply integral_congr_ae
    filter_upwards [hF,hG] with z h₀ h₁
    rw [h₀,h₁]
    ring
  exact congrArg₂ (·+·)
    (hPair _ _ _ _ hX (cirEnergyFluxTestCoordinate_changeCenter_ae hν hr j k heavy false L₀ L₁
      (hL.mono fun z hz => by simpa only [Bool.false_eq_true,ite_false,add_sub_assoc] using hz) v))
    (hPair _ _ _ _ hY (cirEnergyFluxTestCoordinate_changeCenter_ae hν hr j k heavy true σ₀ σ₁
      (hσ.mono fun z hz => by simpa only [ite_true,add_zero] using hz) v))

end DufetelleMath.MathematicalFinance

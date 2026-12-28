/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalGarding
import DufetelleMath.MathematicalFinance.CIRNegativePartLocality

/-! Locality of the additional vertical current at the negative part of the state. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ

/-- The extra vertical current has the same negative-part sign identity
as the original local spatial form. -/
theorem cirPerturbedVerticalEnergyForm_negativePart (b : B × B × B) (σ : B) (u : V) :
    let n := cirEnergyNegativePart j heavy u
    cirPerturbedVerticalEnergyForm hν hr j heavy b σ u n =
      -cirPerturbedVerticalEnergyForm hν hr j heavy b σ n n := by
  intro n
  let A := cirPerturbedVerticalEnergyForm hν hr j heavy b σ
  let F := cirPerturbedVerticalFluxHardy hν hr j heavy b.1 b.2.1 b.2.2
  let Y := S 2 + cirFluxTestScoreCoefficientMap hν hr j heavy true σ
  have hY : Y n =ᵐ[μ] fun z => S 2 n z+σ z*Real.sqrt z.2*S 0 n z :=
    cirEnergyFluxTestCoordinate_ae hν hr j heavy true (Lp.aestronglyMeasurable σ) (ae_norm_le_Lp_top σ) n
  have hAdd : ∀ᵐ z ∂μ, ∀ i : Fin 3, S i (u+n) z = S i u z + S i n z := by
    refine ae_all_iff.2 fun i => ?_
    rw [map_add]
    exact Lp.coeFn_add _ _
  have hZero : ∀ᵐ z ∂μ, F (u+n) z*Y n z = 0 := by
    filter_upwards [hAdd,hY,cirEnergyNegativePart_jet_ae j heavy u,
      cirPerturbedVerticalFluxHardy_ae hν hr j heavy b.1 b.2.1 b.2.2 (u+n)] with z hz hv hNeg hf
    by_cases h : S 0 u z < 0
    · have h₀ (i : Fin 3) : S i (u+n) z = 0 := by rw [hz i,hNeg i]; simp [h]
      change F (u+n) z = (b.1 z/2)*S 2 (u+n) z +
        (((ν-rate*z.2)*b.1 z/2+b.2.1 z-(1+z.2)*b.2.2 z)/Real.sqrt z.2)*S 0 (u+n) z at hf
      rw [hf,h₀ 0,h₀ 2]
      simp
    · rw [hv,hNeg 0,hNeg 2]
      simp [h]
  have hA : A (u+n) n = 0 := by
    change cirEnergyFluxForm (cirPerturbedVerticalFluxHardy_bilinear hν hr j heavy b) 0 Y 0 (u+n) n = 0
    have hF : cirPerturbedVerticalFluxHardy_bilinear hν hr j heavy b = F :=
      cirPerturbedVerticalFluxHardy_bilinear_apply hν hr j heavy _ _ _
    rw [hF,cirEnergyFluxForm_integral]
    have he : (fun z => F (u+n) z*Y n z + (0 : V →L[ℝ] H) (u+n) z * (0 : V →L[ℝ] H) n z)
        =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [hZero,Lp.coeFn_zero ℝ 2 μ] with z hz h0
      have h₀u : (0 : V →L[ℝ] H) (u+n) = 0 := rfl
      have h₀n : (0 : V →L[ℝ] H) n = 0 := rfl
      rw [hz,h₀u,h₀n,h0]
      simp
    exact (integral_congr_ae he).trans (integral_zero _ _)
  rw [map_add,add_apply] at hA
  exact eq_neg_of_add_eq_zero_left hA

end DufetelleMath.MathematicalFinance

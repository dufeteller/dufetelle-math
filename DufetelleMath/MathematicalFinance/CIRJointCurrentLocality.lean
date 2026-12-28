/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalDivergenceValues
import DufetelleMath.MathematicalFinance.CIRNegativePartLocality
import DufetelleMath.MathematicalFinance.CIRFluxSourcePriceShift

/-! Locality of the joint horizontal and covariance currents in the light pivot. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ
local notation "J" => cirLocalDivergencePair hν hr j

/-- The two normalized currents acting on the physical test coordinates. -/
noncomputable def cirJointCurrentForm (a b c D L : B) : V →L[ℝ] V →L[ℝ] ℝ :=
  (cirPhysicalFluxPairSource hν hr j false L 0).comp
    ((cirLocalHorizontalFlux hν hr j false a b 0).prod (cirMixedVerticalFlux hν hr j c D))

theorem cirJointCurrentForm_apply (a b c D L : B) (u : V) :
    cirJointCurrentForm hν hr j a b c D L u =
      cirPhysicalFluxPairSource hν hr j false L 0 (J a b c D u) := rfl

/-- The horizontal and mixed currents of the positive part are annihilated
by testing against the negative part. -/
theorem cirJointCurrentForm_negativePart (a b c D L : B) (u : V) :
    let n := cirEnergyNegativePart j false u
    cirJointCurrentForm hν hr j a b c D L u n =
      -cirJointCurrentForm hν hr j a b c D L n n := by
  intro n
  let A := cirJointCurrentForm hν hr j a b c D L
  let X := cirEnergyFluxTestCoordinate hν hr j false false
    (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L)
  let Y := cirEnergyFluxTestCoordinate hν hr j false true
    (Lp.aestronglyMeasurable (0 : B)) (ae_norm_le_Lp_top (0 : B))
  have hX : X n =ᵐ[μ] fun z => S 1 n z + L z * Real.sqrt (rate*z.2/ν) * S 0 n z :=
    cirEnergyFluxTestCoordinate_ae hν hr j false false
      (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L) n
  have hY : Y n =ᵐ[μ] fun z => S 2 n z + (0 : B) z * Real.sqrt z.2 * S 0 n z :=
    cirEnergyFluxTestCoordinate_ae hν hr j false true
      (Lp.aestronglyMeasurable (0 : B)) (ae_norm_le_Lp_top (0 : B)) n
  have hAdd : ∀ᵐ z ∂μ, ∀ i : Fin 3, S i (u+n) z = S i u z + S i n z := by
    refine ae_all_iff.2 fun i => ?_
    rw [map_add]
    exact Lp.coeFn_add _ _
  let f := J a b c D (u+n)
  have hZero : (fun z => f.1 z*X n z + f.2 z*Y n z) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hAdd,hX,hY,cirEnergyNegativePart_jet_ae j false u,
      cirLocalDivergencePair_ae hν hr j a b c D (u+n)] with z hz hx hy hn hf
    change ∀ i : Fin 3, S i n z = (if S 0 u z < 0 then -1 else 0)*S i u z at hn
    by_cases h : S 0 u z < 0
    · have h₀ (i : Fin 3) : S i (u+n) z = 0 := by rw [hz i,hn i]; simp [h]
      unfold f
      rw [hf.1,hf.2,h₀ 0,h₀ 1]
      simp only [mul_zero,add_zero,zero_mul]
    · rw [hx,hy,hn 0,hn 1,hn 2]
      simp [h]
  have hA : A (u+n) n = 0 := by
    change cirEnergyFluxFunctional f.1 f.2 X Y n = 0
    rw [cirEnergyFluxFunctional_integral]
    exact (integral_congr_ae hZero).trans (integral_zero _ _)
  rw [map_add,add_apply] at hA
  exact eq_neg_of_add_eq_zero_left hA

end DufetelleMath.MathematicalFinance

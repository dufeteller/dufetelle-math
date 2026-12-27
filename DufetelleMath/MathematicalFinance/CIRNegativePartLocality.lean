/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRNegativePartGraph
import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm

/-! Local CIR forms decouple the positive and negative parts of weighted energy states. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ

/-- The state with the exact negative part as its pivot and its weak weighted derivatives. -/
noncomputable def cirEnergyNegativePart (u : V) : V :=
  Classical.choose (exists_cirClosedEnergyGraph_negativePart u)

theorem cirEnergyNegativePart_norm_le (u : V) : ‖cirEnergyNegativePart j heavy u‖ ≤ ‖u‖ :=
  (Classical.choose_spec (exists_cirClosedEnergyGraph_negativePart u)).1

theorem cirEnergyNegativePart_value (u : V) :
    S 0 (cirEnergyNegativePart j heavy u) = Lp.negPart (S 0 u) :=
  (Classical.choose_spec (exists_cirClosedEnergyGraph_negativePart u)).2.1

theorem cirEnergyNegativePart_jet_ae (u : V) :
    ∀ᵐ z ∂μ, ∀ i : Fin 3, S i (cirEnergyNegativePart j heavy u) z =
      (if S 0 u z < 0 then -1 else 0)*S i u z := by
  let v := cirEnergyNegativePart j heavy u
  have hv := (Classical.choose_spec (exists_cirClosedEnergyGraph_negativePart u)).2
  have h₀ : S 0 v =ᵐ[μ] fun z => max (-(S 0 u z)) 0 := by
    rw [cirEnergyNegativePart_value]
    exact Lp.coeFn_negPart_eq_max _
  refine ae_all_iff.2 fun i => ?_
  by_cases hi : i = 0
  · subst i
    filter_upwards [h₀] with z hz
    by_cases h : S 0 u z < 0
    · change S 0 v z = _
      rw [hz]
      simp [h,max_eq_left (neg_nonneg.mpr h.le)]
    · change S 0 v z = _
      rw [hz]
      simp [h,max_eq_right (neg_nonpos.mpr (le_of_not_gt h))]
  · exact hv.2 i hi

include hν hr in
/-- The weighted weak jet vanishes almost everywhere on the zero set of the state. -/
theorem cirEnergyGraph_jet_eq_zero_on_value_zero (u : V) :
    ∀ᵐ z ∂μ, S 0 u z = 0 → ∀ i : Fin 3, S i u z = 0 := by
  let n := cirEnergyNegativePart j heavy u
  let p := cirEnergyNegativePart j heavy (-u)
  have he : u = p-n := by
    apply cirClosedEnergyGraph_state_injective hν hr j heavy
    rw [map_sub]
    apply Lp.ext
    have hn := cirEnergyNegativePart_value j heavy u
    have hp := cirEnergyNegativePart_value j heavy (-u)
    filter_upwards [Lp.coeFn_sub (S 0 p) (S 0 n),Lp.coeFn_negPart_eq_max (S 0 u),
      Lp.coeFn_negPart_eq_max (S 0 (-u)),Lp.coeFn_neg (S 0 u)] with z hz hneg hpos hnu
    change S 0 n = _ at hn
    change S 0 p = _ at hp
    rw [hz, Pi.sub_apply,hn,hp,hneg,hpos,map_neg,hnu,Pi.neg_apply,neg_neg]
    by_cases h : 0 ≤ S 0 u z
    · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
  have hneg : ∀ᵐ z ∂μ, ∀ i : Fin 3, S i (-u) z = -(S i u z) := by
    refine ae_all_iff.2 fun i => ?_
    rw [map_neg]
    exact Lp.coeFn_neg _
  have hz : ∀ᵐ z ∂μ, ∀ i : Fin 3, S i u z = S i p z - S i n z := by
    refine ae_all_iff.2 fun i => ?_
    nth_rw 1 [he]
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [hz,hneg,cirEnergyNegativePart_jet_ae j heavy u,
    cirEnergyNegativePart_jet_ae j heavy (-u)] with z hjet hu hn hp h0 i
  rw [hjet i,hn i,hp i,hu 0,h0,neg_zero]
  simp

/-- A local form tested against the negative part gives the negative of
the diagonal form of that negative part. -/
theorem cirLocalSpatialForm_negativePart (ξ : ℝ)
    (a D c L σ q : Lp ℝ ⊤ μ) (u : V) :
    let n := cirEnergyNegativePart j heavy u
    cirLocalSpatialForm hν hr ξ j heavy a D c L σ q u n =
      -cirLocalSpatialForm hν hr ξ j heavy a D c L σ q n n := by
  intro n
  let A := cirLocalSpatialForm hν hr ξ j heavy a D c L σ q
  let P := cirLocalHorizontalFlux hν hr j heavy a D c
  let k (y : ℝ) := Real.sqrt (rate*y/ν)
  have hv : ∀ᵐ z ∂μ, ∀ i : Fin 3, S i (u+n) z = S i u z + S i n z := by
    refine ae_all_iff.2 fun i => ?_
    rw [map_add]
    exact Lp.coeFn_add _ _
  have hq : ∀ᵐ z ∂μ, q z*S 0 (u+n) z*S 0 n z = 0 := by
    filter_upwards [hv,cirEnergyNegativePart_jet_ae j heavy u] with z hz hn
    by_cases h : S 0 u z < 0
    · rw [hz 0,hn 0]
      simp [h]
    · rw [hn 0]
      simp [h]
  have hF : ∀ᵐ z ∂μ,
      P (u+n) z * (S 1 n z + L z*k z.2*S 0 n z) +
        (ξ^2/2*S 2 (u+n) z)*(S 2 n z + σ z*Real.sqrt z.2*S 0 n z) = 0 := by
    filter_upwards [hv,cirEnergyNegativePart_jet_ae j heavy u,
      cirLocalHorizontalFlux_ae hν hr j heavy a D c (u+n)] with z hz hn hPx
    by_cases h : S 0 u z < 0
    · have h0 (i : Fin 3) : S i (u+n) z = 0 := by rw [hz i,hn i]; simp [h]
      change P (u+n) z = a z/2*S 1 (u+n) z + c z/Real.sqrt (rate/ν)*S 2 (u+n) z +
        (D z*(rate*z.2/ν)+c z*(ν-rate*z.2))*S 0 (u+n) z/k z.2 at hPx
      rw [hPx,h0 0,h0 1,h0 2]
      simp
    · rw [hn 0,hn 1,hn 2]
      simp [h]
  have hA : A (u+n) n = 0 := by
    change cirLocalSpatialForm hν hr ξ j heavy a D c L σ q (u+n) n = 0
    rw [cirLocalSpatialForm_integral]
    change (∫ z, P (u+n) z * (S 1 n z + L z*k z.2*S 0 n z) +
        (ξ^2/2*S 2 (u+n) z)*(S 2 n z + σ z*Real.sqrt z.2*S 0 n z) ∂μ) +
        (∫ z, q z*S 0 (u+n) z*S 0 n z ∂μ) = 0
    rw [integral_congr_ae hF,integral_congr_ae hq]
    simp
  rw [map_add,add_apply] at hA
  exact eq_neg_of_add_eq_zero_left hA

end DufetelleMath.MathematicalFinance

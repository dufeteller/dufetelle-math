/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AdjointTranslationGroup
import DufetelleMath.MathematicalFinance.CIRTimeGraphPriceDerivative
import DufetelleMath.MathematicalFinance.CIRBochnerFluxPriceGenerator

/-! Addition of physical CIR price translations on the full evolution graph. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 185000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirShiftGroupGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirShiftGroupGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Vc" => (cirCenteredGraphSubmodule hν hr j heavy : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "Jc" => cirCenteredGraphMass hν hr j heavy
local notation "P" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy
local notation "W" => fun d : ℝ => cirClosedEnergyGraph_priceShiftAdjoint hν hr j d heavy
local notation "Q" => fun d : ℝ => cirClosedEnergyGraph_priceShiftDual hν hr j d heavy
local notation "Pc" => fun d : ℝ => cirCenteredGraph_priceShift hν hr j d heavy
local notation "Wc" => cirCenteredGraph_priceShiftAdjoint hν hr j heavy
local notation "Qc" => cirCenteredGraph_priceShiftDual hν hr j heavy

private theorem cirShift_state_eq (d : ℝ) (u : V) :
    S (P d u) = cirPriceShiftLp (lt_trans zero_lt_one hν) hr j d heavy (S u) :=
  Lp.ext ((cirClosedEnergyGraph_priceShift_component_ae (lt_trans zero_lt_one hν) hr j d heavy 0 u).trans
    (cirPriceShiftLp_ae (lt_trans zero_lt_one hν) hr j d heavy (S u)).symm)

/-- The state and weighted derivative jets translate by the additive group. -/
theorem cirClosedEnergyGraph_priceShift_add (d e : ℝ) :
    P (d+e) = (P d).comp (P e) := by
  ext u : 1
  apply cirClosedEnergyGraph_state_injective hν hr j heavy
  change S (P (d+e) u) = S (P d (P e u))
  rw [cirShift_state_eq hν hr j heavy (d+e),cirShift_state_eq hν hr j heavy d,cirShift_state_eq hν hr j heavy e]
  exact DFunLike.congr_fun (cirPriceShiftLp_add (lt_trans zero_lt_one hν) hr j heavy d e) (S u)

/-- The same group acts on the subspace with zero gamma marginal. -/
theorem cirCenteredGraph_priceShift_add (d e : ℝ) : Pc (d+e) = (Pc d).comp (Pc e) := by
  ext u : 1
  apply Subtype.ext
  change P (d+e) u.val = P d (P e u.val)
  exact DFunLike.congr_fun (cirClosedEnergyGraph_priceShift_add hν hr j heavy d e) u.val

include hν hr in
private theorem cirShiftMass_injective : Function.Injective J := by
  intro u v huv
  have hz : J (u-v) = 0 := by rw [map_sub,huv,sub_self]
  have hmass : J (u-v) (u-v) = 0 := by rw [hz,zero_apply]
  rw [hilbertPivotMass_apply,real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at hmass
  have huv₀ : u-v = 0 := cirClosedEnergyGraph_state_injective hν hr j heavy (hmass.trans (map_zero S).symm)
  exact sub_eq_zero.mp huv₀

/-- Physical dual source translations obey the same additive law. -/
theorem cirClosedEnergyGraph_priceShiftDual_add (d e : ℝ) :
    Q (d+e) = (Q d).comp (Q e) :=
  dualTranslation_add W (adjointTranslation_reverse_add J (cirShiftMass_injective hν hr j heavy)
    (fun u v => real_inner_comm (S v) (S u)) P W
    (cirClosedEnergyGraph_priceShift_add hν hr j heavy)
    (fun h u v => hilbertPivotMass_cirPriceShift hν hr j h heavy u v)) d e

/-- The centered dual source translation also obeys the additive law. -/
theorem cirCenteredGraph_priceShiftDual_add (d e : ℝ) :
    Qc (d+e) = (Qc d).comp (Qc e) := by
  have hPair (h : ℝ) (u v : Vc) : Jc (Pc h u) v = Jc u (Wc h v) := by
    have he := cirCenteredGraphMass_comp_cirPriceShift hν hr j heavy h
    exact DFunLike.congr_fun (DFunLike.congr_fun he u) v
  exact dualTranslation_add Wc (adjointTranslation_reverse_add Jc
    (cirCenteredGraphMass_injective hν hr j heavy)
    (fun u v => real_inner_comm (S v.val) (S u.val)) Pc Wc
    (cirCenteredGraph_priceShift_add hν hr j heavy) hPair) d e

/-- Horizontal translation of both physical time-graph coordinates. -/
noncomputable def cirZeroTracePriceShift (d : ℝ) :
    zeroTraceTimeGraph (μ := τ) J 0 →L[ℝ] zeroTraceTimeGraph (μ := τ) J 0 :=
  zeroTraceTimeGraphMap J J 0 (P d) (Q d) (hilbertPivotMass_comp_cirPriceShift hν hr j d heavy)

/-- Horizontal translation of both centered time-graph coordinates. -/
noncomputable def cirCenteredZeroTracePriceShift (d : ℝ) :
    zeroTraceTimeGraph (μ := τ) Jc 0 →L[ℝ] zeroTraceTimeGraph (μ := τ) Jc 0 :=
  zeroTraceTimeGraphMap Jc Jc 0 (Pc d) (Qc d) (cirCenteredGraphMass_comp_cirPriceShift hν hr j heavy d)

theorem cirZeroTracePriceShift_add (d e : ℝ) : cirZeroTracePriceShift (T := T) hν hr j heavy (d+e) =
    (cirZeroTracePriceShift hν hr j heavy d).comp (cirZeroTracePriceShift hν hr j heavy e) :=
  zeroTraceTimeGraphMap_add J 0 P Q (fun h => hilbertPivotMass_comp_cirPriceShift hν hr j h heavy)
    (cirClosedEnergyGraph_priceShift_add hν hr j heavy) (cirClosedEnergyGraph_priceShiftDual_add hν hr j heavy) d e

theorem cirCenteredZeroTracePriceShift_add (d e : ℝ) :
    cirCenteredZeroTracePriceShift (T := T) hν hr j heavy (d+e) =
      (cirCenteredZeroTracePriceShift hν hr j heavy d).comp (cirCenteredZeroTracePriceShift hν hr j heavy e) :=
  zeroTraceTimeGraphMap_add Jc 0 Pc Qc (cirCenteredGraphMass_comp_cirPriceShift hν hr j heavy)
    (cirCenteredGraph_priceShift_add hν hr j heavy) (cirCenteredGraph_priceShiftDual_add hν hr j heavy) d e

end

end DufetelleMath.MathematicalFinance

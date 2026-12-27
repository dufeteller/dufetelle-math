/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MomentTraceWeakPriceDerivative
import DufetelleMath.MathematicalFinance.CIRPivotFactorMomentTrace
import DufetelleMath.MathematicalFinance.CIRTimeGraphShiftWeakDerivative

/-! The continuous traces of a physical factor moment and its price derivative. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFactorMomentJetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFactorMomentJetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => cirPriceBandWeight j
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Hprice" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ w)) : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "P" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy
local notation "Q" => fun d : ℝ => cirClosedEnergyGraph_priceShiftDual hν hr j d heavy

/-- Zero price displacement fixes both coordinates of the physical time graph. -/
theorem cirZeroTracePriceShift_zero_apply (u : G) : cirZeroTracePriceShift hν hr j heavy 0 u = u := by
  let W := cirClosedEnergyGraph_priceShiftAdjoint hν hr j 0 heavy
  have hI : Function.Injective J := by
    intro x y he
    have hz : J (x-y) = 0 := by rw [map_sub,he,sub_self]
    have hm : J (x-y) (x-y) = 0 := by rw [hz,zero_apply]
    rw [hilbertPivotMass_apply,real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at hm
    exact sub_eq_zero.mp (cirClosedEnergyGraph_state_injective hν hr j heavy (hm.trans (map_zero S).symm))
  have hP := cirClosedEnergyGraph_priceShift_zero hν hr j heavy
  have hW := adjoint_identity J hI (fun x y => real_inner_comm (S y) (S x)) (P 0) W hP
    (hilbertPivotMass_cirPriceShift hν hr j 0 heavy)
  have hQ : Q 0 = ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ) := by
    ext f v : 2
    change f (W v) = f v
    rw [hW,ContinuousLinearMap.id_apply]
  exact zeroTraceTimeGraphMap_identity J 0 (P 0) (Q 0) (hilbertPivotMass_comp_cirPriceShift hν hr j 0 heavy)
    hP hQ u

/-- The factor-moment trace and the trace of the strong price derivative
satisfy the ordinary weak derivative identity at every time. -/
theorem exists_cirContinuousFactorMomentDerivativePair (hT : 0 < T)
    {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (u v : G)
    (hD : HasDerivAt (fun d => cirZeroTracePriceShift hν hr j heavy d u) v 0) :
    let M := cirClosedEnergyFactorMoment hν hr j heavy hψ 0
    let K := Real.sqrt 2*Real.sqrt (∫ y, (ψ y)^2 ∂γ)
    ∃ c c' : C(Icc (0 : ℝ) T,Hprice),
      c ⟨0,le_rfl,hT.le⟩ = 0 ∧ c' ⟨0,le_rfl,hT.le⟩ = 0 ∧
      (fun t => c (clampTimeInterval hT.le t)) =ᵐ[τ] (fun t => M (u.val.1 t)) ∧
      (fun t => c' (clampTimeInterval hT.le t)) =ᵐ[τ] (fun t => M (v.val.1 t)) ∧
      ‖c‖ ≤ K*‖u‖ ∧ ‖c'‖ ≤ K*‖v‖ ∧
      ∀ (t : Icc (0 : ℝ) T) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, c' t x*φ x) = -(∫ x, c t x*deriv φ x) := by
  intro M K
  have htrace (g : G) : ∃ f : C(Icc (0 : ℝ) T,Hprice), f ⟨0,le_rfl,hT.le⟩ = 0 ∧
      (fun t => f (clampTimeInterval hT.le t)) =ᵐ[τ] (fun t => M (g.val.1 t)) ∧ ‖f‖ ≤ K*‖g‖ :=
    @exists_cirZeroTraceFactorMoment ν rate T hν hr j heavy _ hT.le ψ hψ g
  let c := (htrace u).choose
  let c' := (htrace v).choose
  have hc := (htrace u).choose_spec.2.1
  have hc' := (htrace v).choose_spec.2.1
  have hcb := (htrace u).choose_spec.2.2
  have hcb' := (htrace v).choose_spec.2.2
  refine ⟨c,c',(htrace u).choose_spec.1,(htrace v).choose_spec.1,hc,hc',hcb,hcb',?_⟩
  intro t φ hφ hφC
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  have hw : Continuous w := by unfold cirPriceBandWeight; fun_prop
  have hp (x : ℝ) : 0 < w x := Real.exp_pos _
  have hClamp : clampTimeInterval hT.le =ᵐ[τ] projIcc 0 T hT.le := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    exact (clampTimeInterval_apply_of_mem hT.le ht').trans (projIcc_of_mem hT.le ht').symm
  have H (f : C(Icc (0 : ℝ) T,Hprice)) (g : G) (hg :
      (fun t => f (clampTimeInterval hT.le t)) =ᵐ[τ] fun t => M (g.val.1 t)) :
      (fun t => f (projIcc 0 T hT.le t)) =ᵐ[τ] fun t => M (g.val.1 t) :=
    (hClamp.fun_comp f).symm.trans hg
  exact continuousMomentTrace_weakPriceDerivative hT hw hp J P Q
    (fun d => hilbertPivotMass_comp_cirPriceShift hν hr j d heavy) M
    (fun d x => cirClosedEnergyFactorMoment_priceShift_ae hν hr j d heavy hψ 0 x) u v
    (cirZeroTracePriceShift_zero_apply hν hr j heavy u) hD c c' (H c u hc) (H c' v hc') hφ hφC t

end DufetelleMath.MathematicalFinance

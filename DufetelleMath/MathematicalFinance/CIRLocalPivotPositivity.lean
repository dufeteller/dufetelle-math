/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakNegativePartTimeEnergy
import DufetelleMath.MathematicalFinance.CIRNegativePartMeasurability
import Foundations.Analysis.NegativePartEnergyGronwall

/-! Nonnegative pivot traces for weak local CIR evolution. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLocalPositivityGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLocalPositivityGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "U" => (Lp V 2 (volume : Measure ℝ) : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "A" => fun a D c L σ q (t : ℝ) => cirLocalSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t)

/-- Under a Gårding estimate for the frozen local coefficients, a weak
homogeneous CIR evolution with nonnegative initial trace has nonnegative
density at every time, including the endpoints. -/
theorem ae_nonneg_cirLocalEvolution_pivotTrace
    (a D c L σ q : ℝ → B) {κ k : ℝ} (hκ : 0 ≤ κ) (hk : 0 ≤ k)
    (u₀ : V) (u : U) (tr : C(Icc (0 : ℝ) T,H))
    {w : ℝ → V →L[ℝ] ℝ} (hw : MemLp w 2 volume) (mw : StronglyMeasurable w)
    (hp : ∀ᵐ t ∂τ, J (u t-u₀) = ∫ s in 0..t, w s)
    (htr : ∀ᵐ t ∂τ, tr (clampTimeInterval hT t) = S (u t))
    (hG : ∀ᵐ t ∂τ, ∀ v : V, κ*‖v‖^2 ≤ A a D c L σ q t v v + k/2*‖S v‖^2)
    (hEq : ∀ᵐ t ∂τ, ∀ v : V, w t v + A a D c L σ q t (u t) v = 0)
    (hInit : ∀ᵐ z ∂μe, 0 ≤ tr ⟨0,left_mem_Icc.mpr hT⟩ z) :
    ∀ t : Icc (0 : ℝ) T, ∀ᵐ z ∂μe, 0 ≤ tr t z := by
  let p (t : ℝ) := tr (clampTimeInterval hT t)
  let v (t : ℝ) := cirEnergyNegativePart j heavy (u t)
  have hv : MemLp v 2 volume := memLp_cirEnergyNegativePart hν hr j heavy (Lp.memLp u)
  have hpv : ∀ᵐ t ∂τ, S (v t) = Lp.negPart (p t) := htr.mono fun t ht => by
    exact (cirEnergyNegativePart_value j heavy (u t)).trans (congrArg Lp.negPart ht.symm)
  have cv : Continuous p := tr.continuous.comp (clampTimeInterval hT).continuous
  have hp₀ : Lp.negPart (p 0) = 0 := by
    apply Lp.ext
    have hr₀ : p 0 = tr ⟨0,left_mem_Icc.mpr hT⟩ := by
      exact congrArg tr (clampTimeInterval_apply_of_mem hT (left_mem_Icc.mpr hT))
    have hpos : ∀ᵐ z ∂μe, 0 ≤ p 0 z := hr₀ ▸ hInit
    filter_upwards [hpos,Lp.coeFn_negPart_eq_max (p 0),Lp.coeFn_zero ℝ 2 μe] with z hz hneg h0
    rw [hneg,max_eq_right (neg_nonpos.mpr hz)]
    exact h0.symm
  have ev₀ : negativePartEnergy (p 0) = 0 := by simp [negativePartEnergy,hp₀]
  have hpoint : ∀ᵐ t ∂τ, -(w t (v t)) ≤ k*negativePartEnergy (p t) := by
    filter_upwards [hG,hEq,hpv] with t hGt hEt hnt
    have hloc := cirLocalSpatialForm_negativePart hν hr j heavy ξ (a t) (D t) (c t) (L t) (σ t) (q t) (u t)
    change A a D c L σ q t (u t) (v t) = -A a D c L σ q t (v t) (v t) at hloc
    have hbudget := hGt (v t)
    have hnon : 0 ≤ κ*‖v t‖^2 := mul_nonneg hκ (sq_nonneg _)
    rw [hnt] at hbudget
    have he := hEt (v t)
    dsimp only [negativePartEnergy]
    linarith only [hloc,hbudget,hnon,he]
  refine ae_nonneg_of_negativePartEnergy_gronwall hT hk tr (fun t ht => ?_)
  have hinc := negativePartEnergy_increment_le_of_weakPrimitive hT
    (cirClosedEnergyGraph_component ν rate μe 0) u₀ u p cv hw mw hv hp htr hpv t ht
  rw [ev₀,sub_zero] at hinc
  let BA : V →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ := -(ContinuousLinearMap.apply ℝ ℝ)
  have iTest : Integrable (fun s => -(w s (v s))) (volume.restrict (Ioc 0 t)) :=
    (memLp_one_iff_integrable.mp (BA.memLp_of_bilin 1 hv hw)).mono_measure Measure.restrict_le_self
  have cEnergy : Continuous (fun s => negativePartEnergy (p s)) :=
    ((Lp.continuous_negPart.comp cv).norm.pow 2).div_const 2
  have iEnergy : Integrable (fun s => k*negativePartEnergy (p s)) (volume.restrict (Ioc 0 t)) :=
    (continuous_const.mul cEnergy).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmon : volume.restrict (Ioc (0 : ℝ) t) ≤ τ :=
    Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  have hbound := integral_mono_ae iTest iEnergy (ae_mono hmon hpoint)
  have h := hinc.trans hbound
  simp only [negativePartEnergy,integral_const_mul,integral_div] at h
  change ‖Lp.negPart (p t)‖^2 ≤ k*(∫ s in Ioc 0 t, ‖Lp.negPart (p s)‖^2)
  linarith only [h]

end DufetelleMath.MathematicalFinance

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHigherEnergyEmbedding
import DufetelleMath.MathematicalFinance.TangentWeightedBalance
import Foundations.Analysis.TimeEnergyRegularity
import Mathlib.Data.Fin.VecNotation

/-! First spatial derivatives from the order-zero strong graph to the energy graph. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped InnerProductSpace ContDiff

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private abbrev E := periodicSobolevH1 1 1
private abbrev F := periodicSobolevHminusOne 1 1
private abbrev X := PeriodicRectangleL2 1 1
private abbrev Smooth := smoothPeriodicFunctions 1 1

/-- Pair the value of the source against minus the corresponding derivative
of the energy test. The two indices denote price and factor, respectively. -/
def periodicSobolevH0WeakDerivative (i : Fin 2) : H 0 →L[ℝ] F :=
  let α : PeriodicDerivativeIndex 0 := ⟨(0,0), by simp⟩
  let value := (ContinuousLinearMap.proj α).comp (H 0).subtypeL
  let extract : (X × X) →L[ℝ] X :=
    if i = 0 then ContinuousLinearMap.fst ℝ X X else ContinuousLinearMap.snd ℝ X X
  let gradient := extract.comp ((ContinuousLinearMap.snd ℝ X (X × X)).comp E.subtypeL)
  ((ContinuousLinearMap.compL ℝ E X ℝ).flip gradient).comp
    ((innerSL ℝ).comp ((-ContinuousLinearMap.id ℝ X).comp value))

/-- The order-two value field can be differentiated into the original
periodic energy Sobolev space. -/
def periodicSobolevH2EnergyDerivative (i : Fin 2) : H 2 →L[ℝ] E :=
  let D : H 2 →L[ℝ] H 1 := if i = 0 then periodicSobolevHnDx 1 1 1 else periodicSobolevHnDy 1 1 1
  (periodicSobolevHnToH1 1 1 le_rfl).comp D

private theorem unit_inner_smooth {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ⟪(continuous_memLp_periodicRectangle 1 1 hf).toLp f,
       (continuous_memLp_periodicRectangle 1 1 hg).toLp g⟫_ℝ =
      ∫ z, g z * f z ∂rectangleMeasure 1 1 := by
  let μ := (cellMeasure 1).prod (cellMeasure 1)
  have eμ : μ = rectangleMeasure 1 1 := by
    change (cellMeasure 1).prod (cellMeasure 1) = rectangleMeasure 1 1
    rw [normalized_rectangle_measure]
    simp
  rw [L2.inner_def, ← eμ]
  apply integral_congr_ae
  filter_upwards [(continuous_memLp_periodicRectangle 1 1 hf).coeFn_toLp,
    (continuous_memLp_periodicRectangle 1 1 hg).coeFn_toLp] with z h₁ h₂
  rw [h₁,h₂,Real.inner_apply]
  exact mul_comm _ _

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3500000 in
/-- The order-zero value injection and spatial weak derivative commute
with the mass map by periodic integration by parts. -/
theorem periodicSobolevH2EnergyDerivative_mass (i : Fin 2) :
    (periodicSobolevMass 1 1).comp (periodicSobolevH2EnergyDerivative i) =
      (periodicSobolevH0WeakDerivative i).comp
        (periodicSobolevHnRestrict 1 1 (Nat.zero_le 2)) := by
  let D := periodicSobolevH2EnergyDerivative i
  let Q := periodicSobolevH0WeakDerivative i
  let R := periodicSobolevHnRestrict 1 1 (Nat.zero_le 2)
  let A := (periodicSobolevMass 1 1).comp D
  let B := Q.comp R
  let j₂ := smoothPeriodicHigherSobolevLinearMap 1 1 2
  let j := smoothPeriodicSobolevLinearJet 1 1
  apply ContinuousLinearMap.ext
  intro u
  change A u = B u
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 2).induction_on u
    (isClosed_eq A.continuous B.continuous) fun f => ?_
  apply ContinuousLinearMap.ext
  intro v
  change A (j₂ f) v = B (j₂ f) v
  refine (denseRange_smoothPeriodicSobolevLinearJet 1 1).induction_on v
    (isClosed_eq (A (j₂ f)).continuous (B (j₂ f)).continuous) fun g => ?_
  have restr : R (j₂ f) = smoothPeriodicHigherSobolevLinearMap 1 1 0 f :=
    periodicSobolevHnRestrict_on_smooth 1 1 (Nat.zero_le 2) f
  change periodicSobolevMass 1 1 (D (j₂ f)) (j g) = Q (R (j₂ f)) (j g)
  rw [restr, periodicSobolevMass_apply]
  fin_cases i
  · have eD : D (j₂ f) = j ⟨partialX f.val, smooth_partialX _ f.prop.1,
        periodicXY_partialX _ 1 1 f.prop.1 f.prop.2⟩ := by
      change periodicSobolevHnToH1 1 1 le_rfl (periodicSobolevHnDx 1 1 1 (j₂ f)) = _
      rw [periodicSobolevHnDx_on_smooth]
      rfl
    rw [eD]
    change ⟪(continuous_memLp_periodicRectangle 1 1 (smooth_partialX _ f.prop.1).continuous).toLp _,
        (continuous_memLp_periodicRectangle 1 1 g.prop.1.continuous).toLp _⟫_ℝ =
      ⟪ -((continuous_memLp_periodicRectangle 1 1 f.prop.1.continuous).toLp _),
        (continuous_memLp_periodicRectangle 1 1 (smooth_partialX _ g.prop.1).continuous).toLp _⟫_ℝ
    rw [inner_neg_left,
      unit_inner_smooth (smooth_partialX _ f.prop.1).continuous g.prop.1.continuous,
      unit_inner_smooth f.prop.1.continuous (smooth_partialX _ g.prop.1).continuous]
    simpa [partialY] using tangent_divergence_pairing 1 1 zero_lt_one zero_lt_one g.val f.val 0
      g.prop.1 f.prop.1 contDiff_const g.prop.2 f.prop.2
      (show PeriodicXY (0 : ℝ × ℝ → ℝ) 1 1 from ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
  · have eD : D (j₂ f) = j ⟨partialY f.val, smooth_partialY _ f.prop.1,
        periodicXY_partialY _ 1 1 f.prop.1 f.prop.2⟩ := by
      change periodicSobolevHnToH1 1 1 le_rfl (periodicSobolevHnDy 1 1 1 (j₂ f)) = _
      rw [periodicSobolevHnDy_on_smooth]
      rfl
    rw [eD]
    change ⟪(continuous_memLp_periodicRectangle 1 1 (smooth_partialY _ f.prop.1).continuous).toLp _,
        (continuous_memLp_periodicRectangle 1 1 g.prop.1.continuous).toLp _⟫_ℝ =
      ⟪ -((continuous_memLp_periodicRectangle 1 1 f.prop.1.continuous).toLp _),
        (continuous_memLp_periodicRectangle 1 1 (smooth_partialY _ g.prop.1).continuous).toLp _⟫_ℝ
    rw [inner_neg_left,
      unit_inner_smooth (smooth_partialY _ f.prop.1).continuous g.prop.1.continuous,
      unit_inner_smooth f.prop.1.continuous (smooth_partialY _ g.prop.1).continuous]
    simpa [partialX] using tangent_divergence_pairing 1 1 zero_lt_one zero_lt_one g.val 0 f.val
      g.prop.1 contDiff_const f.prop.1 g.prop.2
      (show PeriodicXY (0 : ℝ × ℝ → ℝ) 1 1 from ⟨fun _ _ => rfl, fun _ _ => rfl⟩) f.prop.2

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1900000 in
/-- Weak spatial differentiation preserves the zero initial trace at the
interface between the order-zero strong graph and the energy graph. -/
def periodicHigherEnergyWeakDerivative (T : ℝ) (i : Fin 2) :
    periodicHigherEnergyGraph 1 1 T 0 →L[ℝ] periodicEnergyGraph 1 1 T :=
  let μ := volume.restrict (Ioc 0 T)
  @Analysis.zeroTraceTimeGraphMap (H 0)
    (inferInstanceAs (NormedAddCommGroup (H 0))) (inferInstanceAs (NormedSpace ℝ (H 0))) μ inferInstance inferInstance
    (H 2) E F (inferInstanceAs (NormedAddCommGroup (H 2))) (inferInstanceAs (NormedSpace ℝ (H 2)))
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
    (inferInstanceAs (NormedAddCommGroup F)) (inferInstanceAs (NormedSpace ℝ F))
    (completeSpace_periodicSobolevHn 1 1 0) (inferInstanceAs (CompleteSpace (E →L[ℝ] ℝ)))
    (periodicSobolevHnRestrict 1 1 (Nat.zero_le 2)) (periodicSobolevMass 1 1) 0
    (periodicSobolevH2EnergyDerivative i) (periodicSobolevH0WeakDerivative i)
    (periodicSobolevH2EnergyDerivative_mass i)

/-- The order-one derivative tuple and the original energy Sobolev
space have the same maximum coordinate norm. -/
theorem norm_periodicSobolevHnToH1_one_eq (u : H 1) :
    ‖periodicSobolevHnToH1 1 1 le_rfl u‖ = ‖u‖ := by
  let v := periodicSobolevHnToH1 1 1 le_rfl u
  refine le_antisymm (norm_periodicSobolevHnToH1_apply_le 1 1 le_rfl u) ?_
  change ‖u.val‖ ≤ ‖v‖
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr ?_
  intro α
  rcases α with ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,hij⟩
  change i + j ≤ 1 at hij
  have ei : i = 0 ∨ i = 1 := by omega
  have ej : j = 0 ∨ j = 1 := by omega
  rcases ei with rfl | rfl <;> rcases ej with rfl | rfl
  · change ‖v.val.1‖ ≤ max ‖v.val.1‖ (max ‖v.val.2.1‖ ‖v.val.2.2‖)
    exact le_max_left _ _
  · change ‖v.val.2.2‖ ≤ max ‖v.val.1‖ (max ‖v.val.2.1‖ ‖v.val.2.2‖)
    exact (le_max_right _ _).trans (le_max_right _ _)
  · change ‖v.val.2.1‖ ≤ max ‖v.val.1‖ (max ‖v.val.2.1‖ ‖v.val.2.2‖)
    exact (le_max_left _ _).trans (le_max_right _ _)
  · omega

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The order-two spatial Bochner norm is controlled by the three value
fields in the energy graph. This is the first step from weak to strong
regularity. -/
theorem norm_periodicHigherEnergyGraph_zero_value_le (T : ℝ)
    (u : periodicHigherEnergyGraph 1 1 T 0) :
    ‖u.val.1‖ ≤ ‖(periodicHigherEnergyToEnergyGraph 1 1 T 0 u).val.1‖ +
      ‖(periodicHigherEnergyWeakDerivative T 0 u).val.1‖ +
      ‖(periodicHigherEnergyWeakDerivative T 1 u).val.1‖ := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let A := periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide)
  let P := periodicSobolevHnToH1 1 1 (show 1 ≤ 1 by decide)
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ 1)
  let Dx := periodicSobolevHnDx 1 1 1
  let Dy := periodicSobolevHnDy 1 1 1
  let v := u.val.1
  have he (f : Lp (H 1) 2 μ) : ‖f‖ = ‖P.compLpL 2 μ f‖ := by
    refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_)
    all_goals
      filter_upwards [P.coeFn_compLpL f] with t ht
      rw [ht, norm_periodicSobolevHnToH1_one_eq]
  have eR : A.compLpL 2 μ v = P.compLpL 2 μ (R.compLpL 2 μ v) := by
    apply Lp.ext
    filter_upwards [A.coeFn_compLpL v, R.coeFn_compLpL v,
      P.coeFn_compLpL (R.compLpL 2 μ v)] with t hA hR hP
    rw [hA, hP, hR]
    rfl
  have ex : (periodicHigherEnergyWeakDerivative T 0 u).val.1 =
      P.compLpL 2 μ (Dx.compLpL 2 μ v) := by
    change (periodicSobolevH2EnergyDerivative 0).compLpL 2 μ v =
      P.compLpL 2 μ (Dx.compLpL 2 μ v)
    apply Lp.ext
    filter_upwards [(periodicSobolevH2EnergyDerivative 0).coeFn_compLpL v, Dx.coeFn_compLpL v,
      P.coeFn_compLpL (Dx.compLpL 2 μ v)] with t hD hx hp
    change ((periodicSobolevH2EnergyDerivative 0).compLpL 2 μ v) t =
      (P.compLpL 2 μ (Dx.compLpL 2 μ v)) t
    rw [hD, hp, hx]
    rfl
  have ey : (periodicHigherEnergyWeakDerivative T 1 u).val.1 =
      P.compLpL 2 μ (Dy.compLpL 2 μ v) := by
    change (periodicSobolevH2EnergyDerivative 1).compLpL 2 μ v =
      P.compLpL 2 μ (Dy.compLpL 2 μ v)
    apply Lp.ext
    filter_upwards [(periodicSobolevH2EnergyDerivative 1).coeFn_compLpL v, Dy.coeFn_compLpL v,
      P.coeFn_compLpL (Dy.compLpL 2 μ v)] with t hD hy hp
    change ((periodicSobolevH2EnergyDerivative 1).compLpL 2 μ v) t =
      (P.compLpL 2 μ (Dy.compLpL 2 μ v)) t
    rw [hD, hp, hy]
    rfl
  let n : Lp E 2 μ → ℝ := norm
  have hnR : ‖R.compLpL 2 μ v‖ = ‖(periodicHigherEnergyToEnergyGraph 1 1 T 0 u).val.1‖ :=
    (he (R.compLpL 2 μ v)).trans (congrArg n eR.symm)
  have hnX : ‖Dx.compLpL 2 μ v‖ = ‖(periodicHigherEnergyWeakDerivative T 0 u).val.1‖ :=
    (he (Dx.compLpL 2 μ v)).trans (congrArg n ex.symm)
  have hnY : ‖Dy.compLpL 2 μ v‖ = ‖(periodicHigherEnergyWeakDerivative T 1 u).val.1‖ :=
    (he (Dy.compLpL 2 μ v)).trans (congrArg n ey.symm)
  have hn := congrArg₂ (fun x y : ℝ => x + y) (congrArg₂ (fun x y : ℝ => x + y) hnR hnX) hnY
  exact (norm_periodicSobolevHn_succ_lp_le 1 1 1 v).trans_eq hn

local instance highSourceFormNorm : NormedAddCommGroup (H 2 →L[ℝ] H 0) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H 2) (H 0) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

local instance energySourceFormNorm : NormedAddCommGroup (E →L[ℝ] F) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ E F inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The order-zero strong graph has an a priori estimate as soon as the
energy graph does and the two spatial commutators are bounded by the
energy Sobolev norm. The bound includes the strong time derivative. -/
theorem exists_periodicHigherEnergyGraph_zero_bound {T : ℝ}
    (A : BoundedContinuousFunction ℝ (H 2 →L[ℝ] H 0))
    (B : BoundedContinuousFunction ℝ (E →L[ℝ] F))
    (h₀ : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ v : H 2,
      periodicSobolevHnToHminusOne 1 1 0 (A t v) =
        B t (periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide) v))
    (C : Fin 2 → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hcomm : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ v : H 2,
      ‖B t (periodicSobolevH2EnergyDerivative i v) - periodicSobolevH0WeakDerivative i (A t v)‖ ≤
        C i * ‖periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide) v‖)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hlower : ∀ u : periodicEnergyGraph 1 1 T, ‖u‖ ≤ K₀ * ‖periodicWeakTimeOperatorPath 1 1 T B u‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : periodicHigherEnergyGraph 1 1 T 0,
      ‖u‖ ≤ K * ‖periodicHigherTimeOperatorPath 1 1 T 0 A u‖ := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let J := periodicSobolevHnRestrict 1 1 (Nat.zero_le 2)
  let J' := periodicSobolevMass 1 1
  let P : Fin 3 → H 2 →L[ℝ] E :=
    ![periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide),
      periodicSobolevH2EnergyDerivative 0, periodicSobolevH2EnergyDerivative 1]
  let Q : Fin 3 → H 0 →L[ℝ] F :=
    ![periodicSobolevHnToHminusOne 1 1 0, periodicSobolevH0WeakDerivative 0, periodicSobolevH0WeakDerivative 1]
  let D : Fin 3 → ℝ := ![0,C 0,C 1]
  have hD (i : Fin 3) : 0 ≤ D i := by
    fin_cases i
    · exact le_rfl
    · exact hC 0
    · exact hC 1
  have hJ (i : Fin 3) : J'.comp (P i) = (Q i).comp J := by
    fin_cases i
    · apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      rfl
    · exact periodicSobolevH2EnergyDerivative_mass 0
    · exact periodicSobolevH2EnergyDerivative_mass 1
  have h (i : Fin 3) : ∀ᵐ t ∂μ, ∀ v : H 2,
      ‖B t (P i v) - Q i (A t v)‖ ≤ D i * ‖P 0 v‖ := by
    fin_cases i
    · filter_upwards [h₀] with t ht v
      change ‖B t (P 0 v) - Q 0 (A t v)‖ ≤ 0 * ‖P 0 v‖
      have e : Q 0 (A t v) = B t (P 0 v) := ht v
      have ez : B t (P 0 v) - B t (P 0 v) = 0 := sub_self (B t (P 0 v))
      have en : ‖(0 : F)‖ = 0 := ContinuousLinearMap.opNorm_zero
      rw [e, ez, en, zero_mul]
    · exact hcomm 0
    · exact hcomm 1
  have hvalue (u : periodicHigherEnergyGraph 1 1 T 0) :
      ‖u.val.1‖ ≤ ∑ i, ‖(P i).compLpL 2 μ u.val.1‖ := by
    rw [Fin.sum_univ_succ]
    have e : (∑ i : Fin 2, ‖(P i.succ).compLpL 2 μ u.val.1‖) =
        ‖(P 1).compLpL 2 μ u.val.1‖ + ‖(P 2).compLpL 2 μ u.val.1‖ := Fin.sum_univ_two _
    rw [e, ← add_assoc]
    exact norm_periodicHigherEnergyGraph_zero_value_le T u
  let q (i : Fin 3) : Lp (H 0) 2 μ →L[ℝ] Lp F 2 μ :=
    @ContinuousLinearMap.compLpL ℝ (H 0) F _ 2 μ
      (inferInstanceAs (NormedAddCommGroup (H 0))) (inferInstanceAs (NormedAddCommGroup F))
      ℝ ℝ inferInstance inferInstance (inferInstanceAs (NormedSpace ℝ (H 0)))
      (inferInstanceAs (NormedSpace ℝ F)) (RingHom.id ℝ) inferInstance inferInstance (Q i)
  let K₁ := ∑ i : Fin 3, K₀ * (‖q i‖ + D i * (K₀ * ‖q 0‖))
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg fun i _ =>
    mul_nonneg hK₀ (add_nonneg (q i).opNorm_nonneg (mul_nonneg (hD i) (mul_nonneg hK₀ (q 0).opNorm_nonneg)))
  refine ⟨max K₁ (1 + ‖A‖ * K₁), hK₁.trans (le_max_left _ _), fun u => ?_⟩
  exact @Analysis.norm_timeEnergyGraph_le_of_lower_graph_estimate (H 2) (H 0) E F
    (inferInstanceAs (NormedAddCommGroup (H 2))) (inferInstanceAs (NormedSpace ℝ (H 2)))
    (inferInstanceAs (NormedAddCommGroup (H 0))) (inferInstanceAs (NormedSpace ℝ (H 0)))
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
    (inferInstanceAs (NormedAddCommGroup F)) (inferInstanceAs (NormedSpace ℝ F))
    (completeSpace_periodicSobolevHn 1 1 0) (inferInstanceAs (CompleteSpace (E →L[ℝ] ℝ)))
    μ inferInstance inferInstance (Fin 3) inferInstance 0 J J' 0 A B P Q hJ h₀ D hD h K₀ hK₀ hlower u (hvalue u)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2200000 in
/-- Differentiating a full order-one jet and pairing its value agrees with
the weak derivative of the restricted order-zero jet. -/
theorem periodicSobolevH0WeakDerivative_restrict (i : Fin 2) (u : H 1) :
    periodicSobolevH0WeakDerivative i (periodicSobolevHnRestrict 1 1 (Nat.zero_le 1) u) =
      periodicSobolevHnToHminusOne 1 1 0
        ((if i = 0 then periodicSobolevHnDx 1 1 0 else periodicSobolevHnDy 1 1 0) u) := by
  let R := periodicSobolevHnRestrict 1 1 (Nat.zero_le 1)
  let Q := periodicSobolevH0WeakDerivative i
  let Z := periodicSobolevHnToHminusOne 1 1 0
  let D := if i = 0 then periodicSobolevHnDx 1 1 0 else periodicSobolevHnDy 1 1 0
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 1
  let j₂ := smoothPeriodicHigherSobolevLinearMap 1 1 2
  change (Q.comp R) u = (Z.comp D) u
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 1).induction_on u
    (isClosed_eq (Q.comp R).continuous (Z.comp D).continuous) fun f => ?_
  have em : periodicSobolevMass 1 1 (periodicSobolevH2EnergyDerivative i (j₂ f)) =
      Q (periodicSobolevHnRestrict 1 1 (Nat.zero_le 2) (j₂ f)) :=
    DFunLike.congr_fun (periodicSobolevH2EnergyDerivative_mass i) (j₂ f)
  change Q (R (j f)) = Z (D (j f))
  have er : R (j f) = periodicSobolevHnRestrict 1 1 (Nat.zero_le 2) (j₂ f) := by
    change periodicSobolevHnRestrict 1 1 (Nat.zero_le 1) (j f) = _
    simp only [j, j₂, periodicSobolevHnRestrict_on_smooth]
  rw [er, ← em]
  apply ContinuousLinearMap.ext
  intro v
  fin_cases i <;> rfl

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2000000 in
/-- The two mixed derivatives commute as maps from the order-one
spatial graph to the energy dual. -/
theorem periodicSobolevH0WeakDerivative_dx_comp_dy (u : H 1) :
    periodicSobolevH0WeakDerivative 0 (periodicSobolevHnDy 1 1 0 u) =
      periodicSobolevH0WeakDerivative 1 (periodicSobolevHnDx 1 1 0 u) := by
  let Qx := periodicSobolevH0WeakDerivative 0
  let Qy := periodicSobolevH0WeakDerivative 1
  let Z := periodicSobolevHnToHminusOne 1 1 0
  let X := periodicSobolevHnDx 1 1 0
  let Y := periodicSobolevHnDy 1 1 0
  let R := periodicSobolevHnRestrict 1 1 (Nat.zero_le 1)
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 1
  let j₀ := smoothPeriodicHigherSobolevLinearMap 1 1 0
  change (Qx.comp Y) u = (Qy.comp X) u
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 1).induction_on u
    (isClosed_eq (Qx.comp Y).continuous (Qy.comp X).continuous) fun f => ?_
  let fx : Smooth := ⟨partialX f.val, smooth_partialX _ f.prop.1, periodicXY_partialX _ 1 1 f.prop.1 f.prop.2⟩
  let fy : Smooth := ⟨partialY f.val, smooth_partialY _ f.prop.1, periodicXY_partialY _ 1 1 f.prop.1 f.prop.2⟩
  have ex : X (j f) = R (j fx) := by
    simp only [X, R, j, fx, periodicSobolevHnDx_on_smooth, periodicSobolevHnRestrict_on_smooth]
  have ey : Y (j f) = R (j fy) := by
    simp only [Y, R, j, fy, periodicSobolevHnDy_on_smooth, periodicSobolevHnRestrict_on_smooth]
  have hx : Qx (R (j fy)) = Z (X (j fy)) := periodicSobolevH0WeakDerivative_restrict 0 (j fy)
  have hy : Qy (R (j fx)) = Z (Y (j fx)) := periodicSobolevH0WeakDerivative_restrict 1 (j fx)
  change Qx (Y (j f)) = Qy (X (j f))
  rw [ex,ey,hx,hy]
  have eq : X (j fy) = Y (j fx) := by
    dsimp only [X, Y, j]
    rw [periodicSobolevHnDx_on_smooth, periodicSobolevHnDy_on_smooth]
    congr 1
    exact Subtype.ext (smooth_partialX_partialY_commute _ f.prop.1)
  exact congrArg (fun w : H 0 => Z w) eq

end
end DufetelleMath.MathematicalFinance

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerLinearEquiv
import Foundations.Analysis.TerminalTraceTransposition
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Integral representatives of Bochner dual functionals through Hilbert coordinates. -/

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace DufetelleMath.Analysis

noncomputable section

variable {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Inverse Riesz coordinates of a continuous linear form via a Hilbert model. -/
private def dualHilbertCoordinates (e : A ≃L[ℝ] H) : (A →L[ℝ] ℝ) ≃L[ℝ] H := by
  let S : (A →L[ℝ] ℝ) →L[ℝ] (H →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ H A ℝ).flip e.symm.toContinuousLinearMap
  let T : (H →L[ℝ] ℝ) →L[ℝ] (A →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ A H ℝ).flip e.toContinuousLinearMap
  let E := ContinuousLinearEquiv.equivOfInverse S T
    (fun a => ContinuousLinearMap.ext (fun x => congrArg a (e.symm_apply_apply x)))
    (fun b => ContinuousLinearMap.ext (fun x => congrArg b (e.apply_symm_apply x)))
  exact E.trans (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.symm

private theorem dualHilbertCoordinates_pair (e : A ≃L[ℝ] H) (f : A →L[ℝ] ℝ) (a : A) :
    ⟪dualHilbertCoordinates e f, e a⟫_ℝ = f a := by
  change ⟪(InnerProductSpace.toDual ℝ H).symm (f.comp e.symm.toContinuousLinearMap), e a⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]

/-- Riesz representation of a dual Bochner source in its original primal value space. -/
def bochnerDualRepresentative (e : A ≃L[ℝ] H)
    (adj : Lp (A →L[ℝ] ℝ) 2 μ →L[ℝ] ℝ) : Lp A 2 μ :=
  let E := bochnerContinuousLinearEquiv (dualHilbertCoordinates e) 2 μ
  let P := bochnerContinuousLinearEquiv e 2 μ
  P.symm ((InnerProductSpace.toDual ℝ (Lp H 2 μ)).symm (adj.comp E.symm.toContinuousLinearMap))

private theorem bochnerDualPair_ae (e : A ≃L[ℝ] H) (f : Lp (A →L[ℝ] ℝ) 2 μ) (u : Lp A 2 μ) :
    (fun t => ⟪bochnerContinuousLinearEquiv (dualHilbertCoordinates e) 2 μ f t,
      bochnerContinuousLinearEquiv e 2 μ u t⟫_ℝ) =ᵐ[μ] (fun t => f t (u t)) := by
  filter_upwards [(dualHilbertCoordinates e).toContinuousLinearMap.coeFn_compLpL f,
    e.toContinuousLinearMap.coeFn_compLpL u] with t hf ht
  change bochnerContinuousLinearEquiv (dualHilbertCoordinates e) 2 μ f t = _ at hf
  change bochnerContinuousLinearEquiv e 2 μ u t = _ at ht
  rw [hf, ht]
  exact dualHilbertCoordinates_pair e (f t) (u t)

/-- The pointwise duality product of two Bochner square-integrable paths
is integrable in their original value norms. -/
theorem integrable_bochnerDual_pair (e : A ≃L[ℝ] H) (f : Lp (A →L[ℝ] ℝ) 2 μ) (u : Lp A 2 μ) :
    Integrable (fun t => f t (u t)) μ :=
  (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (bochnerContinuousLinearEquiv (dualHilbertCoordinates e) 2 μ f)
    (bochnerContinuousLinearEquiv e 2 μ u)).congr (bochnerDualPair_ae e f u)

/-- The Bochner representative pairs pointwise with the original continuous linear forms. -/
theorem bochnerDualRepresentative_pair (e : A ≃L[ℝ] H)
    (adj : Lp (A →L[ℝ] ℝ) 2 μ →L[ℝ] ℝ) (f : Lp (A →L[ℝ] ℝ) 2 μ) :
    adj f = ∫ t, f t (bochnerDualRepresentative e adj t) ∂μ := by
  let E := bochnerContinuousLinearEquiv (dualHilbertCoordinates e) 2 μ
  let P := bochnerContinuousLinearEquiv e 2 μ
  let u := bochnerDualRepresentative e adj
  have hu : P u = (InnerProductSpace.toDual ℝ (Lp H 2 μ)).symm
      (adj.comp E.symm.toContinuousLinearMap) := P.apply_symm_apply _
  have hpair : adj f = ⟪E f, P u⟫_ℝ := by
    rw [real_inner_comm, hu, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, E.symm_apply_apply]
  rw [hpair, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (bochnerDualPair_ae e f u)

/-- Each dual source functional has exactly one Bochner representative. -/
theorem bochnerDualRepresentative_unique (e : A ≃L[ℝ] H)
    (adj : Lp (A →L[ℝ] ℝ) 2 μ →L[ℝ] ℝ) (u : Lp A 2 μ)
    (hu : ∀ f : Lp (A →L[ℝ] ℝ) 2 μ, adj f = ∫ t, f t (u t) ∂μ) :
    u = bochnerDualRepresentative e adj := by
  let E := bochnerContinuousLinearEquiv (dualHilbertCoordinates e) 2 μ
  let P := bochnerContinuousLinearEquiv e 2 μ
  have hpair (f : Lp (A →L[ℝ] ℝ) 2 μ) (w : Lp A 2 μ) :
      ⟪E f, P w⟫_ℝ = ∫ t, f t (w t) ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    exact integral_congr_ae (bochnerDualPair_ae e f w)
  apply P.injective
  apply (InnerProductSpace.toDual ℝ (Lp H 2 μ)).injective
  ext g
  simp only [InnerProductSpace.toDual_apply_apply]
  calc
    _ = ⟪g, P u⟫_ℝ := real_inner_comm _ _
    _ = adj (E.symm g) := by rw [hu (E.symm g), ← hpair, E.apply_symm_apply]
    _ = ⟪g, P (bochnerDualRepresentative e adj)⟫_ℝ := by
      rw [bochnerDualRepresentative_pair e adj (E.symm g), ← hpair, E.apply_symm_apply]
    _ = _ := real_inner_comm _ _

theorem bochnerDualRepresentative_sub (e : A ≃L[ℝ] H)
    (a b : Lp (A →L[ℝ] ℝ) 2 μ →L[ℝ] ℝ) :
    bochnerDualRepresentative e (a - b) = bochnerDualRepresentative e a - bochnerDualRepresentative e b := by
  simp only [bochnerDualRepresentative, ContinuousLinearMap.sub_comp, map_sub]

private theorem norm_dualHilbertCoordinates_symm_le (e : A ≃L[ℝ] H) :
    ‖(dualHilbertCoordinates e).symm.toContinuousLinearMap‖ ≤ ‖e.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  change ‖(dualHilbertCoordinates e).symm h a‖ ≤ (‖e.toContinuousLinearMap‖ * ‖h‖) * ‖a‖
  rw [← dualHilbertCoordinates_pair e, (dualHilbertCoordinates e).apply_symm_apply]
  calc
    _ ≤ ‖h‖ * ‖e a‖ := norm_inner_le_norm _ _
    _ ≤ ‖h‖ * (‖e.toContinuousLinearMap‖ * ‖a‖) :=
      mul_le_mul_of_nonneg_left (e.toContinuousLinearMap.le_opNorm a) (norm_nonneg _)
    _ = _ := by ring

/-- The representative bound records the two distortions of the Hilbert coordinates. -/
theorem norm_bochnerDualRepresentative_le (e : A ≃L[ℝ] H)
    (adj : Lp (A →L[ℝ] ℝ) 2 μ →L[ℝ] ℝ) :
    ‖bochnerDualRepresentative e adj‖ ≤
      ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ * ‖adj‖ := by
  let E := bochnerContinuousLinearEquiv (dualHilbertCoordinates e) 2 μ
  let P := bochnerContinuousLinearEquiv e 2 μ
  let r := (InnerProductSpace.toDual ℝ (Lp H 2 μ)).symm (adj.comp E.symm.toContinuousLinearMap)
  have hE : ‖E.symm.toContinuousLinearMap‖ ≤ ‖e.toContinuousLinearMap‖ :=
    (norm_bochnerContinuousLinearEquiv_symm_le (dualHilbertCoordinates e) 2 μ).trans
      (norm_dualHilbertCoordinates_symm_le e)
  have hP : ‖P.symm.toContinuousLinearMap‖ ≤ ‖e.symm.toContinuousLinearMap‖ :=
    norm_bochnerContinuousLinearEquiv_symm_le e 2 μ
  have hr : ‖r‖ ≤ ‖adj‖ * ‖e.toContinuousLinearMap‖ := by
    dsimp only [r]
    rw [LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
  change ‖P.symm r‖ ≤ _
  calc
    _ ≤ ‖P.symm.toContinuousLinearMap‖ * ‖r‖ := P.symm.toContinuousLinearMap.le_opNorm r
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * (‖adj‖ * ‖e.toContinuousLinearMap‖) :=
      mul_le_mul hP hr (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

/-- A dual Bochner functional has an integral representative with a prescribed norm bound. -/
def HasBoundedBochnerDualRepresentative
    (adj : Lp (A →L[ℝ] ℝ) 2 μ →L[ℝ] ℝ) (B : ℝ) : Prop :=
  ∃ u : Lp A 2 μ, (∀ f : Lp (A →L[ℝ] ℝ) 2 μ, adj f = ∫ t, f t (u t) ∂μ) ∧ ‖u‖ ≤ B

/-- Hilbert coordinates certify a bounded integral representation in the original value norm. -/
theorem hasBoundedBochnerDualRepresentative_of_equiv (e : A ≃L[ℝ] H)
    (adj : Lp (A →L[ℝ] ℝ) 2 μ →L[ℝ] ℝ) {B : ℝ}
    (hB : ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ * ‖adj‖ ≤ B) :
    HasBoundedBochnerDualRepresentative adj B :=
  ⟨bochnerDualRepresentative e adj, bochnerDualRepresentative_pair e adj,
    (norm_bochnerDualRepresentative_le e adj).trans hB⟩

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For an invertible state equation with bounded terminal trace, the
terminal payoff has a unique integral adjoint in the primal Bochner space. -/
theorem existsUnique_terminalTraceTransposition_bochner
    (e : A ≃L[ℝ] H) (L : X →L[ℝ] Lp (A →L[ℝ] ℝ) 2 μ) (hL : L.IsInvertible)
    (trace : X →L[ℝ] V) (Φ : V →L[ℝ] ℝ) {C : ℝ}
    (hC : ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ ≤ C) :
    ∃! u : Lp A 2 μ,
      (∀ z, (∫ t, (L z) t (u t) ∂μ) = Φ (trace z)) ∧
      ‖u‖ ≤ C * (‖Φ‖ * (‖trace‖ * ‖L.inverse‖)) := by
  let adj := terminalTraceTransposition L trace Φ
  let u := bochnerDualRepresentative e adj
  obtain ⟨ht, _, hb⟩ := terminalTraceTransposition_spec L hL trace Φ
  have hc : 0 ≤ C := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hC
  have hpair (z : X) : (∫ t, (L z) t (u t) ∂μ) = Φ (trace z) :=
    (bochnerDualRepresentative_pair e adj (L z)).symm.trans (ht z)
  have hnorm : ‖u‖ ≤ C * (‖Φ‖ * (‖trace‖ * ‖L.inverse‖)) :=
    (norm_bochnerDualRepresentative_le e adj).trans
      ((mul_le_mul_of_nonneg_right hC (norm_nonneg adj)).trans (mul_le_mul_of_nonneg_left hb hc))
  refine ⟨u, ⟨hpair,hnorm⟩, fun w hw => ?_⟩
  apply bochnerDualRepresentative_unique e adj
  intro f
  obtain ⟨z, rfl⟩ := hL.surjective f
  exact (ht z).trans (hw.1 z).symm

/-- Pull a continuous linear form back by a bounded linear transformation of its argument. -/
def bochnerAdjointPullback (P : A →L[ℝ] A) :
    Lp (A →L[ℝ] ℝ) 2 μ →L[ℝ] Lp (A →L[ℝ] ℝ) 2 μ :=
  ((ContinuousLinearMap.compL ℝ A A ℝ).flip P).compLpL 2 μ

/-- The representative of the pulled-back functional is the transformed
primal field, with no change of the underlying time measure. -/
theorem bochnerDualRepresentative_comp_pullback (e : A ≃L[ℝ] H)
    (P : A →L[ℝ] A) (adj : Lp (A →L[ℝ] ℝ) 2 μ →L[ℝ] ℝ) :
    bochnerDualRepresentative e (adj.comp (bochnerAdjointPullback P)) =
      P.compLpL 2 μ (bochnerDualRepresentative e adj) := by
  symm
  apply bochnerDualRepresentative_unique e
  intro f
  let C := (ContinuousLinearMap.compL ℝ A A ℝ).flip P
  let u := bochnerDualRepresentative e adj
  change adj (C.compLpL 2 μ f) = ∫ t, f t (P.compLpL 2 μ u t) ∂μ
  rw [bochnerDualRepresentative_pair e adj]
  apply integral_congr_ae
  filter_upwards [C.coeFn_compLpL (p := 2) f, P.coeFn_compLpL (p := 2) u] with t ht hv
  change C.compLpL 2 μ f t (u t) = _
  rw [ht,hv]
  rfl

/-- A perturbation of the terminal dual functional controls the change in
its primal representative in the original Bochner norm. -/
theorem norm_bochnerDualRepresentative_sub_le (e : A ≃L[ℝ] H)
    (a b : Lp (A →L[ℝ] ℝ) 2 μ →L[ℝ] ℝ) :
    ‖bochnerDualRepresentative e a - bochnerDualRepresentative e b‖ ≤
      ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ * ‖a-b‖ := by
  rw [← bochnerDualRepresentative_sub]
  exact norm_bochnerDualRepresentative_le e (a-b)

/-- When an invertible spatial change transports the test graph, the
source pairing and the trace consistently, the change in the primal
adjoint is controlled by the differences of operators and payoffs. -/
theorem norm_bochnerTerminalAdjoint_transport_sub_le (e : A ≃L[ℝ] H)
    (L K : X →L[ℝ] Lp (A →L[ℝ] ℝ) 2 μ) (hL : L.IsInvertible) (hK : K.IsInvertible)
    (trace : X →L[ℝ] V) (Φ Ψ : V →L[ℝ] ℝ) (P : A →L[ℝ] A)
    (hTransport : terminalTraceTransposition K trace Ψ =
      (terminalTraceTransposition L trace Φ).comp (bochnerAdjointPullback P)) :
    let a := terminalTraceTransposition L trace Φ
    let b := terminalTraceTransposition K trace Ψ
    let u := bochnerDualRepresentative e a
    ‖P.compLpL 2 μ u - u‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ *
      ((‖Ψ-Φ‖ * ‖trace‖ + ‖b‖ * ‖K-L‖) * ‖L.inverse‖) := by
  intro a b u
  have he : b = a.comp (bochnerAdjointPullback P) := hTransport
  have hu : bochnerDualRepresentative e b = P.compLpL 2 μ u := by
    rw [he]
    exact bochnerDualRepresentative_comp_pullback e P a
  rw [← hu]
  exact (norm_bochnerDualRepresentative_sub_le e b a).trans <|
    mul_le_mul_of_nonneg_left (norm_terminalTraceTransposition_sub_le L K hL hK trace Φ Ψ)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Linear control of the conjugated operator and payoff increments gives
linear control of the primal adjoint increment in the energy norm. -/
theorem norm_bochnerTerminalAdjoint_transport_sub_le_linear (e : A ≃L[ℝ] H)
    (L K : X →L[ℝ] Lp (A →L[ℝ] ℝ) 2 μ) (hL : L.IsInvertible) (hK : K.IsInvertible)
    (trace : X →L[ℝ] V) (Φ Ψ : V →L[ℝ] ℝ) (P : A →L[ℝ] A)
    (hTransport : terminalTraceTransposition K trace Ψ =
      (terminalTraceTransposition L trace Φ).comp (bochnerAdjointPullback P))
    (δ : ℝ) {C₁ C₂ C₃ : ℝ}
    (h₁ : ‖Ψ-Φ‖ ≤ C₁ * |δ|) (h₂ : ‖K-L‖ ≤ C₂ * |δ|)
    (h₃ : ‖terminalTraceTransposition K trace Ψ‖ ≤ C₃) :
    let u := bochnerDualRepresentative e (terminalTraceTransposition L trace Φ)
    ‖P.compLpL 2 μ u - u‖ ≤
      (‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ *
        ((C₁ * ‖trace‖ + C₃*C₂) * ‖L.inverse‖)) * |δ| := by
  intro u
  let b := terminalTraceTransposition K trace Ψ
  let D := ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖
  have hA : ‖Ψ-Φ‖ * ‖trace‖ ≤ (C₁*‖trace‖) * |δ| :=
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg trace)).trans_eq (by ring)
  have hB : ‖b‖ * ‖K-L‖ ≤ (C₃*C₂) * |δ| := by
    rw [mul_assoc]
    exact mul_le_mul h₃ h₂ (ContinuousLinearMap.opNorm_nonneg (K-L)) ((norm_nonneg b).trans h₃)
  have hsum : (‖Ψ-Φ‖ * ‖trace‖ + ‖b‖ * ‖K-L‖) ≤ (C₁*‖trace‖ + C₃*C₂) * |δ| :=
    (add_le_add hA hB).trans_eq (by ring)
  have hbound := norm_bochnerTerminalAdjoint_transport_sub_le e L K hL hK trace Φ Ψ P hTransport
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hstep := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hsum (ContinuousLinearMap.opNorm_nonneg L.inverse)) hD
  exact hbound.trans (by simpa only [D, mul_assoc, mul_left_comm, mul_comm] using hstep)

end

end DufetelleMath.Analysis

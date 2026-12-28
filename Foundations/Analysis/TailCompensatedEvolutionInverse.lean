/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedFormClassGardingInverse
import Foundations.Analysis.BoundedBochnerTimePath
import Foundations.Analysis.FixedPivotEmbedding

/-! A parabolic inverse with a positive potential compensating a tail cost. -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

namespace DufetelleMath.Analysis

variable {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {T : ℝ}

local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "P" => C(Icc (0 : ℝ) T,V →L[ℝ] Y)

noncomputable local instance tailCompensatedFormGroup : NormedAddCommGroup (V →L[ℝ] Y) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- The diagonal potential built from a bounded tail observation has
operator norm at most the square of the observation norm. -/
theorem norm_hilbertPivotMass_le_sq {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (D : X →L[ℝ] Z) :
    ‖hilbertPivotMass D‖ ≤ ‖D‖^2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) (norm_nonneg _)) fun v => ?_
  rw [hilbertPivotMass_apply]
  exact (norm_inner_le_norm (𝕜 := ℝ) (D u) (D v)).trans
    ((mul_le_mul (D.le_opNorm u) (D.le_opNorm v) (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- An added nonnegative tail potential gives a bounded parabolic inverse
as soon as its slope covers the original tail cost in the Gårding estimate. -/
theorem exists_tailCompensatedEvolutionClassEquiv (hT : 0 ≤ T) (S : V →L[ℝ] H) (hS : Function.Injective S)
    (D : V →L[ℝ] K) (A : P) {κ β C L Dmax : ℝ}
    (hκ : 0 < κ) (hβ : 0 ≤ β) (hL₀ : 0 ≤ L) (hL : C ≤ L)
    (hD : ‖D‖ ≤ Dmax) (hA : ∀ t u, κ*‖u‖^2 ≤ A t u u+β*‖S u‖^2+C*‖D u‖^2) :
    let A₁ := A+ContinuousMap.const (Icc (0 : ℝ) T) (L • hilbertPivotMass D)
    let M := ‖A‖+L*Dmax^2
    ∃ E : zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 ≃L[ℝ] Lp Y 2 τ,
      E.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) (boundedBochnerTimePath hT A₁) ∧
      ∀ f, ‖E.symm f‖ ≤ max (Real.exp ((2*β)*T)/κ) (1+M*Real.exp ((2*β)*T)/κ)*‖f‖ := by
  intro A₁ M
  let J := hilbertPivotMass S
  let Vtail := hilbertPivotMass D
  have hJ (u : V) (hu : u ≠ 0) : 0 < J u u := by
    rw [hilbertPivotMass_apply,real_inner_self_eq_norm_sq]
    refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun hz => hu (hS ?_))
    rw [hz,map_zero]
  have hSym : ∀ u v : V, J u v = J v u := by
    intro u v
    rw [hilbertPivotMass_apply,hilbertPivotMass_apply,real_inner_comm]
  have hG (t : Icc (0 : ℝ) T) (u : V) : κ*‖u‖^2 ≤ A₁ t u u+(2*β)/2*J u u := by
    have hpot := mul_le_mul_of_nonneg_right hL (sq_nonneg ‖D u‖)
    have he : A₁ t u u = A t u u+L*‖D u‖^2 := by
      change A t u u+L*(Vtail u u) = _
      rw [hilbertPivotMass_apply,real_inner_self_eq_norm_sq]
    rw [he,hilbertPivotMass_apply,real_inner_self_eq_norm_sq]
    linarith only [hA t u,hpot]
  obtain ⟨E,hE,hEbudget⟩ := exists_zeroTraceEvolutionClassEquiv_of_continuous_garding hT J hJ hSym A₁
    (boundedBochnerTimePath hT A₁) (boundedBochnerTimePath_ae hT A₁) (κ := κ) (k := 2*β) hκ (by positivity) hG
  have hM : ‖A₁‖ ≤ M := by
    have hN : ‖Vtail‖ ≤ Dmax^2 := (norm_hilbertPivotMass_le_sq D).trans
      (pow_le_pow_left₀ (norm_nonneg _) hD 2)
    have hTail : ‖L • Vtail‖ ≤ L*Dmax^2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL₀ (sq_nonneg _)) (fun u => ?_)
      change ‖L • Vtail u‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg hL₀]
      exact (mul_le_mul_of_nonneg_left (Vtail.le_of_opNorm_le hN u) hL₀).trans_eq (by ring)
    apply (ContinuousMap.norm_le _ (by dsimp only [M]; positivity)).2
    intro t
    change ‖A t+L • Vtail‖ ≤ M
    exact (norm_add_le _ _).trans (add_le_add (ContinuousMap.norm_coe_le_norm A t) hTail)
  exact ⟨E,hE,fun f => (hEbudget f).trans (by gcongr)⟩

end DufetelleMath.Analysis

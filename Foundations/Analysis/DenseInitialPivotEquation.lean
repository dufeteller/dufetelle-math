/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DenseInitialPivotState

/-! Passing the homogeneous weak equation from spatial initial states to the pivot. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ}

local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "A" => (Lp (V →L[ℝ] Y) ⊤ τ : Type _)
local notation "G" S => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 : Type _)
local notation "U" => (Lp V 2 τ : Type _)

/-- An initial Hilbert pivot state acts continuously on the spatial test domain. -/
noncomputable def initialPivotDual (S : V →L[ℝ] H) : H →L[ℝ] Y :=
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip S).comp (innerSL ℝ)

omit [CompleteSpace V] [CompleteSpace H] in
private theorem initialPivotDual_apply_state (S : V →L[ℝ] H) (u : V) :
    initialPivotDual S (S u) = hilbertPivotMass S u := rfl

private theorem homogeneousAffineBochner_derivative_eq (hT : 0 ≤ T) (S : V →L[ℝ] H) (a : A)
    (E : (G S) ≃L[ℝ] F) (hE : E.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a)
    (v : V) :
    let g := affineInitialEvolutionCorrection S a E v 0
    let z := homogeneousAffineBochnerState S a E v
    g.val.2 = -(lpTopOperatorFamily τ 2 a z) := by
  intro g z
  let L := lpTopOperatorFamily τ 2 a
  let f := L z
  have h := (affineInitialEvolutionCorrection_spec hT S a E hE v 0).2.2
  apply Lp.ext
  have h0 := Lp.coeFn_zero Y 2 τ
  filter_upwards [h,h0,homogeneousAffineBochnerState_ae S a E v,
    lpTopOperatorFamily_ae a z,Lp.coeFn_neg f] with t ht ht0 hz hf hn
  change g.val.2 t + a t (v+g.val.1 t) = (0 : F) t at ht
  change z t = v+g.val.1 t at hz
  change f t = a t (z t) at hf
  change (-f : F) t = -f t at hn
  change g.val.2 t = (-f : F) t
  rw [hn,hf,hz]
  exact eq_neg_of_add_eq_zero_left (ht.trans ht0)

/-- The affine weak primitive for an initial datum in the spatial energy domain. -/
theorem homogeneousAffineBochnerState_equation (hT : 0 ≤ T) (S : V →L[ℝ] H) (a : A)
    (E : (G S) ≃L[ℝ] F) (hE : E.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a)
    (v : V) :
    let z := homogeneousAffineBochnerState S a E v
    (hilbertPivotMass S).compLpL 2 τ z-Lp.const 2 τ (initialPivotDual S (S v)) =
      timePrimitiveLp 0 (-(lpTopOperatorFamily τ 2 a z)) := by
  intro z
  let J := hilbertPivotMass S
  let g := affineInitialEvolutionCorrection S a E v 0
  let W := (J.compLpL 2 τ) z
  let C := Lp.const 2 τ (initialPivotDual S (S v))
  let P : F →L[ℝ] F := timePrimitiveLp 0
  have hg := (mem_zeroTraceTimeGraph J 0 g.val.1 g.val.2).mp g.property
  have he : g.val.2 = -(lpTopOperatorFamily τ 2 a z) := homogeneousAffineBochner_derivative_eq hT S a E hE v
  have hc : initialPivotDual S (S v) = J v := initialPivotDual_apply_state S v
  change W-C = P (-(lpTopOperatorFamily τ 2 a z))
  rw [← he]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub W C,J.coeFn_compLpL z,Lp.coeFn_const 2 τ (initialPivotDual S (S v)),
    homogeneousAffineBochnerState_ae S a E v,hg,timePrimitiveLp_coe 0 g.val.2] with t hsub hW hC hz hg' hp
  change W t = J (z t) at hW
  change C t = initialPivotDual S (S v) at hC
  change z t = v+g.val.1 t at hz
  change (P g.val.2) t = _ at hp
  rw [hsub,Pi.sub_apply,hW,hC,hc,hz,map_add,add_sub_cancel_left,hp]
  exact hg'

/-- The extension from dense initial states satisfies the full weak
parabolic equation, with its initial datum measured in the pivot. -/
theorem denseInitialPivotBochnerState_equation {κ k : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hk : 0 ≤ k)
    (S : V →L[ℝ] H) (hS : DenseRange S) (a : A) (E : (G S) ≃L[ℝ] F)
    (hE : E.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a)
    (hG : ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ a t u u+k/2*‖S u‖^2) (p : H) :
    let u := denseInitialPivotBochnerState S a E p
    let L := lpTopOperatorFamily τ 2 a
    (hilbertPivotMass S).compLpL 2 τ u-Lp.const 2 τ (initialPivotDual S p) = timePrimitiveLp 0 (-(L u)) := by
  intro u L
  let J := hilbertPivotMass S
  let X := denseInitialPivotBochnerState S a E
  let M := J.compLpL 2 τ
  let P : F →L[ℝ] F := timePrimitiveLp 0
  let C := Lp.constL (E := Y) 2 τ ℝ
  let R₀ := M.comp X-C.comp (initialPivotDual S)
  let R₁ := P.comp ((-L).comp X)
  have he := (denseInitialPivotBochnerState_spec hT hκ hk S hS a E hE hG).1
  have hz : R₀ p = R₁ p := by
    refine hS.induction ?_ (isClosed_eq R₀.continuous R₁.continuous) p
    rintro _ ⟨v,rfl⟩
    change M (X (S v))-C (initialPivotDual S (S v)) = P (-(L (X (S v))))
    rw [show X (S v) = _ from he v]
    exact homogeneousAffineBochnerState_equation hT S a E hE v
  exact hz

omit [CompleteSpace V] [CompleteSpace H] in
/-- The affine weak equation on the full pivot has at most one energy
state, by uniqueness of the zero-trace equation for their difference. -/
theorem uniqueness_initialPivotBochnerState (S : V →L[ℝ] H) (a : A) (E : (G S) ≃L[ℝ] F)
    (hE : E.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a)
    (p : H) (u v : U)
    (hu : (hilbertPivotMass S).compLpL 2 τ u-Lp.const 2 τ (initialPivotDual S p) =
      timePrimitiveLp 0 (-(lpTopOperatorFamily τ 2 a u)))
    (hv : (hilbertPivotMass S).compLpL 2 τ v-Lp.const 2 τ (initialPivotDual S p) =
      timePrimitiveLp 0 (-(lpTopOperatorFamily τ 2 a v))) : u = v := by
  let J := hilbertPivotMass S
  let M := J.compLpL 2 τ
  let L := lpTopOperatorFamily τ 2 a
  let P : F →L[ℝ] F := timePrimitiveLp 0
  let C := Lp.const 2 τ (initialPivotDual S p)
  have hmass : M (u-v)-P (-(L (u-v))) = 0 := by
    change M u-C = P (-(L u)) at hu
    change M v-C = P (-(L v)) at hv
    have hp : P (-(L (u-v))) = P (-(L u))-P (-(L v)) := (P.comp (-L)).map_sub u v
    rw [map_sub M,hp,← hu,← hv,sub_sub_sub_cancel_right,sub_self]
  let g : G S := ⟨(u-v,-(L (u-v))),hmass⟩
  have hz : E g = 0 := by
    change E.toContinuousLinearMap g = 0
    rw [hE]
    change -(L (u-v))+L (u-v) = 0
    exact neg_add_cancel _
  have hzero : g = 0 := E.injective (hz.trans (map_zero E).symm)
  exact sub_eq_zero.mp (congrArg (fun z : G S => z.val.1) hzero)

end DufetelleMath.Analysis

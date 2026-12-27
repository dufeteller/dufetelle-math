/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.EntropyTest

/-!
# Splitting the full CIR generator into entropy and Lyapunov terms
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (D : Market) (m : ℕ) (B : Barrier A.P A.U)

def entropyAction (z : A.Site D) (y : ℝ) :=
  let w := A.point D m z
  let a := D.a (z.1,z.2.2)
  let r := D.ρ (z.1,z.2.2)
  a*y/A.M w/2 * (A.testXX w y - A.testX w y) +
    A.P.generator y (A.testY w B y) (A.testYY w B y) +
    r*A.P.σ*y*√(a/A.M w) * A.testXY w y

theorem action_sum (z : A.Site D) (y : ℝ) :
    let w := A.point D m z
    let a := D.a (z.1,z.2.2)
    let r := D.ρ (z.1,z.2.2)
    (∑ i, z.2.1 i * A.action D m (A.test i) z y) =
      a*y/A.M w/2 * (jet (V5.dx ∘ V5.dx ∘ A.test) w y - jet (V5.dx ∘ A.test) w y) +
      A.P.generator y (jet (V5.dy ∘ A.test) w y) (jet (V5.dy ∘ V5.dy ∘ A.test) w y) +
      r*A.P.σ*y*√(a/A.M w) * jet (V5.dy ∘ V5.dx ∘ A.test) w y := by
  intro w a r
  simp only [Parameters.generator,jet,← Finset.sum_sub_distrib,Finset.mul_sum,
    ← Finset.sum_add_distrib,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  unfold action
  dsimp only [w,a,r,point]
  ring

theorem supply_eq (z : A.Site D) (y : ℝ) :
    A.supply D m z y = (D.temp m z.1).val * A.entropyAction D m B z y + B.drift y := by
  rw [supply,A.action_sum D m z y]
  dsimp only [entropyAction,Parameters.generator,Barrier.drift,testXX,testX,testY,testYY,testXY,
    difference,point]
  have ht := (D.temp m z.1).property
  change 0 < (D.temp m z.1).val at ht
  simp only [div_eq_mul_inv]
  field_simp
  ring

def production (z : A.Site D) :=
  ∫ y, (A.slice (A.point D m z)).u y * A.entropyAction D m B z y ∂ray

theorem production_eq (z : A.Site D) :
    let w := A.point D m z
    Integrable (fun y => (A.slice w).u y * A.entropyAction D m B z y) ray ∧
    A.net D m z = (D.temp m z.1).val * A.production D m B z + A.vertical B w := by
  intro w
  let t := (D.temp m z.1).val
  have ht : 0 < t := (D.temp m z.1).property
  have he : (fun y => (A.slice w).u y * A.supply D m z y) =
      fun y => t * ((A.slice w).u y * A.entropyAction D m B z y) +
        (A.slice w).u y * B.drift y := by
    funext y
    rw [A.supply_eq D m B,mul_add,mul_left_comm]
  have hi := (A.net_eq D m z).1
  have hj := A.drift_integrable B w
  change Integrable (fun y => (A.slice w).u y * A.supply D m z y) ray at hi
  rw [he] at hi
  have hk : Integrable (fun y => t * ((A.slice w).u y * A.entropyAction D m B z y)) ray := by
    simpa only [Pi.sub_def,add_sub_cancel_right] using hi.sub hj
  refine ⟨?_,?_⟩
  · simpa only [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul] using hk.const_mul t⁻¹
  · change (∫ y, (A.slice w).u y * A.supply D m z y ∂ray) = _
    rw [he,integral_add hk hj,integral_const_mul]
    rfl

theorem average_production (Q : ProbabilityMeasure ℝ) (s : D.Time) (v : ι → ℝ) :
    Integrable (fun x => A.production D m B (s,v,x)) (Q : Measure ℝ) ∧
    (∫ x, A.net D m (s,v,x) ∂(Q : Measure ℝ)) =
      (D.temp m s).val * (∫ x, A.production D m B (s,v,x) ∂(Q : Measure ℝ)) +
        ∫ x, A.vertical B (D.temp m s,v,x) ∂(Q : Measure ℝ) := by
  let t := D.temp m s
  have ht : 0 < t.val := t.property
  have hi := (A.average_net D m Q s v).1
  have hj := A.vertical_integrable B Q t v
  have he : (fun x => A.net D m (s,v,x)) = fun x =>
      t.val * A.production D m B (s,v,x) + A.vertical B (t,v,x) :=
    funext fun _ => (A.production_eq D m B _).2
  rw [he] at hi ⊢
  have hk : Integrable (fun x => t.val * A.production D m B (s,v,x)) (Q : Measure ℝ) := by
    simpa only [Pi.sub_def,add_sub_cancel_right] using hi.sub hj
  refine ⟨?_,?_⟩
  · simpa only [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul] using hk.const_mul t.val⁻¹
  · rw [integral_add hk hj,integral_const_mul]

end Stage
end
end LSV.Calibration.CIR

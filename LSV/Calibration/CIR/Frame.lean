/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PlainUniform
import LSV.Calibration.CIR.JointCost
import LSV.Calibration.CIR.Tightness
import LSV.Calibration.V5.Sequence

/-!
# One sequence of finite-dimensional moment solutions for the entire horizon
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)

structure Frame (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (φ : ℕ → smoothCompactTests) where
  Z : V5.Coupling (D.data P) μ (V5.PriceSpace (D.data P))
  equation : V5.PriceEquation D.a D.T Z.Q
  U : Potential
  initial : U.Initial μ
  superlinear : Tendsto (fun y => U.U y/y) atTop atTop
  B : Barrier P U
  polynomial : B.Polynomial
  m : ℕ
  power : 2 ≤ m
  α : ℝ
  b : ℝ
  positive : 0 < α
  shape : α < P.ν
  weighted : U.mode = .weighted → m = 2 ∧ 0 < b
  plain : U.mode = .plain → α < 1/2
  K : ℝ
  bound_pos : 0 < K

variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Frame
variable (F : Frame D P μ φ)

def A (n : ℕ) : Stage (Fin (n+1)) := ⟨P,F.U,tests φ n⟩

def J (n : ℕ) : Scheme (Fin (n+1)) (V5.PriceSpace (D.data P)) μ :=
  ⟨F.A n,D,F.m,lt_of_lt_of_le (by decide : 0 < 2) F.power,penalty n,penalty_pos n,F.Z⟩

def drain (n : ℕ) (u : ℝ → Fin (n+1) → ℝ) :=
  match F.U.mode with
  | .weighted => (F.J n).weightedDrain u F.B F.α F.b
  | .plain => (F.J n).plainDrain u F.B

theorem drain_nonneg (n : ℕ) (u : ℝ → Fin (n+1) → ℝ) (s : ℝ) :
    0 ≤ F.drain n u s := by
  unfold drain
  cases hw : F.U.mode
  next =>
    exact (F.J n).average_nonneg (fun _ =>
      (F.A n).weightedLoss_nonneg _ F.B F.shape (F.weighted hw).2 _) s
  next =>
    exact (F.J n).average_nonneg (fun z => mul_nonneg (pow_nonneg z.1.2.1.le F.m)
      ((F.A n).plainFisher_nonneg F.B _)) s

def Valid (n : ℕ) (u : ℝ → Fin (n+1) → ℝ) : Prop :=
  Continuous u ∧ u 0 = (F.A n).initial μ ∧ (F.J n).Solves u D.T ∧
  IntegrableOn (F.drain n u) (Ioc 0 D.T) ∧
  ∀ t : D.Time, (F.J n).stock u t + (∫ s in Ioc 0 D.T, F.drain n u s) ≤ F.K

end Frame

structure Sequence (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (φ : ℕ → smoothCompactTests) extends Frame D P μ φ where
  u : ∀ n : ℕ, ℝ → Fin (n+1) → ℝ
  valid : ∀ n, toFrame.Valid n (u n)


end
end LSV.Calibration.CIR

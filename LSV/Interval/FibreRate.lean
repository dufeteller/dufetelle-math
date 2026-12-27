/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ActionWork
import LSV.Interval.FibreDissipation
import LSV.Interval.TimePotential

/-!
# From the actual energy rate to the conditional estimate

No equation for a time derivative of the finite parameter is used.
The time derivative of the fixed-parameter potential has the sign
that restores the time derivative of U in the Lyapunov inequality.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D}

theorem Fibre.drift_bound (m : Fibre P) (B : Bounds P D) (x : ℝ) :
    (∫ y, P.Ut (m.t,y) ∂m.law) + (∫ y, P.spatialDrift m.t x y ∂m.law) +
      (∫ y, P.R (m.t,y) ∂m.law) ≤ P.C * m.cost := by
  have hi := m.integrable_slow (Potential.drift_slow B m.ht x)
  rw [← integral_add m.integrable_Ut hi,← integral_add (m.integrable_Ut.fun_add hi)
    m.integrable_R,cost,← integral_const_mul]
  apply integral_mono_ae ((m.integrable_Ut.fun_add hi).fun_add m.integrable_R)
    (m.integrable_U.const_mul _)
  filter_upwards [m.supported] with y hy
  dsimp only [Potential.spatialDrift]
  linarith only [P.drift m.t m.ht x y hy]

namespace Family
variable (A : Family P ι) (φ : ι → InteriorTest d) (v : ι → ℝ)

def timePart (x : ℝ) := -2*A.t*(A.fibre v x).entropy -
  A.L * ∫ y, P.Ut (A.t,y) ∂(A.fibre v x).law

def fibreRate (x : ℝ) := A.actionMean φ v x - (d.a (A.t,x)/2*A.spatial v x + A.timePart v x)

def correctedRate (D : Directions d) (H : Target d) (x S : ℝ) :=
  A.fibreRate φ v x - A.scale/2 * A.priceCorrection φ v D H x S

theorem corrected_identity (hφ : A.test = fun i => (φ i).bounded)
    {x : ℝ} (h : B.Good A.t x) (H : Target d) (S : ℝ) :
    A.correctedRate φ v D H x S =
      2*A.t*(A.fibre v x).entropy +
      A.scale * (∫ y, A.entropyLoss φ v D H x S y ∂(A.fibre v x).law) +
      A.L * ((∫ y, P.Ut (A.t,y) ∂(A.fibre v x).law) +
        ∫ y, P.spatialDrift A.t x y ∂(A.fibre v x).law) := by
  have hd : (∫ y, A.diagonalWork φ v x y ∂(A.fibre v x).law) =
      (∫ y, A.factorLoss φ v D x y ∂(A.fibre v x).law) := A.diagonal_energy φ hφ v h
  have hm : (∫ y, A.crossWork φ v x y ∂(A.fibre v x).law) =
      -(∫ y, A.crossLoss φ v D x y ∂(A.fibre v x).law) :=
    A.mixed_energy φ hφ v h H (A.tiltedDx φ v x)
  rw [correctedRate,fibreRate,timePart,A.action_split φ v B H,hd,hm,
    (A.loss_integral φ v h H S).2]
  linarith only [A.price_energy φ hφ v h H S]

end Family

theorem Bounds.conditional_estimate (B : Bounds P D) (H : Target d) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (ι : Type) [Fintype ι] (A : Family P ι) (φ : ι → InteriorTest d),
      A.test = (fun i => (φ i).bounded) → A.scale = A.t^2 → ∀ (v : ι → ℝ) (x S : ℝ),
      B.Good A.t x → |H.ax (A.t,x)| ≤ H.K → B.OnSection A.t x (A.fibre v x).law →
      let f := A.fibre v x
      A.correctedRate φ v D H x S +
        d.margin/2 * A.t^2 * (∫ y, A.dissipation φ v x y ∂f.law) ≤
        C * (∫ y, d.source A.t x S f.law y ∂f.law) +
        (K-A.L) * (∫ y, P.R (A.t,y) ∂f.law) + A.L*P.C*f.cost := by
  obtain ⟨C,K,hC,hK,h⟩ := B.entropy_dissipation H
  refine ⟨C,K,hC,hK,?_⟩
  intro ι _ A φ hφ ht v x S hg hx hl f
  rw [A.corrected_identity φ v hφ hg H S,ht]
  have hd : (∫ y, P.Ut (A.t,y) ∂f.law) + (∫ y, P.spatialDrift A.t x y ∂f.law) +
      (∫ y, P.R (A.t,y) ∂f.law) ≤ P.C*f.cost := f.drift_bound B x
  have he := h ι A φ hφ v x S hg hx hl
  dsimp only [f] at *
  linarith only [he,mul_le_mul_of_nonneg_left hd A.L_pos.le]

end
end LSV.Interval

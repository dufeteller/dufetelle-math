/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicResidual

/-!
# Realizing all analytic inputs of the double summation on the constructed laws
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}

open LogApprox (slab time price current ht hx)
variable {b e : Field} {l : ℝ}

variable (s : Dynamic.Tuning p 1 (decay P)) {B H : ℝ}


def Resolutions (H : ℝ) :=
  ∀ l ∈ Ioc (0:ℝ) 1, ∃ b : Field, LogApprox.Resolved U.law (slab (Ioo 0 D.T))
    s.P s.η H l (LogApprox.Flow.target U.F.q.q) b

theorem layer_data (A : LogApprox.Classical U.F.q D.a) (hw : Integrable U.burden U.law)
    (h : U.InverseMoment p K) (hk : endpointCost P D.T m ≤ B)
    (hH : 2 ≤ H) (hB : H ≤ B) (hL : ∀ n i, U.Local n i s B)
    (hr : U.Resolutions s H) :
    Nonempty (s.LayerData U.law B U.N U.singular (U.inverseCost p)) := by
  refine ⟨bins P,U.part,U.double_telescope (s.index rfl).le h,?_⟩
  intro n i _
  have E := hL n i
  refine ⟨_,_,_,_,_,E,?_⟩
  intro l hl
  obtain ⟨b,hb,ht,hx⟩ := hr l hl
  let e := U.residual b
  have hm := U.residual_smooth A (b := b) (fun z hz => (hb z hz).1)
  have he : ∀ᵐ z ∂U.law, |e z| ≤ 2*l := U.interior_dates.mono fun z hz => (hb z hz).2
  have ht' : ∀ᵐ z ∂U.law, time e z = U.β z-time b z :=
    U.residual_time A (fun z hz => (hb z hz).1)
  have hs : s.Split U.law B l (time b) (price e) e :=
    ⟨⟨ht.integrable,ht.upper.trans hB⟩,⟨hx.integrable,hx.upper.trans hB⟩,
      he.mono (fun _ hz => hz.trans (mul_le_mul_of_nonneg_right (hH.trans hB) hl.1.le))⟩
  have h₁ : AEStronglyMeasurable (fun z => time b z*U.jump n i z) U.law :=
    ((LogApprox.meas_part b (1,0)).mul (U.jump_meas n i)).aestronglyMeasurable
  have h₂ : AEStronglyMeasurable (fun z => price e z*U.flowDelta n i z) U.law :=
    ((LogApprox.meas_part e (0,1)).mul (U.flowDelta_meas n i)).aestronglyMeasurable
  have h₃ : AEStronglyMeasurable (fun z => e z*U.sourceDelta n i z) U.law :=
    ((U.smooth_meas hm).mono_ac U.F.paid_ac).mul (U.sourceDelta_meas n i).aestronglyMeasurable
  have hn := zero_lt_one.trans_le U.one_le
  have hr' := radius_pos n
  have hi := inv_pos.mpr (radius_pos i)
  have hk' : 0 < B := by linarith
  have hl' := zero_lt_one.trans_le (Λ_one n)
  have hp := hl.1
  have ha := (s.pairing hn hr' hi (by positivity : 0 < l^(-1-s.η))
    (by positivity : 0 ≤ B*Λ n*√(radius n)) E.energy E.boundary E.moment
    hs.time E.density h₁).1
  have hc := (s.pairing hn hr' hi one_pos
    (by positivity : 0 ≤ B*Λ n*((radius i)⁻¹)^(1:ℝ)) E.energy E.boundary E.moment
    hs.price E.flux h₂).1
  exact ⟨_,_,_,hs,U.transferred n i hw hk hp hm he ht' ha hc,h₁,h₂,h₃⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR

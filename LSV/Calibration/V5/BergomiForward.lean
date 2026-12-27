/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.BergomiMode

/-!
# Closed form of the conditional expectation of the Bergomi input variance
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5
noncomputable section

open LSV.Interval (Point Cylinder Profile UpperCut cutoff cutoff_antitone primitive primitive_bounds plateauTest)
open LSV.Interval.Clock (Paths)
open ProbabilityTheory
namespace Bergomi
variable {H : Inputs} {s t x y a b r c l : ℝ}

variable {P : Potential (data H)} {D : Directions (data H)} {A : Target (data H)}
  {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  (S : Solution A B μ Q)

variable (hs : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), w.2 = 0)
  {s t : Icc (0:ℝ) (data H).T} {E : Set (Paths (data H).T)}


def forward (H : Inputs) (t s y : ℝ) :=
  H.ξ t * exp (H.γ*exp (-H.κ*(t-s))*y - H.γ^2*exp (-2*H.κ*(t-s))*v H s/2)

def input (H : Inputs) (t : Icc (0:ℝ) (data H).T) (z : Paths (data H).T) :=
  (data H).V (t.val,z t)

def amplitude (H : Inputs) (t : ℝ) := H.γ*exp (-H.κ*t)

theorem frequency_sq (H : Inputs) (a s : ℝ) :
    frequency H a s ^ 2 * exp (-2*H.κ*s) = a^2 := by
  rw [frequency,mul_pow,sq (exp _),← mul_assoc, mul_assoc (a^2),← exp_add,
    mul_assoc,← exp_add]
  ring_nf
  simp

theorem mode_eq (H : Inputs) (a s y : ℝ) :
    exp (frequency H a s*y - frequency H a s^2*v H s/2) =
      exp (a^2/(4*H.κ))*mode H a (s,y) := by
  rw [mode,← exp_add]
  apply congrArg exp
  have := H.hk
  dsimp only [v]
  rw [← frequency_sq H a s]
  field_simp
  ring

theorem forward_eq (H : Inputs) (t s y : ℝ) :
    forward H t s y = (H.ξ t*exp (amplitude H t^2/(4*H.κ)))*mode H (amplitude H t) (s,y) := by
  have he : frequency H (amplitude H t) s = H.γ*exp (-H.κ*(t-s)) := by
    rw [frequency,amplitude,mul_assoc,← exp_add]
    ring_nf
  rw [mul_assoc,← mode_eq,he,mul_pow,sq (exp _),← exp_add,
    show -H.κ*(t-s) + -H.κ*(t-s) = -2*H.κ*(t-s) by ring]
  rfl

theorem forward_today (H : Inputs) (t : Icc (0:ℝ) (data H).T) (z : Paths (data H).T) :
    forward H t t (z t).2 = input H t z := by
  change _ = curve H t * exp (H.γ*(z t).2)
  rw [forward,curve,mul_assoc (H.ξ t.val),← exp_add,sub_self]
  simp only [mul_zero,exp_zero,mul_one]
  ring_nf

theorem forward_zero (H : Inputs) (t : ℝ) : forward H t 0 0 = H.ξ t := by
  simp [forward,v]

include hs

theorem forward_int (t : ℝ) (s : Icc (0:ℝ) (data H).T) :
    Integrable (fun z => forward H t s (z s).2) S.law.toMeasure := by
  simp_rw [forward_eq]
  exact (signal_int S hs _ s).const_mul _

theorem input_int (t : Icc (0:ℝ) (data H).T) :
    Integrable (input H t) S.law.toMeasure := by
  simpa only [forward_today] using forward_int S hs t t

theorem forward_curve (hst : s ≤ t) :
    (fun z : Paths (data H).T => forward H t s (z s).2) =ᵐ[S.law.toMeasure]
      S.law.toMeasure[input H t | natural (data H) S.law s] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq ((natural (data H) S.law).le s)
    (input_int S hs t) (fun _ _ _ => (forward_int S hs t s).integrableOn) ?_ ?_
  · intro E hE _
    simp_rw [show input H t = fun z => forward H t t (z t).2 from
      funext (fun z => (forward_today H t z).symm),forward_eq]
    rw [integral_const_mul,integral_const_mul]
    exact congrArg _ (signal_event S hs (amplitude H t) hst hE).symm
  have hm : Continuous (forward H t s) := by unfold forward; fun_prop
  exact (hm.measurable.comp (S.sde.adapted s).measurable.snd).stronglyMeasurable.aestronglyMeasurable

end Bergomi


end
end LSV.Calibration.V5

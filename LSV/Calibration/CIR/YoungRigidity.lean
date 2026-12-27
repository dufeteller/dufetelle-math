/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungAdmissible

/-!
# The exact conditional state determined by the diagonal covariances
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)


def sizeBiased : Kernel Sample ℝ :=
  Rigidity.biased.comap Sample.state Sample.state_measurable

instance : IsMarkovKernel sizeBiased := by unfold sizeBiased; infer_instance

abbrev tilted := sizeBiased ∘ₖ L.Y
abbrev coupled := (sizeBiased.prod draw) ∘ₖ L.Y

def Diagonal := ∀ᵐ z ∂base D P μ,
  Rigidity.TestsAgree (L.coupled z) ((L.tilted z).prod (L.barycentre z))

theorem biased (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∀ᵐ z ∂base D P μ, ∀ᵐ a ∂L.Y z, Rigidity.Bias (draw a) (sizeBiased a) a.mean :=
  (L.admissible hi).mono fun _ hz => hz.mono fun _ ha => ha.bias

theorem point_mass (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (hd : L.Diagonal) :
    ∀ᵐ z ∂base D P μ, ∃ a : Sample, Rigidity.Admissible a.state ∧ L.Y z = Measure.dirac a ∧
      draw a = L.barycentre z ∧ a.mean = (∫ y, y ∂L.barycentre z) ∧ sizeBiased a = L.tilted z := by
  filter_upwards [L.admissible hi,L.conditional_int hi,L.biased hi,hd] with z ha hh hb hz
  simp only [coupled,tilted,barycentre,Kernel.comp_apply] at hz hh ⊢
  have hc := (Rigidity.covariance_of_tests hb hz).rigidity hb hh Sample.mean_continuous.measurable
  obtain ⟨a,h₁,h₂⟩ := (ha.and hc).exists
  refine ⟨a,h₁,?_,h₂⟩
  have he : ∀ᵐ b ∂L.Y z, b = a := by
    filter_upwards [hc] with b h
    exact Sample.injective (Prod.ext (ProbabilityMeasure.toMeasure_injective
      (h.1.trans h₂.1.symm)) (h.2.1.trans h₂.2.1.symm))
  calc
    L.Y z = (L.Y z).map id := Measure.map_id.symm
    _ = (L.Y z).map (fun _ => a) := Measure.map_congr he
    _ = Measure.dirac a := by rw [Measure.map_const,measure_univ,one_smul]

theorem calibrated (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (hd : L.Diagonal) :
    ∀ᵐ z ∂base D P μ, Rigidity.Bias (L.barycentre z) (L.tilted z)
      (∫ y, y ∂L.barycentre z) := by
  filter_upwards [L.point_mass hi hd] with z hz
  obtain ⟨a,ha,_,hk,hm,hs⟩ := hz
  rw [← hm,← hk,← hs]
  exact ha.bias

end Young

end FirstMoment

end
end LSV.Calibration.CIR

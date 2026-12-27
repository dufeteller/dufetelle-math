/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungObservable

/-!
# Stability of all three conditional observables for joint tests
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

open Compensation (Site)
open Rigidity (Admissible)
open Young (R S draw sizeBiased)
open V5 (dx dy)
open LSV.Interval (point Point measurable_point)
open FirstMoment.Projection (v mixed timesId multiplier)

namespace Joint
variable {f g : ℝ × ℝ → ℝ} {a : Sample} {u : ℕ → Sample}


def Compact (f : ℝ × ℝ → ℝ) := Continuous f ∧ HasCompactSupport f

def fibre (f : ℝ × ℝ → ℝ) (z : Site) (y : ℝ) := f (z.2,y)

def weighted (f : ℝ × ℝ → ℝ) (w : ℝ × ℝ) := w.2*f w

theorem Compact.weight (hf : Compact f) : Compact (weighted f) :=
  ⟨continuous_snd.mul hf.1,hf.2.mul_left⟩

theorem Compact.integrable (hf : Compact f) (z : Site) (a : Sample) :
    Integrable (fibre f z) (draw a) :=
  ((ofCompactSupport f hf.1 hf.2).compContinuous
    ⟨fun y => (z.2,y),by fun_prop⟩).integrable _

theorem Compact.continuous (hf : Compact f) (z : Site) : Continuous (R (fibre f z)) :=
  (Young.readLaw ((ofCompactSupport f hf.1 hf.2).compContinuous
    ⟨fun y => (z.2,y),by fun_prop⟩)).continuous

theorem Compact.test_meas (hf : Compact f) {k : Site → Sample} (hk : Measurable k)
    (κ : Kernel Sample ℝ) [IsMarkovKernel κ] :
    Measurable (fun z => ∫ y, fibre f z y ∂κ (k z)) := by
  have hm : Measurable (Function.uncurry (fibre f)) :=
    hf.1.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ.comap k hk)).measurable

theorem Compact.stable_R (hf : Compact f) (D : Market) :
    Stable D (fun z => R (fibre f z)) := by
  obtain ⟨K,hK⟩ := hf.2.exists_bound_of_continuous hf.1
  exact ⟨fun hk => hf.test_meas hk draw,⟨K,fun z _ => Young.R_bound (fun y => hK (z.2,y))⟩,
    fun z _ _ _ _ ht => (hf.continuous z).continuousAt.tendsto.comp ht⟩

theorem Compact.stable_S (hf : Compact f) (D : Market) :
    Stable D (fun z => S (fibre f z)) := by
  obtain ⟨K,hK⟩ := hf.2.exists_bound_of_continuous hf.1
  refine ⟨fun hk => hf.test_meas hk sizeBiased,
    ⟨K,fun z _ => Young.S_bound (fun y => hK (z.2,y))⟩,?_⟩
  intro z a u ha hu ht
  have he (v : Sample) (hv : Admissible v.state) :
      R (fibre (weighted f) z) v / v.mean = S (fibre f z) v := by
    have hh : R (fibre (weighted f) z) v = v.mean * S (fibre f z) v :=
      Young.numerator _ v hv
    rw [hh,mul_div_cancel_left₀ _ hv.bias.positive.ne']
  have hh := ((hf.weight.continuous z).continuousAt.tendsto.comp ht).div
    (Sample.mean_continuous.continuousAt.tendsto.comp ht) ha.bias.positive.ne'
  rw [he a ha] at hh
  exact hh.congr fun n => he (u n) (hu n)

theorem Compact.stable_mixed (hf : Compact f) (D : Market) :
    Stable D (fun z => mixed (fibre f z)) := by
  have h (G : Site → Sample → ℝ) (hG : Stable D G) :
      Stable D (fun z a => multiplier a * G z a) := by
    obtain ⟨B,hB⟩ := hG.bound
    refine ⟨fun hk => (multiplier.continuous.measurable.comp hk).mul (hG.meas hk),
      ⟨1*B,fun z hz a => ?_⟩,fun z _ _ ha hu ht =>
        (multiplier.continuous.continuousAt.tendsto.comp ht).mul (hG.limit z ha hu ht)⟩
    rw [norm_mul]
    exact mul_le_mul (Projection.multiplier_bound a) (hB z hz a) (norm_nonneg _) zero_le_one
  exact (h _ (hf.weight.stable_R D)).add (h _ (hf.stable_S D))

end Joint


end FirstMoment

end
end LSV.Calibration.CIR

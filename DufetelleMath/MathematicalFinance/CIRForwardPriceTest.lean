/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRForwardLimit
import DufetelleMath.MathematicalFinance.CIRPriceTestCutoff
import DufetelleMath.MathematicalFinance.CIRGeneratorGrowth
import DufetelleMath.MathematicalFinance.CIRFactorLinearBound

/-! Removing the factor cutoff in the weak joint equation. -/

open Filter MeasureTheory Set
open scoped Topology ContDiff

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 < T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)

/-- The price contribution per unit variance in logarithmic coordinates. -/
noncomputable def cirLogPriceTest (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv (deriv φ) x - deriv φ x) / 2

/-- Applying the forward equation to a price-only function uses only
linear growth in the factor and continuity of the first absolute moment. -/
theorem IsCIRPhysicalForwardEquation.price {ν rate ξ M N : ℝ}
    {A C : ℝ → ℝ → ℝ} {ρ : Θ → Measure Z}
    (he : IsCIRPhysicalForwardEquation hT ν rate ξ A C ρ)
    (hρ : HasCIRSpaceTimeLaw ρ)
    (hc : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Continuous (A t) ∧ Continuous (C t) ∧
      ∀ x, |A t x| ≤ M ∧ |C t x| ≤ N)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) :
    let b := fun s => ∫ z, cirLogPriceTest φ z.1 * ((rate*z.2/ν)*A s z.1)
      ∂ρ (clampTimeInterval hT.le s)
    IntegrableOn b (Ioc 0 T) ∧ ∀ t : Θ,
      (∫ z, φ z.1 ∂ρ t) - (∫ z, φ z.1 ∂ρ ⟨0,le_rfl,hT.le⟩) = ∫ s in Ioc 0 t.val, b s := by
  intro b
  obtain ⟨v,K,hK,hv,hb,hl⟩ := exists_cirPriceTestCutoff φ hφ cφ
  obtain ⟨B,hB,hg⟩ := exists_cirPhysicalSpatialGenerator_bound ν rate ξ M N K hK
  obtain ⟨L,hL⟩ := hρ.linear_bound B hB
  let G (n : ℕ) (s : ℝ) := cirPhysicalSpatialGenerator ν rate ξ (A s) (C s) (v n)
  let d (n : ℕ) (s : ℝ) := ∫ z, G n s z ∂ρ (clampTimeInterval hT.le s)
  have hd : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      (∀ n, ‖d n s‖ ≤ L) ∧ Tendsto (fun n => d n s) atTop (𝓝 (b s)) := by
    refine hc.mono fun s hs => ?_
    obtain ⟨ha,hc',h⟩ := hs
    refine cirFactorLinear_dominated B L (hL (clampTimeInterval hT.le s)) (fun n => G n s)
      (fun z => cirLogPriceTest φ z.1 * ((rate*z.2/ν)*A s z.1))
      (fun n => ((hv n).generator ν rate ξ ha hc').1) ?_ ?_
    · intro n z
      obtain ⟨_,hp,hpp,hpy,hy,hyy⟩ := hb n z
      exact hg _ _ _ _ (h z.1).1 (h z.1).2 hp hpp hpy hy hyy
    · intro z
      refine (hl z).mono fun n hn => ?_
      obtain ⟨_,hp,hpp,hpy,hy,hyy⟩ := hn
      unfold G cirPhysicalSpatialGenerator cirLogPriceTest
      rw [hp,hpp,hpy,hy,hyy]
      ring
  refine cirForwardEquation_limit hT (fun n t => ∫ z, v n z ∂ρ t) d
    (fun t => ∫ z, φ z.1 ∂ρ t) b L (fun n => he (v n) (hv n)) ?_
    (hd.mono fun _ h => h.1) (hd.mono fun _ h => h.2)
  intro t
  have hp : IsProbabilityMeasure (ρ t) := hρ.1.choose_spec t ▸
    (inferInstance : IsProbabilityMeasure (hρ.1.choose t : Measure Z))
  exact tendsto_integral_of_dominated_convergence (fun _ => K)
    (fun n => (hv n).1.continuous.aestronglyMeasurable) (integrable_const K)
    (fun n => Eventually.of_forall fun z => (hb n z).1)
    (Eventually.of_forall fun z => tendsto_nhds_of_eventually_eq ((hl z).mono fun _ hn => hn.1))

end DufetelleMath.MathematicalFinance

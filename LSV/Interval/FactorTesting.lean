/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.SmoothedBalance

/-!
# Testing with a scalar C¹,² factor times a compact planar test

The field need not be smooth in time. Derivatives of the shrinking
kernel never enter the majorants in the limit.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

open FactorKernel

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

theorem DominatedLimit.add {fn gn : ℕ → Ω → ℝ} {f g : Ω → ℝ}
    (hf : DominatedLimit ν fn f) (hg : DominatedLimit ν gn g) :
    DominatedLimit ν (fun n z => fn n z + gn n z) (fun z => f z + g z) := by
  obtain ⟨A,hA,h₁⟩ := hf
  obtain ⟨B,hB,h₂⟩ := hg
  refine ⟨_,hA.fun_add hB,?_⟩
  filter_upwards [h₁,h₂] with z h h'
  exact ⟨fun n => (norm_add_le _ _).trans (add_le_add (h.1 n) (h'.1 n)),h.2.add h'.2⟩

theorem DominatedLimit.multiply {fn : ℕ → Ω → ℝ} {f a : Ω → ℝ} (hi : Integrable a ν)
    {M : ℝ} (hh : ∀ᵐ z ∂ν, (∀ n, ‖fn n z‖ ≤ M) ∧ Tendsto (fun n => fn n z) atTop (𝓝 (f z))) :
    DominatedLimit ν (fun n z => fn n z * a z) (fun z => f z * a z) := by
  refine ⟨_,hi.norm.const_mul M,?_⟩
  filter_upwards [hh] with z hz
  refine ⟨fun n => ?_,hz.2.mul_const _⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hz.1 n) (norm_nonneg _)

theorem Profile.limit_mul {K : Set ℝ} {u : ℝ × ℝ → ℝ} (hu : Profile d K u)
    (hk : IsCompact K) {B : ℕ → Bump} (hb : Tendsto (fun n => (B n).rOut) atTop (𝓝 0))
    {a : Ω → ℝ} (hi : Integrable a ν) (w : Ω → Point)
    (hw : ∀ᵐ z ∂ν, (w z).1 ∈ Icc 0 d.T) :
    DominatedLimit ν (fun n z => convolved (B n) u (w z) * a z)
      (fun z => u (Potential.ty (w z)) * a z) := by
  obtain ⟨M,_,hh⟩ := hu.approximation hk hb
  exact DominatedLimit.multiply (fn := fun n z => convolved (B n) u (w z))
    (f := fun z => u (Potential.ty (w z))) hi (hw.mono fun z hz => hh _ hz)

namespace FactorTest
variable (J : FactorTest d) (p : Cylinder → ℝ) (f : smoothCompactTests)

def rate (w : Point) :=
  J.ut (Potential.ty w) * f w.2 + (J.u (Potential.ty w) * d.planar p f w +
    J.uy (Potential.ty w) * d.transport p f w + J.uyy (Potential.ty w) * d.curvature f w)

theorem test [IsFiniteMeasure (d.occupation p)] (h : InteriorEquation P μ Q p C) :
    Balance d μ C (d.occupation p) (fun w => J.u (Potential.ty w) * f w.2)
      (J.rate p f) := by
  obtain ⟨B,hb,hs⟩ := FactorKernel.sequence J.compact d.isOpen J.inside
  have he (t : ℝ) (ht : t ∈ Icc 0 d.T) (η : ProbabilityMeasure (ℝ × ℝ)) :=
    J.value.limit_mul J.compact hb (show Integrable (fun z => f z) (η : Measure (ℝ × ℝ))
      from compact_lift f measurable_id) (fun z => (t,z)) (ae_of_all _ fun _ => ht)
  refine Balance.limit (fun n => J.smoothed_balance p f (B n) h (hs n))
    (he 0 ⟨le_rfl,d.T_pos.le⟩ μ) (fun t ht => he t ht (C t)) ?_
  have hi : Integrable (fun w => f w.2) (d.occupation p) := compact_lift f measurable_snd
  obtain ⟨h₁,h₂,h₃⟩ := h.products f
  have hw : ∀ᵐ w ∂d.occupation p, (id w).1 ∈ Icc 0 d.T :=
    (d.occupation_domain p).mono fun _ hz => hz.1
  exact (J.time.limit_mul J.compact hb hi id hw).add
    (((J.value.limit_mul J.compact hb h₁ id hw).add
      (J.first.limit_mul J.compact hb h₂ id hw)).add
        (J.second.limit_mul J.compact hb h₃ id hw))

end FactorTest
end
end LSV.Interval

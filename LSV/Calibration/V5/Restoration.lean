/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# Restoring the original variance, equations (12) and (59)

A multiplier observable in the price may be discontinuous, unbounded and
arbitrarily close to zero. All integrability assumptions are on one time
slice. The statement works on the canonical space and on an input space
carrying a strong realization.
-/

open MeasureTheory
set_option autoImplicit false
namespace LSV.Calibration.V5
noncomputable section

/-- A common positive Borel factor. No spatial derivative is requested. -/
structure Scale where
  c : ℝ × ℝ → ℝ
  borel : Measurable c
  positive : ∀ z, 0 < c z

def Scale.restore (s : Scale) (M : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := s.c z * M z

def Scale.variance (s : Scale) (v : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) :=
  s.c (z.1,z.2.1) * v z

theorem Scale.quotient (s : Scale) (a : ℝ × ℝ → ℝ) (v : ℝ × ℝ × ℝ → ℝ)
    (M : ℝ × ℝ → ℝ) (t x y : ℝ) :
    a (t,x) * s.variance v (t,x,y) / s.restore M (t,x) =
      a (t,x) * v (t,x,y) / M (t,x) := by
  change a (t,x) * (s.c (t,x) * v (t,x,y)) / (s.c (t,x) * M (t,x)) = _
  rw [mul_left_comm, mul_div_mul_left _ _ (s.positive (t,x)).ne']

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integrability is part of the conclusion, even for an unbounded scale. -/
theorem restore_conditional {X v m : Ω → ℝ} {c : ℝ → ℝ} {h : ℝ}
    (hh : 1 < h) (hx : Measurable X) (hc : Measurable c)
    (hi : Integrable v μ)
    (he : m =ᵐ[μ] μ[v | MeasurableSpace.comap X inferInstance])
    (hv : Integrable (fun o => |v o| ^ h) μ)
    (hq : Integrable (fun x => |c x| ^ Real.conjExponent h) (μ.map X)) :
    Integrable (fun o => c (X o) * v o) μ ∧ Integrable (fun o => c (X o) * m o) μ ∧
    (fun o => c (X o) * m o) =ᵐ[μ]
      μ[fun o => c (X o) * v o | MeasurableSpace.comap X inferInstance] := by
  have hrs := Real.HolderConjugate.conjExponent hh
  have lp {p : ℝ} (hp : 0 < p) {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
      (hpw : Integrable (fun o => |f o| ^ p) μ) : MemLp f (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hf (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using hpw
  have hci := (integrable_map_measure hq.aestronglyMeasurable hx.aemeasurable).mp hq
  have hvp := lp hrs.pos hi.aestronglyMeasurable hv
  have hcp := lp hrs.symm.pos (hc.comp hx).aestronglyMeasurable hci
  let : ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent h))
      (ENNReal.ofReal h) := hrs.symm.ennrealOfReal
  have hcv : Integrable ((c ∘ X) * v) μ := hcp.integrable_mul hvp
  have hm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (c ∘ X) :=
    (hc.comp (comap_measurable X)).stronglyMeasurable
  have eq : (c ∘ X) * m =ᵐ[μ] μ[(c ∘ X) * v | MeasurableSpace.comap X inferInstance] :=
    (Filter.EventuallyEq.rfl.mul he).trans
      (condExp_mul_of_stronglyMeasurable_left hm hcv hi).symm
  exact ⟨hcv, integrable_condExp.congr eq.symm, eq⟩

/-- Bounded measurable scales meet (9) for every possible price marginal,
including measures with atoms. There is no lower bound away from zero. -/
theorem Scale.integrable_of_bounded (c : Scale) {C : ℝ} (hb : ∀ z, c.c z ≤ C)
    (Q : Measure ℝ) [IsFiniteMeasure Q] (t : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x => |c.c (t,x)| ^ p) Q := by
  have hm : Measurable (fun x : ℝ => c.c (t,x)) := c.borel.comp (measurable_const.prodMk measurable_id)
  refine (integrable_const (C^p)).mono' (by
    simpa only [Real.norm_eq_abs] using (hm.norm.pow_const p).aestronglyMeasurable (μ := Q))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_of_pos (c.positive _)]
  exact Real.rpow_le_rpow (c.positive _).le (hb _) hp

end
end LSV.Calibration.V5

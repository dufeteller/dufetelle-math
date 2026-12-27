/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHistoryFactorPositive
import DufetelleMath.MathematicalFinance.CIRHistoryMartingale
import DufetelleMath.MathematicalFinance.CIRExpectedPrices

/-! The continuous pricing law solves the martingale problem and stays in the interior. -/

open Filter MeasureTheory ProbabilityTheory Set Metric

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ : ℝ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "I₀" => Icc (0 : ℝ) T₀
local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "cl" => clampTimeInterval hT

/-- Borel scalar field on the physical time interval, uniformly bounded in both variables. -/
def IsCIRBoundedSlice (f : Θ × ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, ∀ t x, |f (t,x)| ≤ M

/-- A continuous probability law on the whole horizon. Positivity holds on a
single event of probability one, independently of the observation time. -/
def IsCIRInteriorLaw (ν rate : ℝ) (A C : ℝ → ℝ → ℝ) (R : Measure Traj) : Prop :=
  IsProbabilityMeasure R ∧ (∀ᵐ w ∂R, ∀ t, 0 < (w t).2) ∧
  ∃ h : IsCIRBoundedField A C, ∀ φ : State → ℝ, IsCIRGeneratorTest φ →
    let M := (cirPlanarField ν rate ξ h).pathGeneratorCompensated φ T hT
    Martingale M (LSV.planarNaturalPathFiltration T) R ∧ ∀ w, Continuous (fun t => M t w)

private theorem abs_increment_le {x y U V : ℝ} (hx : |x| ≤ U) (hy : |y| ≤ V) :
    |x*(1+y)| ≤ U * (1+V) := by
  rw [abs_mul]
  refine mul_le_mul hx ?_ (abs_nonneg _) ((abs_nonneg _).trans hx)
  exact (abs_add_le ..).trans (by simpa only [abs_one] using add_le_add_right hy 1)

theorem isCIRBoundedField_of_slices (a : ℝ) {c w p : Θ × ℝ → ℝ}
    (hc : IsCIRBoundedSlice c) (hw : IsCIRBoundedSlice w) (hp : IsCIRBoundedSlice p) :
    IsCIRBoundedField (fun t x => a*(1+w (cl t,x)))
      (fun t x => c (cl t,x)*(1+p (cl t,x))) := by
  have hm : Measurable (fun z : ℝ × ℝ => (cl z.1,z.2)) :=
    ((cl).measurable.comp measurable_fst).prodMk measurable_snd
  obtain ⟨U,hu⟩ := hw.2
  obtain ⟨V,hv⟩ := hp.2
  obtain ⟨W,hb⟩ := hc.2
  exact ⟨measurable_const.mul (measurable_const.add (hw.1.comp hm)),
    (hc.1.comp hm).mul (measurable_const.add (hp.1.comp hm)),
    ⟨|a| * (1+U),fun t x => abs_increment_le le_rfl (hu _ x)⟩,
    ⟨W*(1+V),fun t x => abs_increment_le (hb _ x) (hv _ x)⟩⟩

theorem IsCIRRealizedPath.interior {a : ℝ} {Q : ℝ → ℝ → ℝ}
    {q c r : I₀ → ℝ → ℝ} {ι : Θ → I₀} {R : Measure Traj} {w p : Θ × ℝ → ℝ}
    (hc : IsCIRBoundedSlice (fun z : Θ × ℝ => c (ι z.1) z.2))
    (hw : IsCIRBoundedSlice w) (hp : IsCIRBoundedSlice p)
    (h : IsCIRRealizedPath hν hr hT ξ a Q q c r ι (fun t x => w (t,x)) (fun t x => p (t,x)) R) :
    IsCIRInteriorLaw hT ξ ν rate (fun t x => a*(1+w (cl t,x)))
      (fun t x => c (ι (cl t)) x*(1+p (cl t,x))) R := by
  have hf := isCIRBoundedField_of_slices hT a hc hw hp
  obtain ⟨_,_,_,_,_,hR,_,_,hac,_,hg⟩ := h
  have hpos (t : Θ) := cirFactorPositive_of_ac R ν rate (Q t.val) t (hac t)
  obtain ⟨M,hM⟩ := hf.2.2.1
  obtain ⟨N,hN⟩ := hf.2.2.2
  exact ⟨hR,cirHistoryFactorPositive hT R hν hr hg hpos hM hN,hf,
    fun φ hφ => HasCIRHistoryGenerator.martingale hT R hg hf hφ⟩

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Every expected price and its adjoint use the same interior law. -/
def HasCIRInteriorPrices (a : ℝ) (Q : ℝ → ℝ → ℝ) (q c r : I₀ → ℝ → ℝ) (ι : Θ → I₀)
    (w p : D → Θ × ℝ → ℝ) (ε : ℝ) : Prop :=
  let _ := cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
  ∃ R : D → Measure Traj, ∀ y ∈ ball (0 : D) ε,
    IsCIRRealizedPath hν hr hT ξ a Q q c r ι (fun t x => w y (t,x)) (fun t x => p y (t,x)) (R y) ∧
    HasCIRPathPriceAdjoint hν hr hT ξ a Q q c r ι w p R y ∧
    IsCIRInteriorLaw hT ξ ν rate (fun t x => a*(1+w y (cl t,x)))
      (fun t x => c (ι (cl t)) x*(1+p y (cl t,x))) (R y)

theorem HasCIRExpectedPrices.interior {a : ℝ} {Q : ℝ → ℝ → ℝ}
    {q c r : I₀ → ℝ → ℝ} {ι : Θ → I₀} {w p : D → Θ × ℝ → ℝ} {ε : ℝ}
    (hc : IsCIRBoundedSlice (fun z : Θ × ℝ => c (ι z.1) z.2))
    (hw : ∀ y, IsCIRBoundedSlice (w y)) (hp : ∀ y, IsCIRBoundedSlice (p y))
    (h : HasCIRExpectedPrices hν hr hT ξ a Q q c r ι w p ε) :
    HasCIRInteriorPrices hν hr hT ξ a Q q c r ι w p ε := by
  refine h.elim fun R hR => ⟨R, fun y hy => ?_⟩
  have hv := hR y hy
  exact ⟨hv.1,hv.2,IsCIRRealizedPath.interior hν hr hT ξ hc (hw y) (hp y) hv.1⟩

end DufetelleMath.MathematicalFinance

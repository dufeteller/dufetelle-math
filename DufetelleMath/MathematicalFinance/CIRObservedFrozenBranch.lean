/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenLaw
import DufetelleMath.MathematicalFinance.CIRFrozenPriceBounds
import DufetelleMath.MathematicalFinance.CIRObservedJointBranch

/-! Fixed correlation and uniqueness in law throughout the open ball of observed markets. -/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "Θ" => Icc (0 : ℝ) T₀

local notation "I" => Icc (0 : ℝ) T

/-- The compensating or prescribed correlation is fixed before the perturbation. -/
def IsCIRReferenceCorrelation (ν rate ξ a₀ : ℝ) (c : Θ → ℝ → ℝ)
    (incl : I → Θ) (ρ : ℝ × ℝ → ℝ) : Prop :=
  Measurable ρ ∧ (∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z, |ρ z| ≤ r) ∧
  (∃ K : ℝ≥0, ∀ t, LipschitzWith K (fun x => ρ (t,x))) ∧
  ∀ t x, c (incl (clampTimeInterval hT.le t)) x = ρ (t,x)*ξ*Real.sqrt (rate/ν*a₀)

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] in
include hν hr in
theorem IsCIRReferenceCorrelation.field {a₀ L : ℝ} (ha : 0 < a₀)
    {c : Θ → ℝ → ℝ} {incl : I → Θ} {ρ : ℝ × ℝ → ℝ}
    (h : IsCIRReferenceCorrelation hT ν rate ξ a₀ c incl ρ) {w v : I × ℝ → ℝ}
    (hw : HasCIRFrozenPriceBounds hT ν rate a₀ L w v) :
    let cl := clampTimeInterval hT.le
    IsCIRFrozenField ν rate ξ (fun t x => a₀*(1+w (cl t,x)))
      (fun t x => c (incl (cl t)) x*(1+v (cl t,x)))
      (fun z => (rate/ν)*(a₀*(1+w (cl z.1,z.2)))) ρ := by
  intro cl
  have hm : 0 < a₀*(rate/ν)/6 := by have := zero_lt_one.trans hν; positivity
  obtain ⟨K,hK⟩ := h.2.2.1
  refine ⟨fun _ _ => rfl,?_,hw.1,h.1,fun z => hm.trans_le (hw.2.1 z.1 z.2).1,
    ⟨_,fun z => (hw.2.1 z.1 z.2).2⟩,h.2.1,
    ⟨_,K,fun t => ⟨hw.2.2.1 t,hK t⟩⟩,⟨_,hm,fun z => (hw.2.1 z.1 z.2).1⟩⟩
  intro t x
  have hb : 0 < rate/ν*a₀ := mul_pos (div_pos hr (zero_lt_one.trans hν)) ha
  dsimp only [cl]
  rw [h.2.2.2,hw.2.2.2,← mul_assoc (rate/ν) a₀,Real.sqrt_mul hb.le,mul_assoc]

variable {X Z ι κ : Type} {W : ι → Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Z, @NormedSpace ℝ Z _ G.toSeminormedAddCommGroup)
    (D : @PointwiseBanachAlgebraData Z ((Icc (0 : ℝ) T) × ℝ) δ.1 δ.2)
    (p : ∀ j, (Icc (0 : ℝ) T) → κ → Z → W j) (a b : ∀ j, (Icc (0 : ℝ) T) → κ → X → W j)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : E → (Icc (0 : ℝ) T) × ℝ → ℝ)
    (ε : ℝ) (Good : E → X → Prop)

/-- All signed price adjoints and path laws use the analytic increments
read from the solution of the physical equation. -/
def HasObservedFrozenBranch (law : X → I → Measure (ℝ × ℝ)) (Q : ℝ → ℝ → ℝ) (tol a₀ : ℝ) (q c r : Θ → ℝ → ℝ) (incl : I → Θ) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  ∃ ρ : ℝ × ℝ → ℝ, IsCIRReferenceCorrelation hT ν rate ξ a₀ c incl ρ ∧
  ∃ (u : E → X) (g : E → Z × Z), AnalyticOnNhd ℝ u (ball 0 ε) ∧
    AnalyticOnNhd ℝ g (ball 0 ε) ∧
    (∀ w ∈ closedBall (0 : E) ε, Good w (u w) ∧ ‖g w‖ < tol ∧
      MatchesCIRObservedIncrements D p a b (m w) (u w) (g w)) ∧
    (∀ y ∈ ball (0 : E) ε, (HasCIRBandPriceAdjoint hν hr ξ j a₀ q c r incl
      (fun h => D.eval (g h).1)
      (fun h v => deriv (fun x => D.eval (g h).1 (v.1,x)) v.2)
      (fun h => D.eval (g h).2) y) ∧
      HasCIRPathOperators hν hr hT.le ξ a₀ Q q c r incl
        (fun t x => D.eval (g y).1 (t,x)) (fun t x => D.eval (g y).2 (t,x))) ∧
    let _ := cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
    let w := fun h => D.eval (g h).1
    let v := fun h => D.eval (g h).2
    let cl := clampTimeInterval hT.le
    ∃ R : E → Measure C(I,ℝ × ℝ), ∀ y ∈ ball (0 : E) ε,
      IsCIRRealizedPath hν hr hT.le ξ a₀ Q q c r incl
        (fun t x => w y (t,x)) (fun t x => v y (t,x)) (R y) ∧
      HasCIRPathPriceAdjoint hν hr hT.le ξ a₀ Q q c r incl w v R y ∧
      IsCIRInteriorLaw hT.le ξ ν rate (fun t x => a₀*(1+w y (cl t,x)))
        (fun t x => c (incl (cl t)) x*(1+v y (cl t,x))) (R y) ∧
      (∀ t : I, (R y).map (fun z => z t) = law (u y) t) ∧
      IsCIRFrozenLaw hT ν rate ξ (fun t x => a₀*(1+w y (cl t,x)))
        (fun t x => c (incl (cl t)) x*(1+v y (cl t,x)))
        (fun z => (rate/ν)*(a₀*(1+w y (cl z.1,z.2)))) ρ (cirPriceGammaLaw ν rate (Q 0)) (R y)

theorem HasObservedJointBranch.frozen (law : X → I → Measure (ℝ × ℝ)) (Q : ℝ → ℝ → ℝ)
    (tol a₀ : ℝ) (q c r : Θ → ℝ → ℝ) (incl : I → Θ) (ha : 0 < a₀) (hξ : 0 < ξ)
    (hc : ∃ ρ, IsCIRReferenceCorrelation hT ν rate ξ a₀ c incl ρ)
    (hmatch : letI := δ.1; letI := δ.2
      ∀ (h : E) (x : X), Good h x → ∀ v : Z × Z,
      MatchesCIRObservedIncrements D p a b (m h) x v →
      HasCIRSpaceTimeLaw (law x) ∧ law x ⟨0,le_rfl,hT.le⟩ = cirPriceGammaLaw ν rate (Q 0) ∧
      ∃ L, HasCIRFrozenPriceBounds hT ν rate a₀ L (D.eval v.1) (D.eval v.2))
    (h : HasObservedJointBranch hν hr hT.le ξ j σ δ D p a b m ε Good law Q tol a₀ q c r incl) :
    HasObservedFrozenBranch hν hr hT ξ j σ δ D p a b m ε Good law Q tol a₀ q c r incl := by
  let _ := δ.1
  let _ := δ.2
  refine hc.elim fun ρ hρ => h.elim fun u hu => hu.elim fun g hg =>
    ⟨ρ,hρ,u,g,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,?_⟩
  refine hg.2.2.2.2.elim fun R hR => ⟨R,fun y hy => ?_⟩
  have he := hR y hy
  have hm := hg.2.2.1 y (ball_subset_closedBall hy)
  have hi := hmatch y (u y) hm.1 (g y) hm.2.2
  refine ⟨he.1,he.2.1,he.2.2.1,he.2.2.2,?_⟩
  have hf := IsCIRReferenceCorrelation.field hν hr hT ξ ha hρ hi.2.2.choose_spec
  exact hi.2.1 ▸ IsCIRFrozenField.law hν hr hξ hT hf hi.1 he.2.2.1 he.2.2.2

end DufetelleMath.MathematicalFinance

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRealizedPath
import Foundations.Analysis.LocalMarkedPrice

/-! The price of a signed product of observations on the continuous physical law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ : ℝ)

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Θ" => Icc (0 : ℝ) T
local notation "I₀" => Icc (0 : ℝ) T₀
local notation "cl" => clampTimeInterval hT

local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "start" => (⟨0,le_rfl,hT⟩ : Θ)
local notation "law[" Q "," t "]" => cirPriceGammaLaw ν rate (Q (t : Θ).val)

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "Δ[" d "," i "]" => ((d (Fin.succ i) : Θ).val - (d (Fin.castSucc i) : Θ).val)
local notation "shift[" d "," i "]" => fun u : ℝ => cl ((d (Fin.castSucc i) : Θ).val + u)

/-- One family of laws prices all finite products of essentially bounded signed marks.
The expression being differentiated is the physical path expectation. -/
def HasCIRPathPriceAdjoint (a : ℝ) (Q : ℝ → ℝ → ℝ) (q c r : I₀ → ℝ → ℝ) (ι : Θ → I₀)
    (w p : D → Θ × ℝ → ℝ) (R : D → Measure Traj) (y₀ : D) : Prop :=
  ∀ {n : ℕ} (d : Fin (n+1) → Θ) (_hd : Monotone d), d 0 = start →
    ∀ (m : Fin n → State → ℝ) (hm : ∀ i, Measurable (m i))
      {N : Fin n → ℝ} (hb : ∀ i, ∀ᵐ z ∂μ, ‖m i z‖ ≤ N i),
      let mark := fun i => boundedRealLpMultiplier (hm i).aestronglyMeasurable (hb i)
      ∃ (e : H) (L : H →L[ℝ] ℝ) (Z : Fin n → D → Op),
        let steps := List.ofFn fun i => (Z i,mark i)
        let f := fun y => ∫ ω, ∏ i : Fin n, m i (ω (d i.succ)) ∂R y
        (∀ᵐ z ∂μ, e z = 1) ∧ (∀ v : H, L v = ∫ z, v z ∂law[Q,d (Fin.last n)]) ∧
        (∀ᶠ y in 𝓝 y₀, ∀ i : Fin n,
          IsCIRBandStep hν hr ξ 0 a (q ∘ ι ∘ cl) (c ∘ ι ∘ cl) (r ∘ ι ∘ cl)
            (fun t x => w y (cl t,x)) (fun t => deriv (fun x => w y (cl t,x)))
            (fun t x => p y (cl t,x)) (d i.castSucc).val (d i.succ).val (Z i y)) ∧
        IsLocalMarkedPriceAt y₀ steps e L f

theorem HasCIRBandPriceAdjoint.pathPrice {a : ℝ} {Q : ℝ → ℝ → ℝ} {q c r : I₀ → ℝ → ℝ}
    {ι : Θ → I₀} {w p : D → Θ × ℝ → ℝ} {y₀ : D} {R : D → Measure Traj}
    (h : HasCIRBandPriceAdjoint hν hr ξ 0 a q c r ι w
      (fun y z => deriv (fun x => w y (z.1,x)) z.2) p y₀)
    (hq : IsCIRRegularReference ν rate T Q)
    (hrp : ∀ᶠ y in 𝓝 y₀, IsCIRRealizedPath hν hr hT ξ a Q q c r ι
      (fun t x => w y (t,x)) (fun t x => p y (t,x)) (R y)) :
    HasCIRPathPriceAdjoint hν hr hT ξ a Q q c r ι w p R y₀ := by
  intro n d hd hd₀ m hm N hb mark
  let θ := fun i : Fin n => shift[d,i]
  have init := (IsCIRRegularReference.pivotData hν hr hq).2
  refine init.elim fun e h₀ => (h₀.2 (d (Fin.last n))).elim fun L hl => ?_
  have he := h₀.1
  let duration := fun i : Fin n => Δ[d,i]
  have hst (i : Fin n) : (d i.castSucc).val ≤ (d i.succ).val := hd (Fin.castSucc_le_succ i)
  have hθ (i : Fin n) : Measurable (θ i) :=
    (clampTimeInterval hT).measurable.comp (measurable_const.add measurable_id)
  have hi : AnalyticAt ℝ (fun _ : D => e) y₀ := analyticAt_const
  have hv := h duration (fun i => sub_nonneg.mpr (hst i)) θ hθ m hm hb L hi
  refine hv.elim fun X hX => hX.elim fun Z hZ => ?_
  have hstep : ∀ᶠ y in 𝓝 y₀, ∀ i : Fin n,
      IsCIRBandStep hν hr ξ 0 a (q ∘ ι ∘ cl) (c ∘ ι ∘ cl) (r ∘ ι ∘ cl)
        (fun t x => w y (cl t,x)) (fun t => deriv (fun x => w y (cl t,x)))
        (fun t x => p y (cl t,x)) (d i.castSucc).val (d i.succ).val (Z i y) := by
    refine hZ.2.1.mono fun y hy i => ?_
    exact isCIRBandStep_of_shift hν hr ξ 0 (w := w) (p := p) (ι := ι) (y₀ := y)
      (d := fun y z => deriv (fun x => w y (z.1,x)) z.2)
      (clampTimeInterval hT) (hst i) (hZ.1 i y) (hy i)
  refine ⟨e,L,Z,he,fun v => (hl v).2,hstep,HasMarkedAdjointAt.localPrice hZ.2.2.1 ?_⟩
  refine (hrp.and hstep).mono fun y hh => ?_
  exact (IsCIRRealizedPath.marked_expectation hν hr hT ξ hh.1 hq e he y d hd hd₀ Z m hm hb
    hh.2).symm.trans (hl _).2.symm

end DufetelleMath.MathematicalFinance

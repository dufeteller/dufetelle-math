/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedRealizedPath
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

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T) (ξ : ℝ)

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Θ" => Icc (0 : ℝ) T
local notation "cl" => clampTimeInterval hT.le

local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "start" => (⟨0,le_rfl,hT.le⟩ : Θ)
local notation "law[" Q "," t "]" => cirPriceGammaLaw ν rate (Q (t : Θ).val)

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "Δ[" d "," i "]" => ((d (Fin.succ i) : Θ).val - (d (Fin.castSucc i) : Θ).val)
local notation "shift[" d "," i "]" => fun u : ℝ => cl ((d (Fin.castSucc i) : Θ).val + u)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace
variable {k : ℕ}
local notation "Dir" => (cirJointVarianceDirections T k : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))
local notation "Pred" => (D → Θ → Y → Prop)
local notation "Step[" F "," y "]" => IsCIRFormStep ν rate 0 (fun u => F y (cl u))

/-- A single family of continuous path measures prices every finite signed
product. The local price retains its marked adjoint and the actual form steps. -/
def HasCIRPerturbedPathPriceAdjoint (Q : ℝ → ℝ → ℝ) (F : Pred)
    (R : D → Measure Traj) (y₀ : D) : Prop :=
  ∀ {n : ℕ} (d : Fin (n+1) → Θ) (_hd : Monotone d), d 0 = start →
    ∀ (m : Fin n → State → ℝ) (hm : ∀ i, Measurable (m i))
      {N : Fin n → ℝ} (hb : ∀ i, ∀ᵐ z ∂μ, ‖m i z‖ ≤ N i),
      let mark := fun i => boundedRealLpMultiplier (hm i).aestronglyMeasurable (hb i)
      ∃ (e : H) (L : H →L[ℝ] ℝ) (Z : Fin n → D → Op),
        let steps := List.ofFn fun i => (Z i,mark i)
        let f := fun y => ∫ ω, ∏ i : Fin n, m i (ω (d i.succ)) ∂R y
        (∀ᵐ z ∂μ, e z = 1) ∧ (∀ v : H, L v = ∫ z, v z ∂law[Q,d (Fin.last n)]) ∧
        (∀ᶠ y in 𝓝 y₀, ∀ i : Fin n,
          Step[F,y] (d i.castSucc).val (d i.succ).val (Z i y)) ∧
        IsLocalMarkedPriceAt y₀ steps e L f

include hν hr in
theorem HasCIRFormAdjoint.perturbedPathPrice {a : ℝ} {Q c : ℝ → ℝ → ℝ}
    {w p : D → Θ × ℝ → ℝ} {u : D → Param} {F : Pred} {y₀ : D} {R : D → Measure Traj}
    (h : HasCIRFormAdjoint (ν := ν) (rate := rate) 0 F y₀)
    (hq : IsCIRRegularReference ν rate T Q)
    (hrp : ∀ᶠ y in 𝓝 y₀, IsCIRPerturbedRealizedPath (ν := ν) (rate := rate)
      hT ξ a Q c (w y) (p y) (u y) (F y) (R y)) :
    HasCIRPerturbedPathPriceAdjoint (ν := ν) (rate := rate) hT Q F R y₀ := by
  intro n d hd hd₀ m hm N hb mark
  let θ := fun i : Fin n => shift[d,i]
  have init := (IsCIRRegularReference.pivotData hν hr hq).2
  refine init.elim fun e h₀ => (h₀.2 (d (Fin.last n))).elim fun L hl => ?_
  have he := h₀.1
  let duration := fun i : Fin n => Δ[d,i]
  have hst (i : Fin n) : (d i.castSucc).val ≤ (d i.succ).val := hd (Fin.castSucc_le_succ i)
  have hθ (i : Fin n) : Measurable (θ i) :=
    (clampTimeInterval hT.le).measurable.comp (measurable_const.add measurable_id)
  have hi : AnalyticAt ℝ (fun _ : D => e) y₀ := analyticAt_const
  have hv := h duration (fun i => sub_nonneg.mpr (hst i)) θ hθ m hm hb L hi
  refine hv.elim fun X hX => hX.elim fun Z hZ => ?_
  have hstep : ∀ᶠ y in 𝓝 y₀, ∀ i : Fin n,
      Step[F,y] (d i.castSucc).val (d i.succ).val (Z i y) := by
    refine hZ.2.1.mono fun y hy i => ?_
    obtain ⟨A,hA,hP⟩ := hZ.1 i y
    exact ⟨hst i,X i y,A,hy i,hA,hP⟩
  refine ⟨e,L,Z,he,fun v => (hl v).2,hstep,HasMarkedAdjointAt.localPrice hZ.2.2.1 ?_⟩
  refine (hrp.and hstep).mono fun y hh => ?_
  exact (IsCIRPerturbedRealizedPath.marked_expectation hν hr hT ξ hh.1 hq e he y d hd hd₀ Z m hm hb
    hh.2).symm.trans (hl _).2.symm

end DufetelleMath.MathematicalFinance

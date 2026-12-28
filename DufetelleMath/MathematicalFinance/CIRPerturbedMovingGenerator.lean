/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedGeneratorEquation
import DufetelleMath.MathematicalFinance.CIRMovingLightGenerator

/-! Transfer from the actual signed flux equation to the perturbed generator. -/

open Filter MeasureTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} {s : ℕ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "G" => cirPhysicalJetTimeGraph ν rate 0 T false
local notation "Z" => (ℝ × ℝ)
local notation "Tr[" g "]" => zeroTracePivotTrace hT.le S[0] g

local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "I" => (Θ × ℝ)
local notation "W[" w "," t "]" => (fun x : ℝ => 1+(w) ((t),x))
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr 0 false l 0
local notation "cl[" t "]" => clampTimeInterval hT.le t

/-- Shift the dual derivative by the prescribed correction to reuse the
moving-reference equation. The price score in this shift is unchanged. -/
theorem HasCIRMovingLightReferenceAt.perturbed (ξ a : ℝ) (q : ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (w p : I → ℝ) (e : Param) (t : Θ) (F₀ D : ℝ → ℝ)
    {Q C ε : ℝ} (stationary : Bool) (U u : V) (du : V →L[ℝ] ℝ) (center f extra : H × H)
    (hU : ∀ᵐ z ∂μ, S[0] U z = 1) (hX : S[1] U = 0) (hY : S[2] U = 0)
    (hrf : HasCIRMovingLightReferenceAt hν hr ξ 0 a q (c t.val) F₀ D stationary u du f)
    (hcenter : IsCIRLightCenterAt hν hr ξ 0 a q (c t.val) stationary center)
    (hpair : IsCIRLightFluxDecomposition hν hr 0 a q (c t.val)
      (fun x => deriv (c t.val) x + c t.val x * q x)
      (fun x => w (t,x)) (fun x => p (t,x)) u center (f + extra))
    (hcor : HasCIRSpatialCorrection 0 hT.le a ξ q c w p e t (U+u) extra)
    (hq : Continuous q) (hc₀ : ContDiff ℝ 1 (c t.val))
    (hw : ContDiff ℝ 1 (fun x => w (t,x))) (hp : ContDiff ℝ 1 (fun x => p (t,x)))
    (hB : ∀ x, |q x| ≤ Q ∧ |c t.val x| ≤ C ∧ |deriv (c t.val) x| ≤ C)
    (hs : ∀ x, |w (t,x)| ≤ ε ∧ |deriv (fun y => w (t,y)) x| ≤ ε ∧
      |p (t,x)| ≤ ε ∧ |deriv (fun y => p (t,y)) x| ≤ ε) :
    IsCIRPerturbedEquationAt hν hr hT a ξ c w p e t F₀ D (U+u) du := by
  obtain ⟨A,B',K,L,r,ha,hb,hc,hl,hr',hx,hd,hu⟩ := hrf
  have href : HasCIRMovingLightReferenceAt hν hr ξ 0 a q (c t.val) F₀ D stationary
      u (du + R[L] extra) (f + extra) := by
    refine ⟨A,B',K,L,r,ha,hb,hc,hl,hr',hx,hd,?_⟩
    rw [add_right_comm,hu,map_add]
  refine ⟨hc₀,contDiff_const.add hw,contDiff_const.add hp,q,L,extra,hl.and hx,hcor,?_⟩
  exact HasCIRMovingLightReferenceAt.generator hν hr ξ a q (c t.val)
    (fun x => w (t,x)) (fun x => p (t,x)) F₀ D stationary U u (du + R[L] extra) center
    (f + extra) hU hX hY href hcenter hpair hq hc₀ hw hp hB hs

end DufetelleMath.MathematicalFinance

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandTotalTrace
import DufetelleMath.MathematicalFinance.CIRUnitPathMarginal
import DufetelleMath.MathematicalFinance.CIRPricingReference

/-! Marginal identity for the continuous path law of a shifted light state. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {ν rate T s t : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μe" => cirEnergyMeasure ν rate 0 false
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))
local notation "U[" t "]" => (Lp V 2 τ[t] : Type)
local notation "B[" t "]" => (U[t] →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))
local notation "P[" t "]" => C(Icc (0 : ℝ) t,H)
local notation "Path" => (ℝ → ℝ → ℝ)

local notation "Θ" => Icc (0 : ℝ) T
local notation "Op" => (H →L[ℝ] H)
local notation "G" => cirPhysicalJetTimeGraph ν rate 0 T false

variable {T₀ : ℝ} (hT : 0 ≤ T)
local notation "I" => Icc (0 : ℝ) T₀
local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "cl" => clampTimeInterval hT

theorem IsCIRRealizedPath.totalMarginal {a : ℝ} {Q : Path} {q c r : I → ℝ → ℝ}
    {ι : Θ → I} {w p : Θ → ℝ → ℝ} {R : Measure Traj}
    (h : IsCIRRealizedPath hν hr hT ξ a Q q c r ι w p R)
    (href : HasCIRPricingReference ν rate Q q c r ι)
    (hq : IsCIRRegularReference ν rate T Q) (hpos : ∀ t ∈ Ioo 0 T, ∀ z, 0 < Q t z)
    (hw : ∀ t, ContDiff ℝ 1 (w t)) (hp : ∀ t, Continuous (p t))
    (v : V) (x : G) (hv : ∀ᵐ z ∂μe, S v z = 1)
    {F D : ℝ → ℝ → ℝ} (hm : IsCIRMovingRatio T F D)
    (hF : ∀ t ∈ Icc 0 T, ∀ z, F t z = Q t z / cirPriceBandWeight 0 z)
    (he : ∀ᵐ t ∂τ[T], IsCIRGeneratorEquationAt hν hr ξ (fun z => a*(1+w (cl t) z))
      (fun z => c (ι (cl t)) z*(1+p (cl t) z)) (F t) (D t) (v+x.val.1 t) (x.val.2 t)) (t : Θ) :
    R.map (fun u => u t) = (cirPriceGammaLaw ν rate (Q t.val)).withDensity
      (fun z => ENNReal.ofReal (1 + (zeroTraceTimeEnergyEmbedding hT S x).val.1 t z)) := by
  refine h.elim fun Z h₀ => h₀.2.2.elim fun K h₁ => ?_
  have hZ := h₀.1
  have hK := h₁.1
  have hl := h₁.2.2.1
  refine (HasCIRPricingReference.profile hT href w p hw hp).elim fun f hf => hf.elim fun g hg => ?_
  have hrf := hg.1
  have hb := hg.2
  have heq := cirBandStep_totalTrace hν hr ξ hT (Z := Z 0)
    (q := q ∘ ι ∘ cl) (c := c ∘ ι ∘ cl) (r := r ∘ ι ∘ cl)
    (w := fun u => w (cl u)) (d := fun u => deriv (w (cl u))) (p := fun u => p (cl u))
    (a := a) (hZ 0) v x hrf hpos hb hm hF he t
  refine (cirUnitPathMarginal hν hr hT (R := R) (Z := Z) hq hK hl (S v) hv t).trans ?_
  refine (congrArg (fun b : H => (cirPriceGammaLaw ν rate (Q t.val)).withDensity
    (fun z => ENNReal.ofReal (b z))) heq).trans ?_
  refine withDensity_congr_ae (((IsCIRRegularReference.pivotData hν hr hq).1 t).ae_le ?_)
  let y := (zeroTraceTimeEnergyEmbedding hT S x).val.1 t
  refine ((Lp.coeFn_add (S v) y).and hv).mono fun z hz => ?_
  exact congrArg ENNReal.ofReal (hz.1.trans (congrArg (· + y z) hz.2))

end DufetelleMath.MathematicalFinance

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedDerivativeUnique
import DufetelleMath.MathematicalFinance.CIRTotalMarginal
import DufetelleMath.MathematicalFinance.CIRPerturbedRealizedPath

/-! Marginals of the perturbed path law from the total-state equation. -/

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

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace
variable {n : ℕ} (hT : 0 < T)
local notation "Dir" => (cirJointVarianceDirections T n : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "cl" => clampTimeInterval hT.le

/-- The state equation and the equation determined by any representing form
have identical dual derivatives. Therefore their continuous traces agree at
every date, including the endpoints. -/
theorem IsCIRPerturbedRealizedPath.totalMarginal {a : ℝ} {Q c f g : Path}
    {w p : Θ × ℝ → ℝ} {e : Param} {R : Measure Traj} {F : Θ → Y → Prop}
    (h : IsCIRPerturbedRealizedPath (ν := ν) (rate := rate) hT ξ a Q c w p e F R)
    (hu : ∀ i A B₀, F i A → F i B₀ → A = B₀)
    (href : IsCIRBandReference ν rate T Q f)
    (hp : IsCIRPerturbedFormProfile hν hr hT a ξ c w p e f g (fun t => F (cl t)))
    (hq : IsCIRRegularReference ν rate T Q) (hpos : ∀ t ∈ Ioo 0 T, ∀ z, 0 < Q t z)
    (v : V) (x : G) (hv : ∀ᵐ z ∂μe, S v z = 1)
    {f₀ d : Path} (hm : IsCIRMovingRatio T f₀ d)
    (hF : ∀ t ∈ Icc 0 T, ∀ z, f₀ t z = Q t z / cirPriceBandWeight 0 z)
    (he : ∀ᵐ t ∂τ[T], IsCIRPerturbedEquationAt hν hr hT a ξ c w p e (cl t)
      (f₀ t) (d t) (v+x.val.1 t) (x.val.2 t)) (t : Θ) :
    R.map (fun u => u t) = (cirPriceGammaLaw ν rate (Q t.val)).withDensity
      (fun z => ENNReal.ofReal (1 + (zeroTraceTimeEnergyEmbedding hT.le S x).val.1 t z)) := by
  obtain ⟨Z,hZ,_,_,K,hK,_,hl,_⟩ := h
  have heq := cirFormStep_shiftedTrace ν rate hT.le (Z := Z 0)
    (P := fun t => F (cl t)) (fun s => hu (cl s)) (hZ 0) v x
  have hi : ∀ᵐ u ∂τ[T], u ∈ Ioo 0 T := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hact : ∀ᵐ u ∂τ[T], ∀ A : Y, F (cl u) A → x.val.2 u + A (v+x.val.1 u) = 0 := by
    refine (he.and hi).mono fun u hz A hA => ?_
    have h₀ := Ioo_subset_Icc_self hz.2
    have hf : f₀ u = f u := funext fun z => (hF u h₀ z).trans ((href u h₀).2 z).symm
    have hd := hm.eq_derivative hp.1 hF (fun i hi => (href i hi).2) hz.2
    have hpf (z : ℝ) : 0 < f u z :=
      lt_of_lt_of_eq (div_pos (hpos u hz.2 z)
        (show 0 < cirPriceBandWeight 0 z from Real.exp_pos _)) ((href u h₀).2 z).symm
    have hh := (congrArg₂ (fun l k => IsCIRPerturbedEquationAt hν hr hT a ξ c w p e (cl u)
      l k (v+x.val.1 u) (x.val.2 u)) hf hd).mp hz.1
    have ht := hp.2 u hz.2 A hA (v+x.val.1 u) (-(A (v+x.val.1 u))) (neg_add_cancel _)
    exact eq_neg_iff_add_eq_zero.mp
      (IsCIRPerturbedEquationAt.derivative_unique hν hr hT hpf hh ht)
  have heq' := heq hact t
  refine (cirUnitPathMarginal hν hr hT.le (R := R) (Z := Z) hq hK hl (S v) hv t).trans ?_
  refine (congrArg (fun b : H => (cirPriceGammaLaw ν rate (Q t.val)).withDensity
    (fun z => ENNReal.ofReal (b z))) heq').trans ?_
  refine withDensity_congr_ae (((IsCIRRegularReference.pivotData hν hr hq).1 t).ae_le ?_)
  let y := (zeroTraceTimeEnergyEmbedding hT.le S x).val.1 t
  refine ((Lp.coeFn_add (S v) y).and hv).mono fun z hz => ?_
  exact congrArg ENNReal.ofReal (hz.1.trans (congrArg (· + y z) hz.2))

end DufetelleMath.MathematicalFinance

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointMultiplier
import DufetelleMath.MathematicalFinance.CIRFluxJetProjection
import Foundations.Analysis.DiagonalPairFamily

/-! Coordinate laws for diagonal multiplication of paired fluxes. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)

local notation "τ₀" => volume.restrict (Ioc 0 T)
local notation "μ[" i "," w "]" => cirEnergyMeasure ν rate (i : ℝ) w
local notation "Y[" w "]" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 μ[i,w]) 2 τ₀)
local notation "D[" k "]" => (cirJointVarianceDirections T k : Type)
local notation "X[" k "]" => (D[k] × D[k])
local notation "State" => (ℝ × ℝ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "J[" dx "]" => cirJointMultiplier dx

/-- Either multiplier, evaluated at the time representative on the real line. -/
noncomputable def cirJointPairMultiplier {s : ℕ} (dx second : Bool) (x : X[s]) (t : ℝ) (z : State) :=
  J[dx] (if second then x.2 else x.1) (projIcc 0 T hT t) z

theorem cirJointPairMultiplier_linear {s : ℕ} (dx second : Bool) (t : ℝ) (z : State) :
    IsLinearMap ℝ (fun x : X[s] => cirJointPairMultiplier hT dx second x t z) := by
  cases second <;> exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

private theorem pairMultiply {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : Measure ℝ} (p q : Lp (Lp ℝ 2 μ × Lp ℝ 2 μ) 2 σ)
    (u v a b : Lp (Lp ℝ 2 μ) 2 σ) (f g : ℝ → Ω → ℝ)
    (hp : ∀ᵐ t ∂σ, p t = (u t,v t)) (hq : ∀ᵐ t ∂σ, q t = (a t,b t))
    (hf : ∀ᵐ t ∂σ, a t =ᵐ[μ] fun z => f t z * u t z)
    (hg : ∀ᵐ t ∂σ, b t =ᵐ[μ] fun z => g t z * v t z) :
    ∀ᵐ t ∂σ, (∀ᵐ z ∂μ, (q t).1 z = f t z * (p t).1 z) ∧
      (∀ᵐ z ∂μ, (q t).2 z = g t z * (p t).2 z) := by
  filter_upwards [hp,hq,hf,hg] with t ht ht' hf' hg'
  rw [ht,ht']
  exact ⟨hf',hg'⟩

variable (w : Bool) [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) w)]

local notation "F[" n "]" => cirWeakFluxJet (T := T) hν hr w n
local notation "A[" n "]" => cirFluxJetCoord (T := T) hν hr w n
local notation "R[" n "]" => RealizesCIRFluxPair (T := T) hν hr w n
local notation "Z[" u "]" => (fun i : ℤ => (u) i 0)
local notation "P" => IsCIRJointPivotValue (ν := ν) (rate := rate) hT w
local notation "L[" dx "," j "]" => cirJointPairMultiplier hT dx j

/-- Observable action on one weight of a prescribed physical flux. -/
def IsCIRJointFluxValue (n : ℕ) {s : ℕ} (dx : Bool) (x : X[s]) (U V : F[n]) : Prop :=
  HasDiagonalPairRead (μ := fun i : ℤ => μ[i,w]) (τ := τ₀) (fun i u => A[n] u 0 i)
    L[dx,false] L[dx,true] x U V

theorem isCIRJointFluxValue_of_pivots {n s : ℕ} {dx : Bool} {x : X[s]} {U V : F[n]}
    {u v a b : Y[w]} (hu : R[n] U u v) (hv : R[n] V a b)
    (hf : P (J[dx] x.1) Z[u] Z[a]) (hg : P (J[dx] x.2) Z[v] Z[b]) :
    IsCIRJointFluxValue hν hr hT w n dx x U V :=
  fun i => pairMultiply (A[n] U 0 i) (A[n] V 0 i) (u i 0) (v i 0) (a i 0) (b i 0)
    (L[dx,false] x) (L[dx,true] x) (hu.coord_ae i 0) (hv.coord_ae i 0) (hf i) (hg i)

end DufetelleMath.MathematicalFinance

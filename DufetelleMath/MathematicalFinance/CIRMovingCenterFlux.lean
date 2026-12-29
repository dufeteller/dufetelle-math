/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFluxSum
import DufetelleMath.MathematicalFinance.CIRMovingPurePointwisePair
import DufetelleMath.MathematicalFinance.CIRScalarSlice
import DufetelleMath.MathematicalFinance.CIRSignedFluxCoordinates

/-! Spatial currents of the unit scalar center at almost every date in every light band. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open BanachLSV
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace
variable {ν rate T a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (j : ℤ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "π₀" => clampTimeInterval hT.le
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "W[" z "," i "," t "]" => cirScalarBochnerJet hT.le (n+1) z j i t
local notation "F[" z "," t "]" => cirFluxJetCoord hν hr false (n+1) (z).val.1 0 j t
local notation "G[" x "]" => cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1
local notation "U[" x "," t "]" => (G[x]).val.2 t
local notation "Rep[" hs "," z "," t "]" => scalarPriceRepresentative hT.le hs z (π₀ t)
local notation "ProdSrc" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n
variable (α : C(Icc (0:ℝ) T,ℝ)) (hα : ∀ t, α t ≤ rate/4)
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r) (d : Icc (0:ℝ) T → CIRMovingDriftAt B)
  (q : ℝ → ℝ) (b c k l : ℕ → ℝ → ℝ → ℝ)
local notation "P" => @IsCIRMovingPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n α hα
local notation "Price[" t "]" => IsCIRMovingPriceFlux hν hr j (s (π₀ t)) (d (π₀ t))
local notation "Mixed[" t "]" => IsCIRMovingMixedFlux (ν:=ν) (rate:=rate) j (d (π₀ t))
local notation "C[" t "]" => cirMovingReferenceGraph hν hr (j:ℝ) false (hα (π₀ t))

structure HasCIRMovingFluxPath {T a₀ a₁ r B : ℝ} (hT : 0 ≤ T) (ν rate : ℝ)
    (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r) (d : Icc (0:ℝ) T → CIRMovingDriftAt B)
    (q : ℝ → ℝ) (b c k l : ℕ → ℝ → ℝ → ℝ) : Prop where
  price : ∀ t, Measurable (b 0 t)
  drift : ∀ t, Measurable (c 0 t)
  transport : ∀ t, Measurable (k 0 t)
  correction : ∀ t, Measurable (l 0 t)
  coeff : ∀ t, IsCIRMovingFluxAt ν rate (s (clampTimeInterval hT t))
    (d (clampTimeInterval hT t)) q (b 0 t) (c 0 t) (k 0 t) (l 0 t)

local notation "Path" => HasCIRMovingFluxPath hT.le ν rate s d q b c k l

theorem cirMovingProjIcc_eq_clamp {T : ℝ} (h : 0 ≤ T) (t : ℝ) :
    projIcc 0 T h t = clampTimeInterval h t := by
  apply Subtype.ext
  exact congrArg (max 0) (min_comm T t)

def HasCIRMovingCenterFlux : Prop :=
  ∀ (z : Z) (f : J), IsCIRScalarCenter hT.le (n+1) z → P z z b c k l f →
    ∀ᵐ t ∂τ, Price[t] (fun _ => 1) C[t] (F[f,t]).1 ∧ Mixed[t] (fun _ => 1) q C[t] (F[f,t]).2

theorem cirMovingCenterFlux_ae (h : Path) :
    HasCIRMovingCenterFlux hν hr hT n j α hα s d q b c k l := by
  intro z f hz hf
  have he := hf.light_pointwise_ae h.price h.drift h.transport h.correction j
  filter_upwards [he,hz.bochner_ae j] with t ht hu
  rw [cirMovingProjIcc_eq_clamp] at ht
  have hu' : W[z,1,t] =ᵐ[volume] deriv (fun _ : ℝ => (1:ℝ)) :=
    hu.2.mono fun x hx => hx.trans (deriv_const x (1:ℝ)).symm
  refine cirMovingPureValues_flux hν hr j _ _ _ (hα (π₀ t)) (h.coeff t) _ _ ?_
  exact IsCIRMovingPureValues.congr_price j _
    (p:=W[z,0,t]) (p':=W[z,1,t]) (w:=W[z,0,t]) (w':=W[z,1,t]) ht hu.1 hu' hu.1 hu'

end DufetelleMath.MathematicalFinance

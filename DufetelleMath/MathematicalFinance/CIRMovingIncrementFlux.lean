/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCenterFlux

/-! Pointwise pure and product currents yield precisely the two scalar increments on the total state. -/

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
local notation "Path" => HasCIRMovingFluxPath hT.le ν rate s d q b c k l

def HasCIRMovingIncrementFlux (hs : 2 ≤ n+1) : Prop :=
  ∀ (w y : Z) (x : X) (f g : J), P w y b c k l f → ProdSrc w y x b c k l g →
    ∀ᵐ t ∂τ, Price[t] Rep[hs,w,t] (C[t]+U[x,t]) (F[f,t]+F[g,t]).1 ∧
      Mixed[t] Rep[hs,y,t] q (C[t]+U[x,t]) (F[f,t]+F[g,t]).2

theorem cirMovingIncrementFlux_ae (hs : 2 ≤ n+1) (h : Path) :
    HasCIRMovingIncrementFlux hν hr hT n j α hα s d q b c k l hs := by
  intro w y x f g hf hg
  have he := hf.light_pointwise_ae h.price h.drift h.transport h.correction j
  have he' := hg.light_ae h.price h.drift h.transport h.correction j
  filter_upwards [he,he',scalarPriceRepresentative_bochner_ae hT.le hs w j,
    scalarPriceRepresentative_bochner_ae hT.le hs y j] with t ht ht' hw hy
  rw [cirMovingProjIcc_eq_clamp] at ht
  refine cirMovingFluxPair_total hν hr j _ _ _ (hα (π₀ t)) (h.coeff t)
    (U[x,t]) (F[f,t]).1 (F[f,t]).2 (F[g,t]).1 (F[g,t]).2 ?_ ?_
  · exact IsCIRMovingPureValues.congr_price j _
      (p:=W[w,0,t]) (p':=W[w,1,t]) (w:=W[y,0,t]) (w':=W[y,1,t]) ht hw.1 hw.2 hy.1 hy.2
  · exact IsCIRMovingProductValues.congr_price j
      (p:=W[w,0,t]) (p':=W[w,1,t]) (w:=W[y,0,t]) (w':=W[y,1,t]) (u:=U[x,t]) ht' hw.1 hw.2 hy.1 hy.2

end DufetelleMath.MathematicalFinance

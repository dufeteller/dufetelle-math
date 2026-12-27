/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIREnergyFibreSeq
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetNormed

/-! Linearity of the square-root fibre sequence, including the additional energy derivative. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

private theorem mapFibreCombination {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F G : X →L[ℝ] Y) (s : ℕ) (a r : ℝ) (u v w : Fin (s+1) → X)
    (h : ∀ i, w i = a • u i + r • v i) (k : Fin (s+2)) :
    let J (p : Fin (s+1) → X) : Fin (s+2) → Y :=
      Fin.lastCases (G (p (Fin.last s))) (fun i => F (p i))
    J w k = a • J u k + r • J v k := by
  intro J
  induction k using Fin.lastCases with
  | last => simp only [J, Fin.lastCases_last, h, map_add, map_smul]
  | cast i => simp only [J, Fin.lastCases_castSucc, h, map_add, map_smul]

section Sequence

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : Measure ℝ}
local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)
local notation "W[" j "]" => (Lp (Lp E 2 μ[j]) 2 τ : Type)

private theorem extendFibreCombination (s : ℕ) (a r : ℝ)
    (u v w : ∀ j : ℤ, Fin (s+1) → W[j]) (j : ℤ) (k : ℕ)
    (h : ∀ i, w j i = a • u j i + r • v j i) :
    cirFibreJetSeq w j k = a • cirFibreJetSeq u j k + r • cirFibreJetSeq v j k := by
  by_cases hk : k ≤ s
  · rw [cirFibreJetSeq_apply _ _ hk, cirFibreJetSeq_apply _ _ hk, cirFibreJetSeq_apply _ _ hk]
    exact h _
  · simp only [cirFibreJetSeq, dite_eq_right hk, smul_zero, add_zero]

private theorem fibreCombinationLp_ae {η : Measure ℝ} (a r : ℝ) (u v : Lp E 2 η) :
    ∀ᵐ x ∂η, (a • u + r • v : Lp E 2 η) x = a • u x + r • v x := by
  filter_upwards [Lp.coeFn_add (a • u) (r • v), Lp.coeFn_smul a u, Lp.coeFn_smul r v]
    with x hx hu hv
  exact hx.trans (congrArg₂ (· + ·) hu hv)

private theorem fibreCombination_ae (j : ℤ) (a r : ℝ) {u v w : W[j]}
    (h : w = a • u + r • v) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, w t x = a • u t x + r • v t x := by
  have ha : volume ≪ μ[j] :=
    withDensity_absolutelyContinuous' (continuous_cirScalarPriceWeight j).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (cirScalarPriceWeight_pos j x)).ne')
  subst w
  filter_upwards [fibreCombinationLp_ae a r u v] with t ht
  rw [ht]
  exact ha.ae_le (fibreCombinationLp_ae a r (u t) (v t))

end Sequence

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
local notation "τ" => volume.restrict (Ioc 0 T)

section Weight

variable (heavy : Bool) [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]
attribute [local instance] cirSqrtFibrePriceGraphGroup cirSqrtFibrePriceGraphSpace

local notation "V[" j "]" => (cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) : Type)
local notation "J[" j "]" => cirSquareRootFibreBochnerJet τ hν hr j heavy
local notation "Y[" s "]" => cirWeakEnergyJet hν hr hT heavy s
local notation "Z[" s "," j "," u "]" => fun i => (cirEnergyJetCoord hν hr hT heavy s i j u).val.2
local notation "E[" s "]" => cirEnergyFibreSeq hν hr hT heavy s

private theorem squareRootFibreCombination (s : ℕ) (j : ℤ) (a r : ℝ)
    (u v w : Fin (s+1) → Lp V[(j : ℝ)] 2 τ)
    (h : ∀ i, w i = a • u i + r • v i) (k : Fin (s+2)) :
    J[(j : ℝ)] s w k = a • J[(j : ℝ)] s u k + r • J[(j : ℝ)] s v k := by
  let S := (cirProductPivotSections hν hr (j : ℝ) heavy).toContinuousLinearMap
  let L := cirClosedEnergyGraph_hardyMul hν hr (j : ℝ) heavy false
  let X := cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate (j : ℝ) heavy) 1
  exact mapFibreCombination ((S.comp L).compLpL 2 τ)
    ((S.comp (Real.sqrt (ν/rate) • X)).compLpL 2 τ) s a r u v w h k

private theorem energyFibreCombination (s : ℕ) (a r : ℝ) (u v w : Y[s]) (j : ℤ) (k : ℕ)
    (h : ∀ i, Z[s,j,w] i = a • Z[s,j,u] i + r • Z[s,j,v] i) :
    E[s] w j k = a • E[s] u j k + r • E[s] v j k :=
  extendFibreCombination (s+1) a r
    (cirWeakEnergyJetSquareRootFibre hν hr hT heavy s u)
    (cirWeakEnergyJetSquareRootFibre hν hr hT heavy s v)
    (cirWeakEnergyJetSquareRootFibre hν hr hT heavy s w) j k
    (squareRootFibreCombination hν hr heavy s j a r Z[s,j,u] Z[s,j,v] Z[s,j,w] h)

end Weight

variable [ι₀ : ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [ι₁ : ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]
local notation "P[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT ι₀ ι₁ n
local notation "N[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT ι₀ ι₁ n
local notation "H[" n "," u "]" => @cirEnergyFibreSeq ν rate T hν hr hT true ι₁ n (u).val.2
local notation "L[" n "," u "]" => @cirEnergyFibreSeq ν rate T hν hr hT false ι₀ (n+1) (u).val.1

/-- Form a linear combination using an explicitly supplied real normed structure. -/
noncomputable abbrev normedLinearCombination {X : Type}
    (N : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (a r : ℝ) (u v : X) : X :=
  letI := N.1
  letI := N.2
  a • u + r • v

/-- Linear combination in the native normed structure of the physical two-weight jet. -/
noncomputable abbrev cirPairedEnergyJetCombination (n : ℕ) :=
  @normedLinearCombination P[n] N[n]

local notation "B[" n "," a "," r "," u "," v "]" => @cirPairedEnergyJetCombination ν rate T hν hr hT ι₀ ι₁ n a r u v

/-- The heavy square-root fibre sequence is linear in the native two-weight state. -/
theorem cirEnergyFibreSeq_heavy_linearCombination (n : ℕ) (a r : ℝ) (u v : P[n]) (j : ℤ) (k : ℕ) :
    H[n,B[n,a,r,u,v] ] j k = a • H[n,u] j k + r • H[n,v] j k :=
  @energyFibreCombination ν rate T hν hr hT true ι₁ n a r u.val.2 v.val.2 (B[n,a,r,u,v]).val.2 j k (fun _ => rfl)

/-- The same identity at the heavy weight holds at almost every date and physical price. -/
theorem cirEnergyFibreSeq_heavy_linearCombination_ae (n : ℕ) (a r : ℝ) (u v : P[n]) (j : ℤ) (k : ℕ) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      H[n,B[n,a,r,u,v] ] j k t x = a • H[n,u] j k t x + r • H[n,v] j k t x :=
  fibreCombination_ae j a r (@cirEnergyFibreSeq_heavy_linearCombination ν rate T hν hr hT ι₀ ι₁ n a r u v j k)

/-- The light square-root fibre sequence is linear in the native two-weight state. -/
theorem cirEnergyFibreSeq_light_linearCombination (n : ℕ) (a r : ℝ) (u v : P[n]) (j : ℤ) (k : ℕ) :
    L[n,B[n,a,r,u,v] ] j k = a • L[n,u] j k + r • L[n,v] j k :=
  @energyFibreCombination ν rate T hν hr hT false ι₀ (n+1) a r u.val.1 v.val.1 (B[n,a,r,u,v]).val.1 j k (fun _ => rfl)

/-- The same identity at the light weight holds at almost every date and physical price. -/
theorem cirEnergyFibreSeq_light_linearCombination_ae (n : ℕ) (a r : ℝ) (u v : P[n]) (j : ℤ) (k : ℕ) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      L[n,B[n,a,r,u,v] ] j k t x = a • L[n,u] j k t x + r • L[n,v] j k t x :=
  fibreCombination_ae j a r (@cirEnergyFibreSeq_light_linearCombination ν rate T hν hr hT ι₀ ι₁ n a r u v j k)

end DufetelleMath.MathematicalFinance

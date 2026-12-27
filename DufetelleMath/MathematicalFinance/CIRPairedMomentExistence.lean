/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformTimeEnergyScalarMomentJet
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetExt
import DufetelleMath.MathematicalFinance.CIRScalarBochnerJet
import DufetelleMath.MathematicalFinance.CIRLocalScalarPriceTimeProduct
import DufetelleMath.MathematicalFinance.CIRWeakEnergyJetSquareRootNorm

/-! Light-band scalar moments of a physical two-weight pair. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)

section Pivot

variable (hT : 0 ≤ T) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "ν₀" => zero_lt_one.trans hν
local notation "G[" j "]" => timeContinuousImageGraph hT
  (cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate (j : ℝ) heavy) 0)

private theorem timeEnergyFamily_agree (g : cirUniformTimeEnergyFamily ν₀ hr hT heavy) (i j : ℤ) :
    cirTimeEnergy_changeCenter ν₀ hr hT heavy i j (g.val i) = g.val j :=
  sub_eq_zero.mp (Set.mem_iInter₂.mp (Set.mem_iInter₂.mp g.prop _ ⟨i,rfl⟩) _ ⟨j,rfl⟩)

/-- The continuous physical pivots of the uniform energy family agree at every date. -/
theorem cirUniformTimeEnergyFamily_pivot_changeCenter
    (g : cirUniformTimeEnergyFamily ν₀ hr hT heavy) (i j : ℤ) (t : Icc (0 : ℝ) T) :
    cirEnergyPivot_changeCenter ν₀ hr heavy i j ((g.val i).val.1 t) = (g.val j).val.1 t :=
  congrArg (fun z : G[j] => z.val.1 t) (timeEnergyFamily_agree hν hr hT heavy g i j)

end Pivot

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

variable (hT : 0 < T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "γ" => gammaMeasure ν rate
local notation "Z[" n "," j "," k "," u "]" => cirEnergyJetCoord hν hr hT.le false (n+1) k j u

/-- The light jet of a physical pair gives the full continuous moment through order
n+1, with a bound in the paired norm and no choice of localization center. -/
theorem exists_cirPairedEnergyJet_scalarMoment (n : ℕ) {ψ ψx : ℝ → ℝ}
    (hψS : ContDiff ℝ ∞ ψ) (hψ : MemLp ψ 2 γ) (hψx : MemLp ψx 2 γ)
    (hMatch : ∀ᵐ y ∂γ, ψx y * Real.sqrt (rate*y/ν) = ψ y)
    (u : cirPairedEnergyJet hν hr hT.le n) :
    let A := Real.sqrt (∫ y, (ψ y)^2 ∂γ)
    let D := Real.sqrt (∫ y, (ψx y)^2 ∂γ)
    let B := cirPairedEnergyJetNorm hν hr hT.le n u
    ∃ U,
      cirScalarTimeJetNorm (s := n+1) hT.le U ≤ max (A*B) (((n+1 : ℕ)+2 : ℝ)*(max A D*B)) ∧
      ∀ j t (k : Fin (n+1+1)), ((U.val j).val.1 t).val k =
        cirPivotFactorPairing hν hr (j : ℝ) false hψ ((Z[n,j,k,u.val.1]).val.1 t) := by
  intro A D B
  have hn (j : ℤ) (k : Fin (n+1+1)) :=
    (norm_cirEnergyJetCoord_le hν hr hT.le false (n+1) u.val.1 j k).trans
      (le_max_left _ (cirEnergyJetNorm hν hr hT.le true n u.val.2))
  have hb : 0 ≤ B := (norm_nonneg _).trans (hn 0 0)
  exact exists_cirUniformTimeEnergyScalarMomentJet hν hr hT false (n+1) hψS hψ hψx hMatch
    (fun j k => Z[n,j,k,u.val.1]) hb hn
    (cirWeakEnergyJet_localWeakTests hν hr hT.le false (n+1) u.val.1)
    (cirUniformTimeEnergyFamily_pivot_changeCenter hν hr hT.le false (u.val.1.val.val 0))

end DufetelleMath.MathematicalFinance

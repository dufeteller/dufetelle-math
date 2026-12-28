/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.InitialIntervalGraphRestriction
import Foundations.Analysis.ObservedOrbitJetIntertwining
import DufetelleMath.MathematicalFinance.CIRTimeGraphTranslationGroup

/-! Initial interval restriction commutes with the physical price orbit and its finite derivatives. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

namespace DufetelleMath.Analysis

variable {t T : ℝ} (htT : t ≤ T)
local notation "τ[" s "]" => volume.restrict (Ioc 0 s)

private theorem initialIntervalLpRestriction_commutes {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (f : Lp X 2 τ[T]) :
    initialIntervalLpRestriction Y htT (L.compLpL 2 τ[T] f) =
      L.compLpL 2 τ[t] (initialIntervalLpRestriction X htT f) := by
  apply Lp.ext
  have hm : τ[t] ≤ τ[T] := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right htT)
  filter_upwards [initialIntervalLpRestriction_ae htT (L.compLpL 2 τ[T] f),
    ae_mono hm (L.coeFn_compLpL f),
    L.coeFn_compLpL (initialIntervalLpRestriction X htT f),
    initialIntervalLpRestriction_ae htT f] with s hFull h₁ h₂ hShort
  exact hFull.trans (h₁.trans (h₂.trans (congrArg L hShort)).symm)

/-- Restricting time commutes with any pair of bounded spatial maps that preserve the time graph. -/
theorem zeroTraceTimeGraphMap_initialIntervalRestriction {X Y H K : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    (J : X →L[ℝ] H) (J' : Y →L[ℝ] K) (P : X →L[ℝ] Y) (Q : H →L[ℝ] K)
    (h : J'.comp P = Q.comp J) (g : zeroTraceTimeGraph (μ := τ[T]) J 0) :
    zeroTraceInitialIntervalRestriction htT J' (zeroTraceTimeGraphMap J J' 0 P Q h g) =
      zeroTraceTimeGraphMap J J' 0 P Q h (zeroTraceInitialIntervalRestriction htT J g) := by
  apply Subtype.ext
  rw [zeroTraceInitialIntervalRestriction_val,zeroTraceTimeGraphMap_coe,zeroTraceTimeGraphMap_coe,
    zeroTraceInitialIntervalRestriction_val]
  exact Prod.ext (initialIntervalLpRestriction_commutes htT P g.val.1)
    (initialIntervalLpRestriction_commutes htT Q g.val.2)

end DufetelleMath.Analysis

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance initialOrbitGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance initialOrbitGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate t T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool) (htT : t ≤ T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "τ[" s "]" => volume.restrict (Ioc 0 s)
local notation "G[" s "]" => (zeroTraceTimeGraph (μ := τ[s]) J 0 : Type)
local notation "P[" s "]" => cirZeroTracePriceShift (T := s) hν hr j heavy
local notation "R" => zeroTraceInitialIntervalRestriction htT J

/-- The physical CIR price translation commutes with restriction in time. -/
theorem cirZeroTracePriceShift_initialIntervalRestriction (d : ℝ) (g : G[T]) :
    R (P[T] d g) = P[t] d (R g) :=
  zeroTraceTimeGraphMap_initialIntervalRestriction htT J J
    (cirClosedEnergyGraph_priceShift (zero_lt_one.trans hν) hr j d heavy)
    (cirClosedEnergyGraph_priceShiftDual hν hr j d heavy)
    (hilbertPivotMass_comp_cirPriceShift hν hr j d heavy) g

/-- Each strong price derivative of the restricted physical state is the restriction
of the full derivative, with a nonincreasing graph norm. -/
theorem cirZeroTracePriceShift_iteratedDeriv_initialIntervalRestriction (n : ℕ) (g : G[T])
    (h : ContDiff ℝ n (fun d : ℝ => P[T] d g)) :
    ContDiff ℝ n (fun d : ℝ => P[t] d (R g)) ∧ ∀ k ≤ n,
      iteratedDeriv k (fun d : ℝ => P[t] d (R g)) 0 = R (iteratedDeriv k (fun d : ℝ => P[T] d g) 0) ∧
      ‖iteratedDeriv k (fun d : ℝ => P[t] d (R g)) 0‖ ≤ ‖iteratedDeriv k (fun d : ℝ => P[T] d g) 0‖ := by
  let f (d : ℝ) := P[T] d g
  let v (d : ℝ) := P[t] d (R g)
  have he (d : ℝ) : R (f d) = v d := cirZeroTracePriceShift_initialIntervalRestriction hν hr j heavy htT d g
  have hv : ContDiff ℝ n v := (funext he) ▸ ((R).contDiff.comp h)
  refine ⟨hv,fun k hk => ?_⟩
  have hn : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  have hx : R (iteratedDeriv k f 0) = iteratedDeriv k v 0 :=
    observed_iteratedDeriv_eq R (ContinuousLinearMap.id ℝ G[t]) f v (h.of_le hn) (hv.of_le hn) he
  exact ⟨hx.symm,(congrArg norm hx).ge.trans (norm_zeroTraceInitialIntervalRestriction_apply_le htT J _)⟩

end DufetelleMath.MathematicalFinance

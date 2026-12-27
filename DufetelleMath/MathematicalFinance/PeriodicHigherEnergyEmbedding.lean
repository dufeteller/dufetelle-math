/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicSobolevFourierTests
import DufetelleMath.MathematicalFinance.PeriodicEnergyOperator
import Foundations.Analysis.TimeEnergyOperator

/-! Compatibility of the higher parabolic graph with the energy graph. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped InnerProductSpace

namespace DufetelleMath.MathematicalFinance

noncomputable section

local instance higherPathNorm (Lx Ly : ℝ) (s : ℕ) : NormedAddCommGroup
    (periodicSobolevHn Lx Ly (s + 2) →L[ℝ] periodicSobolevHn Lx Ly s) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (periodicSobolevHn Lx Ly (s + 2))
    (periodicSobolevHn Lx Ly s) inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance (RingHom.id ℝ) inferInstance

local instance weakPathNorm (Lx Ly : ℝ) : NormedAddCommGroup
    (periodicSobolevH1 Lx Ly →L[ℝ] periodicSobolevHminusOne Lx Ly) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (periodicSobolevH1 Lx Ly)
    (periodicSobolevH1 Lx Ly →L[ℝ] ℝ) inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance (RingHom.id ℝ) inferInstance

private def h1Value (Lx Ly : ℝ) : periodicSobolevH1 Lx Ly →L[ℝ] PeriodicRectangleL2 Lx Ly :=
  let X := PeriodicRectangleL2 Lx Ly
  (ContinuousLinearMap.fst ℝ X (X × X)).comp (periodicSobolevH1 Lx Ly).subtypeL

/-- A higher Sobolev source defines an energy-dual functional by its
order-zero real `L²` pairing. -/
def periodicSobolevHnToHminusOne (Lx Ly : ℝ) (s : ℕ) :
    periodicSobolevHn Lx Ly s →L[ℝ] periodicSobolevHminusOne Lx Ly :=
  let α₀ : PeriodicDerivativeIndex s := ⟨(0,0), by simp⟩
  let X := PeriodicRectangleL2 Lx Ly
  let E := periodicSobolevH1 Lx Ly
  let value := (ContinuousLinearMap.proj α₀).comp (periodicSobolevHn Lx Ly s).subtypeL
  ((ContinuousLinearMap.compL ℝ E X ℝ).flip (h1Value Lx Ly)).comp ((innerSL ℝ).comp value)

/-- The order-zero value coordinate is exactly the source entering the
energy pairing. -/
theorem periodicSobolevHnToHminusOne_apply {Lx Ly : ℝ} {s : ℕ}
    (u : periodicSobolevHn Lx Ly s) (v : periodicSobolevH1 Lx Ly) :
    let α₀ : PeriodicDerivativeIndex s := ⟨(0,0), by simp⟩
    periodicSobolevHnToHminusOne Lx Ly s u v = ⟪u.val α₀, v.val.1⟫_ℝ := rfl

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem periodicHigherEnergyMass_intertwines (Lx Ly : ℝ) (s : ℕ) :
    (periodicSobolevMass Lx Ly).comp (periodicSobolevHnToH1 Lx Ly (show 1 ≤ s + 2 by omega)) =
      (periodicSobolevHnToHminusOne Lx Ly s).comp
        (periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rfl

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Restricting the two components of a higher parabolic solution gives an
energy solution with the same order-zero initial trace. -/
def periodicHigherEnergyToEnergyGraph (Lx Ly T : ℝ) (s : ℕ) :
    periodicHigherEnergyGraph Lx Ly T s →L[ℝ] periodicEnergyGraph Lx Ly T := by
  let H := periodicSobolevHn Lx Ly (s + 2)
  let E := periodicSobolevHn Lx Ly s
  let K := periodicSobolevH1 Lx Ly
  let F := periodicSobolevHminusOne Lx Ly
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let J := periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)
  let P := periodicSobolevHnToH1 Lx Ly (show 1 ≤ s + 2 by omega)
  let Q := periodicSobolevHnToHminusOne Lx Ly s
  exact @Analysis.zeroTraceTimeGraphMap E
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E)) μ inferInstance inferInstance
    H K F (inferInstanceAs (NormedAddCommGroup H)) (inferInstanceAs (NormedSpace ℝ H))
    (inferInstanceAs (NormedAddCommGroup K)) (inferInstanceAs (NormedSpace ℝ K))
    (inferInstanceAs (NormedAddCommGroup F)) (inferInstanceAs (NormedSpace ℝ F))
    (completeSpace_periodicSobolevHn Lx Ly s) (inferInstanceAs (CompleteSpace (K →L[ℝ] ℝ)))
    J (periodicSobolevMass Lx Ly) 0 P Q (periodicHigherEnergyMass_intertwines Lx Ly s)

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- On a nonnegative time interval a higher field is determined by its
image in the energy graph. Fourier modes recover the value jet and the
zero initial trace recovers the time derivative. -/
theorem periodicHigherEnergyToEnergyGraph_injective {Lx Ly T : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (hT : 0 ≤ T) (s : ℕ) : Function.Injective (periodicHigherEnergyToEnergyGraph Lx Ly T s) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let U := periodicSobolevHn Lx Ly (s + 2)
  let V := periodicSobolevHn Lx Ly s
  let _ : CompleteSpace V := completeSpace_periodicSobolevHn Lx Ly s
  let R := periodicSobolevHnToH1 Lx Ly (show 1 ≤ s + 2 by omega)
  let J := periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)
  let Z := periodicHigherEnergyToEnergyGraph Lx Ly T s
  have hR : Function.Injective R := by
    intro u v huv
    apply periodicSobolevHn_value_injective hx hy (s + 2)
    exact congrArg (fun w : periodicSobolevH1 Lx Ly => w.val.1) huv
  have hz (u : periodicHigherEnergyGraph Lx Ly T s) (hu : Z u = 0) : u = 0 := by
    have eu : R.compLpL 2 μ u.val.1 = 0 := congrArg (fun z : periodicEnergyGraph Lx Ly T => z.val.1) hu
    have ev : u.val.1 = 0 := by
      apply Lp.ext
      have hp := R.coeFn_compLpL u.val.1
      rw [eu] at hp
      filter_upwards [hp, Lp.coeFn_zero (periodicSobolevH1 Lx Ly) 2 μ, Lp.coeFn_zero U 2 μ] with t ht ht₀ ht'
      apply hR
      rw [← ht, ht₀, ht']
      simp only [Pi.zero_apply, map_zero]
    have hp : (J.compLpL 2 μ u.val.1) - Analysis.timePrimitiveLp 0 u.val.2 = 0 := u.prop
    rw [ev, map_zero, zero_sub, neg_eq_zero] at hp
    have ew := Analysis.timePrimitiveLp_eq_zero_imp_eq_zero hT u.val.2 hp
    apply Subtype.ext
    exact Prod.ext ev ew
  intro u v huv
  have hZ : Z u = Z v := huv
  have hsub : Z (u - v) = 0 := (map_sub Z u v).trans (sub_eq_zero.mpr hZ)
  exact sub_eq_zero.mp (hz _ hsub)

/-- The higher parabolic operator on the unit or rectangular cell. -/
def periodicHigherTimeOperatorPath (Lx Ly T : ℝ) (s : ℕ)
    (B : BoundedContinuousFunction ℝ (periodicSobolevHn Lx Ly (s + 2) →L[ℝ] periodicSobolevHn Lx Ly s)) :
    periodicHigherEnergyGraph Lx Ly T s →L[ℝ] Lp (periodicSobolevHn Lx Ly s) 2 (volume.restrict (Ioc 0 T)) :=
  Analysis.timeEnergyOperatorPath (μ := volume.restrict (Ioc 0 T))
    (periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)) 0 B

/-- The time-dependent energy operator with the periodic weak spatial form. -/
def periodicWeakTimeOperatorPath (Lx Ly T : ℝ)
    (A : BoundedContinuousFunction ℝ (periodicSobolevH1 Lx Ly →L[ℝ] periodicSobolevHminusOne Lx Ly)) :
    periodicEnergyGraph Lx Ly T →L[ℝ] Lp (periodicSobolevHminusOne Lx Ly) 2 (volume.restrict (Ioc 0 T)) := by
  let E := periodicSobolevH1 Lx Ly
  let V := periodicSobolevHminusOne Lx Ly
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  exact @Analysis.timeEnergyOperatorPath E V
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
    (inferInstanceAs (NormedAddCommGroup V)) (inferInstanceAs (NormedSpace ℝ V)) μ inferInstance inferInstance
    (periodicSobolevMass Lx Ly) 0 A

/-- The order-zero energy pairing acts pointwise on the Bochner source. -/
def periodicLpHnToHminusOne (Lx Ly T : ℝ) (s : ℕ) :
    Lp (periodicSobolevHn Lx Ly s) 2 (volume.restrict (Ioc 0 T)) →L[ℝ]
      Lp (periodicSobolevHminusOne Lx Ly) 2 (volume.restrict (Ioc 0 T)) := by
  let E := periodicSobolevHn Lx Ly s
  let V := periodicSobolevHminusOne Lx Ly
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  exact @ContinuousLinearMap.compLpL ℝ E V _ 2 μ
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedAddCommGroup V))
    ℝ ℝ inferInstance inferInstance (inferInstanceAs (NormedSpace ℝ E))
    (inferInstanceAs (NormedSpace ℝ V)) (RingHom.id ℝ) inferInstance inferInstance
    (periodicSobolevHnToHminusOne Lx Ly s)

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Spatial compatibility almost everywhere in time intertwines the
higher and weak operators on the zero-trace Bochner graphs. -/
theorem periodicHigherEnergyToEnergyGraph_intertwines {Lx Ly T : ℝ} (s : ℕ)
    (B : BoundedContinuousFunction ℝ (periodicSobolevHn Lx Ly (s + 2) →L[ℝ] periodicSobolevHn Lx Ly s))
    (A : BoundedContinuousFunction ℝ (periodicSobolevH1 Lx Ly →L[ℝ] periodicSobolevHminusOne Lx Ly))
    (hc : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ (v : periodicSobolevHn Lx Ly (s + 2)),
      periodicSobolevHnToHminusOne Lx Ly s (B t v) =
        A t (periodicSobolevHnToH1 Lx Ly (show 1 ≤ s + 2 by omega) v)) :
    (periodicLpHnToHminusOne Lx Ly T s).comp (periodicHigherTimeOperatorPath Lx Ly T s B) =
      (periodicWeakTimeOperatorPath Lx Ly T A).comp (periodicHigherEnergyToEnergyGraph Lx Ly T s) := by
  let H := periodicSobolevHn Lx Ly (s + 2)
  let V := periodicSobolevHn Lx Ly s
  let K := periodicSobolevH1 Lx Ly
  let F := periodicSobolevHminusOne Lx Ly
  exact @Analysis.timeEnergyOperatorPath_comp_graphMap H V
    (inferInstanceAs (NormedAddCommGroup H)) (inferInstanceAs (NormedSpace ℝ H))
    (inferInstanceAs (NormedAddCommGroup V)) (inferInstanceAs (NormedSpace ℝ V))
    (volume.restrict (Ioc 0 T)) inferInstance inferInstance K F
    (inferInstanceAs (NormedAddCommGroup K)) (inferInstanceAs (NormedSpace ℝ K))
    (inferInstanceAs (NormedAddCommGroup F)) (inferInstanceAs (NormedSpace ℝ F))
    (completeSpace_periodicSobolevHn Lx Ly s) (inferInstanceAs (CompleteSpace (K →L[ℝ] ℝ)))
    (periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)) (periodicSobolevMass Lx Ly) 0 B A
    (periodicSobolevHnToH1 Lx Ly (show 1 ≤ s + 2 by omega)) (periodicSobolevHnToHminusOne Lx Ly s)
    (periodicHigherEnergyMass_intertwines Lx Ly s) hc

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A higher parabolic operator compatible with an injective energy
operator is itself injective on the higher zero-trace graph. -/
theorem periodicHigherTimeOperatorPath_injective_of_energy {Lx Ly T : ℝ}
    (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T) (s : ℕ)
    (B : BoundedContinuousFunction ℝ (periodicSobolevHn Lx Ly (s + 2) →L[ℝ] periodicSobolevHn Lx Ly s))
    (A : BoundedContinuousFunction ℝ (periodicSobolevH1 Lx Ly →L[ℝ] periodicSobolevHminusOne Lx Ly))
    (hc : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ (v : periodicSobolevHn Lx Ly (s + 2)),
      periodicSobolevHnToHminusOne Lx Ly s (B t v) =
        A t (periodicSobolevHnToH1 Lx Ly (show 1 ≤ s + 2 by omega) v))
    (hi : Function.Injective (periodicWeakTimeOperatorPath Lx Ly T A)) :
    Function.Injective (periodicHigherTimeOperatorPath Lx Ly T s B) := by
  let Z := periodicHigherEnergyToEnergyGraph Lx Ly T s
  let weak := periodicWeakTimeOperatorPath Lx Ly T A
  let strong := periodicHigherTimeOperatorPath Lx Ly T s B
  let Q := periodicLpHnToHminusOne Lx Ly T s
  have hc' : Q.comp strong = weak.comp Z := periodicHigherEnergyToEnergyGraph_intertwines s B A hc
  intro u v huv
  have equation (w : periodicHigherEnergyGraph Lx Ly T s) : Q (strong w) = weak (Z w) :=
    DFunLike.congr_fun hc' w
  have eq : Q (strong u) = Q (strong v) := congrArg (fun w => Q w) huv
  exact periodicHigherEnergyToEnergyGraph_injective hx hy hT s (hi ((equation u).symm.trans (eq.trans (equation v))))

end
end DufetelleMath.MathematicalFinance

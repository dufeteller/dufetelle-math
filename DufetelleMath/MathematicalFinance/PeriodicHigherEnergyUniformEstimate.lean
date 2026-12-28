/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHigherEnergyDerivative
import Foundations.Analysis.TimeEnergyRegularity

/-! Uniform periodic estimates from the energy graph to every next strong graph. -/

open MeasureTheory Set LSV
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

noncomputable section

local notation "H" => periodicSobolevHn 1 1
private abbrev E := periodicSobolevH1 1 1
private abbrev F := periodicSobolevHminusOne 1 1

local instance uniformWeakDualGroup : NormedAddCommGroup F := inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
local instance uniformWeakDualSpace : NormedSpace ℝ F := inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))

local instance uniformPeriodicFormNorm (s : ℕ) : NormedAddCommGroup (H (s + 2) →L[ℝ] H s) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H (s + 2)) (H s) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

local instance uniformPeriodicEnergyFormNorm : NormedAddCommGroup (E →L[ℝ] F) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ E F inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Uniform energy estimates and weak commutator bounds control the entire
order-zero strong graph along a family of parabolic operators. -/
theorem exists_uniform_periodicHigherEnergyGraph_zero_bound {Par : Type*} {T : ℝ}
    (A : Par → BoundedContinuousFunction ℝ (H 2 →L[ℝ] H 0))
    (B : Par → BoundedContinuousFunction ℝ (E →L[ℝ] F))
    (h₀ : ∀ p, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ v : H 2,
      periodicSobolevHnToHminusOne 1 1 0 (A p t v) =
        B p t (periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide) v))
    (C : Fin 2 → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hcomm : ∀ p i, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ v : H 2,
      ‖B p t (periodicSobolevH2EnergyDerivative i v) - periodicSobolevH0WeakDerivative i (A p t v)‖ ≤
        C i * ‖periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide) v‖)
    {K₀ L₀ : ℝ} (hK₀ : 0 ≤ K₀) (hL₀ : ∀ p, ‖A p‖ ≤ L₀)
    (hlower : ∀ p (u : periodicEnergyGraph 1 1 T), ‖u‖ ≤ K₀ * ‖periodicWeakTimeOperatorPath 1 1 T (B p) u‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p (u : periodicHigherEnergyGraph 1 1 T 0),
      ‖u‖ ≤ K * ‖periodicHigherTimeOperatorPath 1 1 T 0 (A p) u‖ := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let J := periodicSobolevHnRestrict 1 1 (Nat.zero_le 2)
  let J' := periodicSobolevMass 1 1
  let L : Fin 3 → H 2 →L[ℝ] E :=
    ![periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide),
      periodicSobolevH2EnergyDerivative 0, periodicSobolevH2EnergyDerivative 1]
  let Q : Fin 3 → H 0 →L[ℝ] F :=
    ![periodicSobolevHnToHminusOne 1 1 0, periodicSobolevH0WeakDerivative 0, periodicSobolevH0WeakDerivative 1]
  let D : Fin 3 → ℝ := ![0,C 0,C 1]
  have hD (i : Fin 3) : 0 ≤ D i := by
    fin_cases i
    · exact le_rfl
    · exact hC 0
    · exact hC 1
  have hJ (i : Fin 3) : J'.comp (L i) = (Q i).comp J := by
    fin_cases i
    · apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      rfl
    · exact periodicSobolevH2EnergyDerivative_mass 0
    · exact periodicSobolevH2EnergyDerivative_mass 1
  have h (p : Par) (i : Fin 3) : ∀ᵐ t ∂μ, ∀ v : H 2,
      ‖B p t (L i v) - Q i (A p t v)‖ ≤ D i * ‖L 0 v‖ := by
    fin_cases i
    · filter_upwards [h₀ p] with t ht v
      change ‖B p t (L 0 v) - Q 0 (A p t v)‖ ≤ 0 * ‖L 0 v‖
      have e : Q 0 (A p t v) = B p t (L 0 v) := ht v
      have ez : B p t (L 0 v) - B p t (L 0 v) = 0 := sub_self (B p t (L 0 v))
      have en : ‖(0 : F)‖ = 0 := ContinuousLinearMap.opNorm_zero
      rw [e, ez, en, zero_mul]
    · exact hcomm p 0
    · exact hcomm p 1
  have hvalue (u : periodicHigherEnergyGraph 1 1 T 0) :
      ‖u.val.1‖ ≤ ∑ i, ‖(L i).compLpL 2 μ u.val.1‖ := by
    rw [Fin.sum_univ_succ]
    have e : (∑ i : Fin 2, ‖(L i.succ).compLpL 2 μ u.val.1‖) =
        ‖(L 1).compLpL 2 μ u.val.1‖ + ‖(L 2).compLpL 2 μ u.val.1‖ := Fin.sum_univ_two _
    rw [e, ← add_assoc]
    exact norm_periodicHigherEnergyGraph_zero_value_le T u
  exact @Analysis.exists_uniform_timeEnergyGraph_bound_of_lower_graph_estimate (H 2) (H 0) E F
    (inferInstanceAs (NormedAddCommGroup (H 2))) (inferInstanceAs (NormedSpace ℝ (H 2)))
    (inferInstanceAs (NormedAddCommGroup (H 0))) (inferInstanceAs (NormedSpace ℝ (H 0)))
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
    (inferInstanceAs (NormedAddCommGroup F)) (inferInstanceAs (NormedSpace ℝ F))
    (completeSpace_periodicSobolevHn 1 1 0) (inferInstanceAs (CompleteSpace (E →L[ℝ] ℝ)))
    μ inferInstance inferInstance (Fin 3) Par inferInstance 0 J J' 0 A B L Q hJ h₀ D hD h K₀ L₀ hK₀ hL₀ hlower hvalue

set_option maxHeartbeats 3900000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- One step of strong regularity follows from a uniform bound at the
previous order and the two uniform spatial commutator bounds. -/
theorem exists_uniform_periodicHigherEnergyGraph_succ_bound {Par : Type*} {T : ℝ} (s : ℕ)
    (A : Par → BoundedContinuousFunction ℝ (H (s + 3) →L[ℝ] H (s + 1)))
    (B : Par → BoundedContinuousFunction ℝ (H (s + 2) →L[ℝ] H s))
    (h₀ : ∀ p, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ v : H (s + 3),
      periodicSobolevHnRestrict 1 1 (Nat.le_succ s) (A p t v) =
        B p t (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2)) v))
    (C : Fin 2 → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hcomm : ∀ p i, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ v : H (s + 3),
      let D := if i = 0 then periodicSobolevHnDx 1 1 else periodicSobolevHnDy 1 1
      ‖B p t (D (s + 2) v) - D s (A p t v)‖ ≤
        C i * ‖periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2)) v‖)
    {K₀ L₀ : ℝ} (hK₀ : 0 ≤ K₀) (hL₀ : ∀ p, ‖A p‖ ≤ L₀)
    (hlower : ∀ p (u : periodicHigherEnergyGraph 1 1 T s),
      ‖u‖ ≤ K₀ * ‖periodicHigherTimeOperatorPath 1 1 T s (B p) u‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p (u : periodicHigherEnergyGraph 1 1 T (s + 1)),
      ‖u‖ ≤ K * ‖periodicHigherTimeOperatorPath 1 1 T (s + 1) (A p) u‖ := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let J := periodicSobolevHnRestrict 1 1 (Nat.le_add_right (s + 1) 2)
  let J' := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
  let L : Fin 3 → H (s + 3) →L[ℝ] H (s + 2) :=
    ![periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2)),
      periodicSobolevHnDx 1 1 (s + 2), periodicSobolevHnDy 1 1 (s + 2)]
  let Q : Fin 3 → H (s + 1) →L[ℝ] H s :=
    ![periodicSobolevHnRestrict 1 1 (Nat.le_succ s), periodicSobolevHnDx 1 1 s, periodicSobolevHnDy 1 1 s]
  let D : Fin 3 → ℝ := ![0,C 0,C 1]
  have hD (i : Fin 3) : 0 ≤ D i := by
    fin_cases i
    · exact le_rfl
    · exact hC 0
    · exact hC 1
  have hJ (i : Fin 3) : J'.comp (L i) = (Q i).comp J := by
    fin_cases i
    · apply ContinuousLinearMap.ext
      intro u
      apply Subtype.ext
      funext α
      rfl
    · exact (periodicSobolevHnDx_comp_restrict 1 1 (Nat.le_add_right s 2)).symm
    · exact (periodicSobolevHnDy_comp_restrict 1 1 (Nat.le_add_right s 2)).symm
  have h (p : Par) (i : Fin 3) : ∀ᵐ t ∂μ, ∀ v : H (s + 3),
      ‖B p t (L i v) - Q i (A p t v)‖ ≤ D i * ‖L 0 v‖ := by
    fin_cases i
    · filter_upwards [h₀ p] with t ht v
      change ‖B p t (L 0 v) - Q 0 (A p t v)‖ ≤ 0 * ‖L 0 v‖
      have e : Q 0 (A p t v) = B p t (L 0 v) := ht v
      rw [e, sub_self, norm_zero, zero_mul]
    · exact hcomm p 0
    · exact hcomm p 1
  have hvalue (u : periodicHigherEnergyGraph 1 1 T (s + 1)) :
      @norm (Lp (H (s + 3)) 2 μ) Lp.instNorm u.val.1 ≤ ∑ i, ‖(L i).compLpL 2 μ u.val.1‖ := by
    rw [Fin.sum_univ_succ]
    have e : (∑ i : Fin 2, ‖(L i.succ).compLpL 2 μ u.val.1‖) =
        ‖(L 1).compLpL 2 μ u.val.1‖ + ‖(L 2).compLpL 2 μ u.val.1‖ := Fin.sum_univ_two _
    rw [e, ← add_assoc]
    exact norm_periodicSobolevHn_succ_lp_le 1 1 (s + 2) u.val.1
  exact @Analysis.exists_uniform_timeEnergyGraph_bound_of_lower_graph_estimate
    (H (s + 3)) (H (s + 1)) (H (s + 2)) (H s)
    (inferInstanceAs (NormedAddCommGroup (H (s + 3)))) (inferInstanceAs (NormedSpace ℝ (H (s + 3))))
    (inferInstanceAs (NormedAddCommGroup (H (s + 1)))) (inferInstanceAs (NormedSpace ℝ (H (s + 1))))
    (inferInstanceAs (NormedAddCommGroup (H (s + 2)))) (inferInstanceAs (NormedSpace ℝ (H (s + 2))))
    (inferInstanceAs (NormedAddCommGroup (H s))) (inferInstanceAs (NormedSpace ℝ (H s)))
    (completeSpace_periodicSobolevHn 1 1 (s + 1)) (completeSpace_periodicSobolevHn 1 1 s)
    μ inferInstance inferInstance (Fin 3) Par inferInstance 0 J J' 0 A B L Q hJ h₀ D hD h K₀ L₀ hK₀ hL₀ hlower hvalue

end
end DufetelleMath.MathematicalFinance

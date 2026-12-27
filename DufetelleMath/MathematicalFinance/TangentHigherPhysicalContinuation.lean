/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentHigherPhysicalInterpolation
import DufetelleMath.MathematicalFinance.TangentHigherContinuationAnchor
import DufetelleMath.MathematicalFinance.TangentEnergyContinuation

/-! Continuation of the higher physical inverse. -/

open MeasureTheory Set LSV
open scoped NNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

local notation "H" => periodicSobolevHn 1 1
private abbrev Parameter := ↥(Icc (0 : ℝ) 1)
private abbrev Cell := ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem interpolatedHigherPhysical_uniform_bound_from_energy_bound {T : ℝ} (hT : 0 ≤ T)
    (s : ℕ) (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d)
    {C₀ : ℝ≥0}
    (hC₀ : ∀ θ (u : periodicEnergyGraph 1 1 T), ‖u‖ ≤ (C₀ : ℝ) *
      ‖interpolatedTangentParabolicFamily hT d hy (hd.toFirst (by omega)) θ u‖) :
    ∃ C : ℝ≥0, ∀ θ (u : periodicHigherEnergyGraph 1 1 T s),
      ‖u‖ ≤ (C : ℝ) * ‖interpolatedTangentHigherPhysicalOperator hT s d hx hy hd θ u‖ := by
  let I := ↥(Icc 0 T)
  let dθ (p : Parameter × I) := interpolateTangentReference p.1 (d p.2)
  let hxθ (p : Parameter × I) : (dθ p).Lx = 1 := hx p.2
  let hyθ (p : Parameter × I) : (dθ p).Ly = 1 := hy p.2
  have hdθ : TangentHigherPrimitiveContinuity (s + 2) dθ := hd.interpolate
  let hd₁ := hd.toFirst (show 1 ≤ s + 2 by omega)
  have hc : Continuous (fun w : (Parameter × I) × Cell => tangentCurrentCoefficientVector (dθ w.1) w.2.val) :=
    (continuous_tangentCurrentCoefficientVector dθ 1 hyθ hd₁.interpolate).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have weak_eq : tangentParabolicFamily dθ hc hT =
      interpolatedTangentParabolicFamily hT d hy hd₁ := rfl
  have lower (θ : Parameter) (u : periodicEnergyGraph 1 1 T) :
      ‖u‖ ≤ (C₀ : ℝ) * ‖tangentParabolicFamily dθ hc hT θ u‖ := by
    let Dual := periodicSobolevHminusOne 1 1
    let W := Lp Dual 2 (volume.restrict (Ioc 0 T))
    let G := periodicEnergyGraph 1 1 T
    have e : (C₀ : ℝ) * ‖tangentParabolicFamily dθ hc hT θ u‖ =
        (C₀ : ℝ) * ‖interpolatedTangentParabolicFamily hT d hy hd₁ θ u‖ :=
      congrArg (fun L : G →L[ℝ] W => (C₀ : ℝ) * ‖L u‖) (congrFun weak_eq θ)
    exact (hC₀ θ u).trans_eq e.symm
  obtain ⟨K,hK,hest⟩ := exists_uniform_tangentHigherPhysicalParabolic_bound hT s dθ hxθ hyθ hdθ hc
    C₀.coe_nonneg lower
  exact ⟨⟨K,hK⟩, hest⟩

private abbrev θ₀ : Parameter := ⟨0,left_mem_Icc.mpr zero_le_one⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem interpolatedHigherPhysical_zero_isInvertible {T : ℝ} (hT : 0 ≤ T)
    (s : ℕ) (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d)
    (hi₀ : Function.Injective (interpolatedTangentHigherPhysicalOperator hT s d hx hy hd θ₀)) :
    (interpolatedTangentHigherPhysicalOperator hT s d hx hy hd θ₀).IsInvertible := by
  let I := ↥(Icc 0 T)
  let dθ (p : Parameter × I) := interpolateTangentReference p.1 (d p.2)
  let hxθ (p : Parameter × I) : (dθ p).Lx = 1 := hx p.2
  let hyθ (p : Parameter × I) : (dθ p).Ly = 1 := hy p.2
  have hdθ : TangentHigherPrimitiveContinuity (s + 2) dθ := hd.interpolate
  let B₀ := tangentHigherPhysicalTimePath hT s dθ hxθ hyθ hdθ θ₀
  have hi : Function.Injective (periodicHigherTimeOperatorPath 1 1 T s B₀) := hi₀
  change (periodicHigherTimeOperatorPath 1 1 T s B₀).IsInvertible
  apply interpolatedTangentHigherAnchor_isInvertible hT s d hx hy B₀ _ hi
  intro t ht u
  have eB : B₀ t = tangentHigherPhysicalSpatialOperator s (dθ (θ₀,⟨t,ht⟩))
      (hxθ (θ₀,⟨t,ht⟩)) (hyθ (θ₀,⟨t,ht⟩)) := by
    rw [show B₀ t = _ from tangentHigherPhysicalTimePath_apply hT s dθ hxθ hyθ hdθ θ₀ t,
      Analysis.clampTimeInterval_apply_of_mem hT ht]
  rw [eB]
  exact tangentHigherPhysicalSpatialOperator_on_smooth s _ _ _ u

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem higherPhysical_continuation {T : ℝ} (s : ℕ)
    (A : Parameter → periodicHigherEnergyGraph 1 1 T s →L[ℝ]
      Lp (H s) 2 (volume.restrict (Ioc 0 T))) (cA : Continuous A) (C : ℝ≥0)
    (hbound : ∀ θ (u : periodicHigherEnergyGraph 1 1 T s), ‖u‖ ≤ (C : ℝ) * ‖A θ u‖)
    (hstart : Function.Injective (A θ₀) → (A θ₀).IsInvertible) :
    ∀ θ, (A θ).IsInvertible ∧ ‖(A θ).inverse‖ ≤ (C : ℝ) := by
  let G := periodicHigherEnergyGraph 1 1 T s
  let W := Lp (H s) 2 (volume.restrict (Ioc 0 T))
  let _ : CompleteSpace G := completeSpace_periodicHigherEnergyGraph 1 1 T s
  let _ : CompleteSpace (H s) := completeSpace_periodicSobolevHn 1 1 s
  have h₀ : (A θ₀).IsInvertible := hstart (by
    have low : AntilipschitzWith C (A θ₀) := AntilipschitzWith.of_le_mul_dist fun x y => by
      simpa only [dist_eq_norm, map_sub] using hbound θ₀ (x - y)
    exact low.injective)
  intro θ
  have hi : (A θ).IsInvertible := @Analysis.isInvertible_of_uniform_bound ℝ G W Parameter
    inferInstance (inferInstanceAs (NormedAddCommGroup G)) (inferInstanceAs (NormedSpace ℝ G))
    (inferInstanceAs (CompleteSpace G)) (inferInstanceAs (NormedAddCommGroup W)) (inferInstanceAs (NormedSpace ℝ W))
    (inferInstanceAs (CompleteSpace W)) inferInstance inferInstance A cA C hbound θ₀ h₀ θ
  refine ⟨hi, (A θ).inverse.opNorm_le_bound C.coe_nonneg fun f => ?_⟩
  simpa only [hi.self_apply_inverse] using hbound θ ((A θ).inverse f)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 7200000 in
/-- A uniform bound in the energy graph gives invertibility and a uniform
inverse bound at every higher order along the physical interpolation. -/
theorem exists_interpolatedTangentHigherPhysicalOperator_inverse_bound_of_energy_bound {T : ℝ} (hT : 0 ≤ T)
    (s : ℕ) (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d)
    {C₀ : ℝ≥0}
    (hC₀ : ∀ θ (u : periodicEnergyGraph 1 1 T), ‖u‖ ≤ (C₀ : ℝ) *
      ‖interpolatedTangentParabolicFamily hT d hy (hd.toFirst (by omega)) θ u‖) :
    let A := interpolatedTangentHigherPhysicalOperator hT s d hx hy hd
    ∃ C : ℝ≥0, (∀ θ (u : periodicHigherEnergyGraph 1 1 T s), ‖u‖ ≤ (C : ℝ) * ‖A θ u‖) ∧
      ∀ θ, (A θ).IsInvertible ∧ ‖(A θ).inverse‖ ≤ (C : ℝ) := by
  let A := interpolatedTangentHigherPhysicalOperator hT s d hx hy hd
  change ∃ C : ℝ≥0, (∀ θ (u : periodicHigherEnergyGraph 1 1 T s), ‖u‖ ≤ (C : ℝ) * ‖A θ u‖) ∧
    ∀ θ, (A θ).IsInvertible ∧ ‖(A θ).inverse‖ ≤ (C : ℝ)
  let b := interpolatedHigherPhysical_uniform_bound_from_energy_bound hT s d hx hy hd (C₀ := C₀) hC₀
  let cA : Continuous A := continuous_interpolatedTangentHigherPhysicalOperator hT s d hx hy hd
  let anchor : Function.Injective (A θ₀) → (A θ₀).IsInvertible :=
    interpolatedHigherPhysical_zero_isInvertible hT s d hx hy hd
  refine b.imp fun C hbound => ?_
  exact ⟨hbound, higherPhysical_continuation (T := T) s A cA C hbound anchor⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem interpolatedTangentEnergy_uniform_bound {T : ℝ} (hT : 0 ≤ T)
    (d : ↥(Icc 0 T) → TorusLSVData) (hy : ∀ t, (d t).Ly = 1)
    (hd₁ : TangentPrimitiveContinuity d)
    (hweak : ∀ θ : Parameter, (interpolatedTangentParabolicFamily hT d hy hd₁ θ).IsInvertible) :
    ∃ C : ℝ≥0, ∀ θ (u : periodicEnergyGraph 1 1 T), ‖u‖ ≤ (C : ℝ) *
      ‖interpolatedTangentParabolicFamily hT d hy hd₁ θ u‖ := by
  let G₀ := periodicEnergyGraph 1 1 T
  let W₀ := Lp (periodicSobolevHminusOne 1 1) 2 (volume.restrict (Ioc 0 T))
  let B : Parameter → G₀ →L[ℝ] W₀ := interpolatedTangentParabolicFamily hT d hy hd₁
  have cb : Continuous B := continuous_interpolatedTangentParabolicFamily hT d hy hd₁
  have hw (θ : Parameter) : (B θ).IsInvertible := hweak θ
  exact @Analysis.exists_uniform_bound_of_continuous_isInvertible G₀ W₀ Parameter
    (inferInstanceAs (NormedAddCommGroup G₀)) (inferInstanceAs (NormedSpace ℝ G₀))
    (inferInstanceAs (NormedAddCommGroup W₀)) (inferInstanceAs (NormedSpace ℝ W₀))
    inferInstance inferInstance B cb hw

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 7200000 in
/-- Invertibility along the energy path gives the entire higher inverse
with one inverse-norm bound, under the corresponding higher continuity
of the primitive spatial jets. -/
theorem exists_interpolatedTangentHigherPhysicalOperator_inverse_bound_of_energy {T : ℝ} (hT : 0 ≤ T)
    (s : ℕ) (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d)
    (hweak : ∀ (θ : Parameter), (interpolatedTangentParabolicFamily hT d hy (hd.toFirst (by omega)) θ).IsInvertible) :
    let A := interpolatedTangentHigherPhysicalOperator hT s d hx hy hd
    ∃ C : ℝ≥0, (∀ θ (u : periodicHigherEnergyGraph 1 1 T s), ‖u‖ ≤ (C : ℝ) * ‖A θ u‖) ∧
      ∀ θ, (A θ).IsInvertible ∧ ‖(A θ).inverse‖ ≤ (C : ℝ) := by
  let hd₁ : TangentPrimitiveContinuity d := hd.toFirst (show 1 ≤ s + 2 by omega)
  let b := interpolatedTangentEnergy_uniform_bound (T := T) hT d hy hd₁ hweak
  exact b.elim fun C₀ hC₀ =>
    exists_interpolatedTangentHigherPhysicalOperator_inverse_bound_of_energy_bound
      (T := T) hT s d hx hy hd (C₀ := C₀) hC₀

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2500000 in
/-- The higher inverse under the physical primitive hypotheses of the
energy continuation and the corresponding higher spatial regularity. -/
theorem exists_interpolatedTangentHigherPhysicalOperator_inverse_bound_of_primitive_derivatives {T : ℝ}
    (hT : 0 ≤ T) (s : ℕ) (d : ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d) {ρmax : ℝ}
    (hρmax : ρmax < 1) (hρ : ∀ t z, |(d t).rho z| ≤ ρmax)
    (q qdot : ℝ → ℝ → ℝ) (p pdot : ℝ → ℝ × ℝ → ℝ)
    (eq : ∀ t : ↥(Icc 0 T), ∀ x, q t.val x = (d t).q x)
    (ep : ∀ t : ↥(Icc 0 T), ∀ z, p t.val z = (d t).p z)
    {q₀ p₀ Bq Bp : ℝ} (hq₀ : 0 < q₀) (hp₀ : 0 < p₀)
    (qlow : ∀ t ∈ Icc 0 T, ∀ x, q₀ ≤ q t x) (plow : ∀ t ∈ Icc 0 T, ∀ z, p₀ ≤ p t z)
    (hq : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun s => q s x) (qdot t x) t ∧ |qdot t x| ≤ Bq)
    (hp : ∀ t ∈ Icc 0 T, ∀ z, HasDerivAt (fun s => p s z) (pdot t z) t ∧ |pdot t z| ≤ Bp) :
    let A := interpolatedTangentHigherPhysicalOperator hT s d hx hy hd
    ∃ C : ℝ≥0, (∀ θ (u : periodicHigherEnergyGraph 1 1 T s), ‖u‖ ≤ (C : ℝ) * ‖A θ u‖) ∧
      ∀ θ, (A θ).IsInvertible ∧ ‖(A θ).inverse‖ ≤ (C : ℝ) :=
  exists_interpolatedTangentHigherPhysicalOperator_inverse_bound_of_energy hT s d hx hy hd
    (fun θ => interpolatedTangentParabolicFamily_isInvertible_of_primitive_derivatives hT d hx hy
      (hd.toFirst (by omega)) hρmax hρ q qdot p pdot eq ep hq₀ hp₀ qlow plow hq hp θ)


end
end DufetelleMath.MathematicalFinance

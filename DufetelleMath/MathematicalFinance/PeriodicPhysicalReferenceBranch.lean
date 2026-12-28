/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicContinuousReferenceSource
import DufetelleMath.MathematicalFinance.PeriodicPhysicalAdmissibility
import DufetelleMath.MathematicalFinance.PeriodicRecalibrationBranch
import DufetelleMath.MathematicalFinance.TangentHigherConditionalEndpoint

/-! The analytic branch and radius obtained from the smooth physical reference. -/

open MeasureTheory Set LSV
open scoped Ring

namespace DufetelleMath.MathematicalFinance

private abbrev Time (T : ℝ) := ↥(Icc 0 T)
private abbrev Parameter := ↥(Icc (0 : ℝ) 1)
private abbrev endpoint : Parameter := ⟨1, right_mem_Icc.mpr zero_le_one⟩

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private theorem norm_comp_inverse_le_of_bound
    {G X Y : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (E : G →L[ℝ] X) (L : G →L[ℝ] Y) (C : NNReal) (hC : ‖L.inverse‖ ≤ (C : ℝ)) (f : Y) :
    ‖E (L.inverse f)‖ ≤ (‖E‖ * (C : ℝ) + 1) * ‖f‖ := by
  calc
    _ ≤ ‖E‖ * ‖L.inverse f‖ := E.le_opNorm _
    _ ≤ ‖E‖ * ((C : ℝ) * ‖f‖) := mul_le_mul_of_nonneg_left (L.inverse.le_of_opNorm_le hC f) (norm_nonneg E)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by simp) (norm_nonneg f)

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 140000 in
private theorem exists_periodic_graph_inverse_bound
    (L : periodicHigherEnergyGraph 1 1 T s →L[ℝ]
      Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T)))
    (C : NNReal) (hC : ‖L.inverse‖ ≤ (C : ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ f, periodicHigherRenormalizedGraphNorm hT s (L.inverse f) ≤ B * ‖f‖ := by
  let e := periodicRenormalizedHigherEnergyGraphEquiv hT s
  let B := ‖e.symm.toContinuousLinearMap‖ * (C : ℝ) + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  have he (f : periodicHigherEnergyGraph 1 1 T s) :
      e.symm f = periodicRenormalizedOfOriginal hT s f := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (periodicRenormalizedToOriginal_ofOriginal hT s f).symm
  have hb (f : Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))) :
      periodicHigherRenormalizedGraphNorm hT s (L.inverse f) ≤ B * ‖f‖ := by
    rw [← periodicRenormalizedOfOriginal_norm, ← he]
    let G := periodicHigherEnergyGraph 1 1 T s
    let X := periodicRenormalizedHigherEnergyGraph hT s
    let Y := Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))
    exact @norm_comp_inverse_le_of_bound G X Y
      (inferInstance : NormedAddCommGroup G) (inferInstance : NormedSpace ℝ G)
      (inferInstance : NormedAddCommGroup X) (inferInstance : NormedSpace ℝ X)
      (inferInstance : NormedAddCommGroup Y) (inferInstance : NormedSpace ℝ Y)
      e.symm.toContinuousLinearMap L C hC f
  exact ⟨B,hB,hb⟩

/-- Bounds on the four normalized quotient increments throughout a radius. -/
structure PeriodicPhysicalSourceRadius
    (a v p : PeriodicSobolevTimeAlgebra hT s) (R : ℝ) : Prop where
  le_one : R ≤ 1
  local_variance : R * ‖a⁻¹ʳ‖ ≤ 1/2
  factor_variance : R * ‖v⁻¹ʳ‖ ≤ 1/2
  density_average : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2
  weighted_average : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2

set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The state residual has an inverse bounded in the renormalized graph. -/
structure PeriodicPhysicalResidualInverseBound
    (a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s) (B : ℝ) : Prop where
  invertible : (fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0).IsInvertible
  norm_le : ‖(fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0).inverse‖ ≤ B

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
/-- A smooth physical reference supplies one common radius, an inverse
bound for the state equation, and a continuous Bochner source representative. -/
theorem exists_periodicPhysicalReference_sourceSetup
    (d : Time T → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+2) d)
    {ρmax : ℝ} (hρmax : ρmax < 1) (hρ : ∀ t z, |(d t).rho z| ≤ ρmax)
    (π πdot : ℝ → ℝ × ℝ → ℝ)
    (hπ : ∀ (t : Time T) z, π t.val z = (d t).p z / (d t).q z.1)
    {π₀ Bπ : ℝ} (hπ₀ : 0 < π₀) (hlow : ∀ t ∈ Icc 0 T, ∀ z, π₀ ≤ π t z)
    (hπt : ∀ t ∈ Icc 0 T, ∀ z, HasDerivAt (fun r => π r z) (πdot t z) t ∧ |πdot t z| ≤ Bπ) :
    ∃ a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s,
      (∀ tx : Time T × PeriodicUnitCell,
        let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
        let g := d tx.1
        let z := tx.2.val
        ev a = g.a z.1 ∧ ev v = g.V z ∧ ev p = g.p z ∧ ev ρ = g.rho z ∧
          ev η = g.eta z.2 ∧ ev b = g.b z.2) ∧
      IsUnit a ∧ IsUnit v ∧ IsUnit (periodicPriceFibreAverage p) ∧
        IsUnit (periodicPriceFibreAverage (v*p)) ∧
        sqrtc^2 = periodicPhysicalPriceCoefficient a v p ∧
        (∀ tx : Time T × PeriodicUnitCell, 0 < PeriodicSobolevTimeAlgebra.evalAlgHom tx sqrtc) ∧
      ∃ (m R B : ℝ), 0 < m ∧ 0 < R ∧ 0 < B ∧ R ≤ m/2 ∧ PeriodicPhysicalSourceRadius a v p R ∧
        (∀ tx : Time T × PeriodicUnitCell,
          let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
          m ≤ ev p ∧ m ≤ ev a ∧ m ≤ ev v ∧ m ≤ ev η ∧ |ev ρ| ≤ 1 - m) ∧
        PeriodicPhysicalResidualInverseBound a v p ρ η b sqrtc B ∧
        ∃ g : C(Time T, periodicSobolevHn 1 1 s),
          periodicSourceOnContinuousData a v p ρ η b sqrtc 0 =ᵐ[volume.restrict (Ioc 0 T)]
            fun t => g (Analysis.clampTimeInterval hT t) := by
  let dθ (q : Parameter × Time T) := interpolateTangentReference q.1 (d q.2)
  obtain ⟨a,v,p,ρ,η,b,sqrtc,hfields,ua,uv,uq,uA,hs,hspos,hcoeff,hJ⟩ :=
    exists_periodicParabolicResidual_state_eq_physical_with_coefficients (hT := hT) (s := s)
      dθ (fun q => hx q.2) (fun q => hy q.2) hd.interpolate endpoint
  have hfields' (tx : Time T × PeriodicUnitCell) :
      let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
      let g := d tx.1
      let z := tx.2.val
      ev a = g.a z.1 ∧ ev v = g.V z ∧ ev p = g.p z ∧ ev ρ = g.rho z ∧
        ev η = g.eta z.2 ∧ ev b = g.b z.2 := by
    simpa only [dθ, endpoint, interpolateTangentReference_one] using hfields tx
  obtain ⟨m,hm,hmarg⟩ := exists_periodicPhysicalReference_margin p a v ρ η
    (fun tx => (hfields' tx).2.2.1.symm ▸ (d tx.1).pp tx.2.val)
    (fun tx => (hfields' tx).1.symm ▸ (d tx.1).pa tx.2.val.1)
    (fun tx => (hfields' tx).2.1.symm ▸ (d tx.1).pV tx.2.val)
    (fun tx => (hfields' tx).2.2.2.2.1.symm ▸ (d tx.1).peta tx.2.val.2)
    (fun tx => (hfields' tx).2.2.2.1.symm ▸ (hρ tx.1 tx.2.val).trans_lt hρmax)
  obtain ⟨R,hR₀,hRm,hR,ha,hv,hq,hA⟩ := exists_periodicPhysicalSourceRadius a v p (half_pos hm)
  let L := interpolatedTangentHigherPhysicalOperator hT s d hx hy hd endpoint
  obtain ⟨hL,C,hC,_⟩ := exists_interpolatedTangentHigherPhysicalOperator_endpoint_inverse_bound
    hT s d hx hy hd hρmax hρ π πdot hπ hπ₀ hlow hπt
  obtain ⟨B,hB,hb⟩ := exists_periodic_graph_inverse_bound (hT := hT) L C hC
  let J := fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0
  have hJ' : J = L.comp (periodicRenormalizedToOriginal hT s) := by
    simpa only [J, L, dθ, interpolatedTangentHigherPhysicalOperator] using hJ
  have hL' : L.IsInvertible := hL
  have hInvPair : J.IsInvertible ∧ ‖J.inverse‖ ≤ B := by
    exact periodicParabolicStateResidual_inverse_bound (hT := hT) (s := s)
      a v p ρ η b sqrtc L hL' hJ' hB.le hb
  obtain ⟨hI,hInv⟩ := hInvPair
  have hcoeff' (i : Fin 6) (tx : Time T × PeriodicUnitCell) :
      let w := (![periodicPhysicalPriceCoefficient a v p, p,
        v * (periodicPriceFibreAverage (v*p))⁻¹ʳ - (periodicPriceFibreAverage p)⁻¹ʳ,
        ρ * η * sqrtc, η^2, b] : Fin 6 → PeriodicSobolevTimeAlgebra hT s) i
      PeriodicSobolevTimeAlgebra.evalAlgHom tx w =
        (tangentHigherSmoothCoefficients (d tx.1) (hx tx.1) (hy tx.1) i).val tx.2.val := by
    simpa only [dθ, endpoint, interpolateTangentReference_one] using hcoeff i tx
  obtain ⟨g,hg⟩ := exists_periodicPhysicalSource_continuous_reference d hx hy hd a v p ρ η b sqrtc hcoeff'
  refine ⟨a,v,p,ρ,η,b,sqrtc,hfields',ua,uv,uq,uA,hs,hspos,m,R,B,hm,hR₀,hB,hRm,⟨hR,ha,hv,hq,hA⟩,
    hmarg,⟨hI,hInv⟩,g,?_⟩
  simpa only [periodicSourceOnContinuousData, periodicSourceOnSumIncrements, Function.comp_apply, map_zero] using hg

set_option maxHeartbeats 9700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The physical endpoint estimate supplies an inverse bound for the analytic
branch of a smooth periodic reference, with a radius below its half-margin. -/
theorem exists_analytic_periodicPhysicalReferenceBranch
    (d : Time T → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+2) d)
    {ρmax : ℝ} (hρmax : ρmax < 1) (hρ : ∀ t z, |(d t).rho z| ≤ ρmax)
    (π πdot : ℝ → ℝ × ℝ → ℝ)
    (hπ : ∀ (t : Time T) z, π t.val z = (d t).p z / (d t).q z.1)
    {π₀ Bπ : ℝ} (hπ₀ : 0 < π₀) (hlow : ∀ t ∈ Icc 0 T, ∀ z, π₀ ≤ π t z)
    (hπt : ∀ t ∈ Icc 0 T, ∀ z, HasDerivAt (fun r => π r z) (πdot t z) t ∧ |πdot t z| ≤ Bπ) :
    ∃ a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s,
      (∀ tx : Time T × PeriodicUnitCell,
        let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
        let g := d tx.1
        let z := tx.2.val
        ev a = g.a z.1 ∧ ev v = g.V z ∧ ev p = g.p z ∧ ev ρ = g.rho z ∧
          ev η = g.eta z.2 ∧ ev b = g.b z.2) ∧
      IsUnit a ∧ IsUnit v ∧ IsUnit (periodicPriceFibreAverage p) ∧
        IsUnit (periodicPriceFibreAverage (v*p)) ∧
        sqrtc^2 = periodicPhysicalPriceCoefficient a v p ∧
        (∀ tx : Time T × PeriodicUnitCell, 0 < PeriodicSobolevTimeAlgebra.evalAlgHom tx sqrtc) ∧
      ∃ (m R B : ℝ), 0 < m ∧ 0 < R ∧ 0 < B ∧ R ≤ m/2 ∧ PeriodicPhysicalSourceRadius a v p R ∧
        (∀ tx : Time T × PeriodicUnitCell,
          let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
          m ≤ ev p ∧ m ≤ ev a ∧ m ≤ ev v ∧ m ≤ ev η ∧ |ev ρ| ≤ 1 - m) ∧
        let M := periodicNonlinearSourceReferenceBound p ρ η b (periodicPhysicalPriceCoefficient a v p) sqrtc
        let H (j : ℕ) := (2*j/R)^j * M
        Analysis.HasAnalyticSourceBranch (periodicRenormalizedRate hT s)
          (periodicSourceOnContinuousData a v p ρ η b sqrtc) R B (H 1) (H 2) (H 3) := by
  obtain ⟨a,v,p,ρ,η,b,sqrtc,hfields,ua,uv,uq,uA,hs,hspos,m,R,B,hm,hR₀,hB,hRm,hRad,hmarg,hInv,_⟩ :=
    exists_periodicPhysicalReference_sourceSetup (hT := hT) (s := s) d hx hy hd hρmax hρ π πdot hπ hπ₀ hlow hπt
  have hbranch := exists_analytic_periodicRecalibrationBranch a v p ρ η b sqrtc hR₀ hRad.le_one hB
    hRad.local_variance hRad.factor_variance hRad.density_average hRad.weighted_average hInv.invertible hInv.norm_le
  exact ⟨a,v,p,ρ,η,b,sqrtc,hfields,ua,uv,uq,uA,hs,hspos,m,R,B,hm,hR₀,hB,hRm,hRad,hmarg,hbranch⟩

end DufetelleMath.MathematicalFinance

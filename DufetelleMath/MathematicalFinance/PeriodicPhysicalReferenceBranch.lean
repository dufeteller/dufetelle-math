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
  let dθ (q : Parameter × Time T) := interpolateTangentReference q.1 (d q.2)
  obtain ⟨a,v,p,ρ,η,b,sqrtc,hfields,ua,uv,uq,uA,hs,hspos,hJ⟩ :=
    exists_periodicParabolicResidual_state_eq_physical (hT := hT) (s := s)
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
  have ⟨hI,hInv⟩ := periodicParabolicStateResidual_inverse_bound a v p ρ η b sqrtc L hL hJ hB.le hb
  have hbranch := exists_analytic_periodicRecalibrationBranch a v p ρ η b sqrtc hR₀ hR hB ha hv hq hA hI hInv
  exact ⟨a,v,p,ρ,η,b,sqrtc,hfields',ua,uv,uq,uA,hs,hspos,m,R,B,hm,hR₀,hB,hRm,⟨hR,ha,hv,hq,hA⟩,
    hmarg,hbranch⟩

end DufetelleMath.MathematicalFinance

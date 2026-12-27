/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ActualFullEntropySources
import LSV.StrongExistence.FullConditionalEntropy

/-! Identification of the strong source fields with the sources of the
actual solved implicit Fourier steps. -/

open MeasureTheory Set

noncomputable section

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- On a genuine time cell both signed sources are exactly those in
the entropy identity (15.36). -/
theorem finiteFullEntropySources_on_cell (hg : g.SmoothFactorTimeProfile) (n : ℕ)
    (i : Fin (n+1)) (t : ℝ) (ht : t ∈ gridTimeCell (g.tau (n+1)) i) (z : ℝ × ℝ) :
    let d := (S.trajectory n).D i.succ
    S.finiteEntropyPriceSource n (t,z) = Real.sqrt (d.p z)*d.conditionalPriceSource z ∧
      S.finiteEntropyFactorSource n (t,z) = Real.sqrt (d.p z)*d.driftRem z.2 ∧
        g.sampledField (n+1) g.timeRho (t,z) = d.rho z := by
  intro d
  let s := S.trajectory n
  let A := (g.averagedCoeff (n+1) (Nat.succ_pos n) i).a
  let J := g.time (n+1) i.succ
  have ha : d.a = A := by dsimp [d,A]; rw [s.candidate_eq i]; rfl
  have hv : d.V = (g.coeff J).V := by dsimp [d,J]; rw [s.candidate_eq i]; rfl
  have hr : d.rho = (g.coeff J).rho := by dsimp [d,J]; rw [s.candidate_eq i]; rfl
  have hη : d.eta = (g.coeff J).eta := by dsimp [d,J]; rw [s.candidate_eq i]; rfl
  have hb : d.b = (g.coeff J).b := by dsimp [d,J]; rw [s.candidate_eq i]; rfl
  have hq : d.q = (fun x => g.q (J,x)) := s.profile i.succ |>.2.2
  have hs : d.S z.1 = g.endpointScore (n+1) i z.1 := by
    unfold TorusLSVData.S ClassicalPeriodicScalarCurve.endpointScore
    rw [hq]
    exact congrArg (· / g.q (J,z.1)) (g.q_slice_derivative J z.1).deriv
  have hτ := g.tau_positive _ (Nat.succ_pos n)
  have hk : g.sampledField (n+1) g.timeK (t,z) = d.k z := by
    rw [ClassicalPeriodicScalarCurve.sampledField,finiteCellStep_on_cell _ hτ _ i t ht]
    simp only [TorusLSVData.k,ClassicalPeriodicScalarCurve.timeK,hr,hη,hv,J]
  have hℓ : g.sampledField (n+1) g.timeLogX (t,z) = d.ellX z := by
    rw [ClassicalPeriodicScalarCurve.sampledField,finiteCellStep_on_cell _ hτ _ i t ht]
    simp only [TorusLSVData.ellX,ClassicalPeriodicScalarCurve.timeLogX,hv,J]
  have hD : g.sampledField (n+1) (fun w => g.timeDriftRem (w.1,w.2.2)) (t,z) = d.driftRem z.2 := by
    rw [ClassicalPeriodicScalarCurve.sampledField,finiteCellStep_on_cell _ hτ _ i t ht]
    simp only [TorusLSVData.driftRem,ClassicalPeriodicScalarCurve.timeDriftRem,hη,hb,J]
  have hρ : g.sampledField (n+1) g.timeRho (t,z) = d.rho z := by
    rw [ClassicalPeriodicScalarCurve.sampledField,finiteCellStep_on_cell _ hτ _ i t ht]
    exact congrFun hr.symm z
  have hp : S.density n (t,z) = d.p z := congrFun (s.gridDensity_on_cell i t ht) z
  have hF : S.centeredPriceDensity n (t,z) = d.calibratedDensity z :=
    (S.centeredPrice_fields_on_cell hg n i t ht z).1
  have hn : S.covarianceMeanField n (t,z.1) = d.n z.1 :=
    finiteCellStep_on_cell _ hτ _ i t ht
  have hM : S.sourceMoment n g.timeV (t,z.1) = d.M z.1 :=
    S.sourceMoment_variance_on_cell n i (t,z.1) ht
  have hV : g.sampledField (n+1) (fun w => Real.sqrt ((g.timeV w)⁻¹)) (t,z) =
      Real.sqrt ((d.V z)⁻¹) := by
    rw [ClassicalPeriodicScalarCurve.sampledField,finiteCellStep_on_cell _ hτ _ i t ht,hv]
    rfl
  have hP : entropyAveragedPriceRoot g n (t,z) = Real.sqrt (d.a z.1) := by
    unfold entropyAveragedPriceRoot ClassicalPeriodicScalarCurve.associatedAveragedPrice
    rw [finiteCellStep_on_cell _ hτ _ i t ht,ha]
  have hscalar : g.entropySignedScalarMultiplier n (t,z.1) = d.coeff z.1/Real.sqrt (d.a z.1) := by
    rw [g.entropySignedScalarMultiplier_on_cell n i (t,z.1) ht]
    unfold TorusLSVData.coeff
    rw [ha,hs]
  have hroot : S.finiteEntropyCalibratedRoot n (t,z) =
      Real.sqrt (d.p z)*Real.sqrt (d.aw z) := by
    rw [finiteEntropyCalibratedRoot,hP,hF]
    unfold TorusLSVData.aw TorusLSVData.calibratedDensity
    rw [Real.sqrt_mul (d.w_pos z).le,Real.sqrt_mul (d.pa z.1).le]
    ring
  have hrec : S.finiteEntropyReciprocalRoot n (t,z)-Real.sqrt (S.centeredPriceDensity n (t,z)) =
      Real.sqrt (d.p z)*Real.sqrt (d.w z)*((d.w z)⁻¹-1) := by
    rw [finiteEntropyReciprocalRoot,hV,hM,hp,hF]
    unfold TorusLSVData.calibratedDensity
    have hc : (d.V z)⁻¹*d.M z.1 = (d.w z)⁻¹ := by
      unfold TorusLSVData.w
      rw [inv_div,div_eq_mul_inv,mul_comm]
    rw [← mul_assoc,← Real.sqrt_mul (inv_nonneg.mpr (d.pV z).le),hc,Real.sqrt_inv,
      Real.sqrt_mul (d.w_pos z).le]
    field_simp [Real.sqrt_ne_zero'.mpr (d.w_pos z),(d.w_pos z).ne']
    simp only [Real.sq_sqrt (d.w_pos z).le]
    ring
  constructor
  · rw [finiteEntropyPriceSource,hk,hp,finiteEntropyCovarianceSource,hℓ,hn,hroot,
      finiteEntropyReciprocalSource,hscalar,hrec]
    unfold TorusLSVData.conditionalPriceSource
    have h := Real.sq_sqrt (d.pa z.1).le
    rw [show (d.coeff z.1/Real.sqrt (d.a z.1))*
      (Real.sqrt (d.p z)*Real.sqrt (d.w z)*((d.w z)⁻¹-1)) =
      Real.sqrt (d.p z)*Real.sqrt (d.aw z)*(d.coeff z.1/d.a z.1)*((d.w z)⁻¹-1) by
        unfold TorusLSVData.aw
        rw [Real.sqrt_mul (d.pa z.1).le]
        field_simp [Real.sqrt_ne_zero'.mpr (d.pa z.1),(d.pa z.1).ne']
        rw [h]
        ring]
    ring
  · exact ⟨by rw [finiteEntropyFactorSource,hD,hp,mul_comm],hρ⟩

end LSV.ClassicalSelectedFiniteDensitySequence

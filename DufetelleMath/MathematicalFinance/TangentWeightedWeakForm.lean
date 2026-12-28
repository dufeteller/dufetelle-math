/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentEnergyEstimate
import DufetelleMath.MathematicalFinance.TangentCoefficientOperators
import DufetelleMath.MathematicalFinance.TangentCoefficientContinuity
import DufetelleMath.MathematicalFinance.PeriodicSobolevWeight
import DufetelleMath.MathematicalFinance.PeriodicFibreProjection
import Foundations.Analysis.TimeEnergyAveraging
import Foundations.Analysis.TimeEnergyOperator

/-! The spatial weighted coercivity inequality on the periodic Sobolev graph. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff InnerProductSpace NNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev H := periodicSobolevH1 1 1
private abbrev Dual := H →L[ℝ] ℝ
private abbrev C := Fin 9 → BoundedContinuousFunction (ℝ × ℝ) ℝ
private abbrev ν := (cellMeasure 1).prod (cellMeasure 1)
private abbrev R := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

set_option maxHeartbeats 1500000 in
/-- The spatial part of the weighted balance, recovered by testing the
smooth estimate at a single time with time derivative equal to the spatial
generator. At that time the residual is zero. -/
theorem tangent_weighted_spatial_energy_on_smooth (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (c : C) (hc : ∀ i z, z ∈ R → c i z = tangentCurrentCoefficientVector d z i)
    (u : smoothPeriodicFunctions 1 1) (hu : marginal 1 u.val = 0)
    (weight : smoothPeriodicFunctions 1 1) (hWeight : weight.val = tangentInverseFibreDensity d)
    (ρmax a₀ m₀ η₀ P M B W : ℝ) (hρmax : ρmax < 1)
    (hρ : ∀ z, |d.rho z| ≤ ρmax) (ha₀ : 0 < a₀) (hm₀ : 0 < m₀)
    (hη₀ : 0 < η₀) (hP : 0 < P) (hW₀ : 0 ≤ W)
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ d.a x)
    (hη : ∀ y ∈ Icc (0 : ℝ) 1, η₀ ≤ d.eta y)
    (hm : ∀ z ∈ R, m₀ ≤ d.w z)
    (hπ : ∀ z ∈ R, d.p z / d.q z.1 ≤ P)
    (hM : ∀ z ∈ R, |partialY (tangentMixedMultiplier d) z| ≤ M)
    (hcoeff : TangentCurrentCoefficientBound d B)
    (hW : ∀ᵐ z ∂rectangleMeasure 1 1, |tangentInverseFibreDensity d z| ≤ W)
    (hWx : ∀ᵐ z ∂rectangleMeasure 1 1, |partialX (tangentInverseFibreDensity d) z| ≤ W)
    (hWy : ∀ᵐ z ∂rectangleMeasure 1 1, |partialY (tangentInverseFibreDensity d) z| ≤ W) :
    let j := smoothPeriodicSobolevLinearJet 1 1 u
    let w := weight.val
    let sw := weight.prop.1
    let pw := weight.prop.2
    let α := 1 - ρmax
    let γ := min (α * a₀ / 4 * (m₀ / (P * m₀⁻¹))) (α / 2 * (η₀^2 / P))
    let C₀ := m₀⁻¹ * M^2 / (α * a₀)
    let K := Real.sqrt (3 * (B^2 + B^2 * B^2 + B^2 * B^2)) +
      Real.sqrt (3 * (B^2 + B^2 * B^2)) + B
    let C₁ := 4 * W * K
    let C₂ := 2 * W
    0 < γ ∧
      γ * (‖j.val.2.1‖^2 + ‖j.val.2.2‖^2) ≤
        2 * tangentSpatialOperatorFromCoefficients c j
          (smoothPeriodicSobolevTest (fun z => w z * u.val z) (sw.mul u.prop.1) (pw.mul u.prop.2)) +
        (2 * C₀ + 2 * C₁ + 2 * C₁^2 / γ + C₂) * ‖j.val.1‖^2 := by
  intro j w sw pw α γ C₀ K C₁ C₂
  have huPeriod : PeriodicXY u.val d.Lx d.Ly := by
    rw [hx, hy]
    exact u.prop.2
  have reg := tangent_torus_current_regularity d u.val u.prop.1 huPeriod
  let L (z : ℝ × ℝ) := partialX (tangentPriceCurrent d u.val) z +
    partialY (tangentFactorCurrent d u.val) z
  have smL : ContDiff ℝ ∞ L :=
    (smooth_partialX _ reg.2.2.1.1).add (smooth_partialY _ reg.2.2.2.1)
  let v (tz : ℝ × (ℝ × ℝ)) := u.val tz.2 + tz.1 * L tz.2
  let g (tz : ℝ × (ℝ × ℝ)) := w tz.2
  let dv (tz : ℝ × (ℝ × ℝ)) := L tz.2
  have cv : Continuous v := (u.prop.1.continuous.comp continuous_snd).add
    (continuous_fst.mul (smL.continuous.comp continuous_snd))
  have cg : Continuous g := sw.continuous.comp continuous_snd
  have cdv : Continuous dv := smL.continuous.comp continuous_snd
  have e0 : (fun z => v (0,z)) = u.val := by funext z; simp [v]
  have hv (s : ℝ) (z : ℝ × ℝ) : HasDerivAt (fun t => v (t,z)) (dv (s,z)) s := by
    simpa [v, dv] using ((hasDerivAt_id s).mul_const (L z)).const_add (u.val z)
  have hg (s : ℝ) (z : ℝ × ℝ) : HasDerivAt (fun t => g (t,z)) (0 : ℝ) s :=
    hasDerivAt_const s (w z)
  have weak : HasTangentSpatialResidual d (fun z => v (0,z)) (fun z => dv (0,z)) 0 := by
    rw [e0]
    intro ψ sψ pψ
    simp [dv, L]
  have est := hasDerivAt_tangent_energy_estimate d hx hy v g dv (fun _ => 0)
    (l := -1) (r := 1) (t := 0) (by norm_num) (by norm_num) cv.continuousOn cg.continuousOn
    cdv.continuousOn continuousOn_const (fun s _ z _ => hv s z) (fun s _ z _ => hg s z)
    hWeight (by simpa only [e0] using u.prop.1) (by simpa only [e0] using u.prop.2)
    (by simpa only [e0] using hu)
    ρmax a₀ m₀ η₀ P M B W 0 hρmax hρ ha₀ hm₀ hη₀ hP hW₀ ha hη hm hπ hM hcoeff hW hWx hWy
    (by simp) 0 weak
  obtain ⟨hγ, e, he, hbound⟩ := est
  refine ⟨hγ, ?_⟩
  let test := smoothPeriodicSobolevTest (fun z => w z * u.val z) (sw.mul u.prop.1) (pw.mul u.prop.2)
  have eval := tangentSpatialOperatorFromCoefficients_on_smooth c d hx hy hc u.val _ u.prop.1
    (sw.mul u.prop.1) u.prop.2 (pw.mul u.prop.2)
  change tangentSpatialOperatorFromCoefficients c j test =
    -(∫ z, (w z * u.val z) * L z ∂rectangleMeasure 1 1) at eval
  have rect : rectangleMeasure 1 1 = (volume : Measure (ℝ × ℝ)).restrict R := by
    simp only [rectangleMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod, R]
  have : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict R) := by
    rw [← rect]
    infer_instance
  have de := hasDerivAt_weighted_tangent_energy (volume : Measure (ℝ × ℝ)) (R := R)
    (isCompact_Icc.prod isCompact_Icc) (measurableSet_Icc.prod measurableSet_Icc)
    v g dv (fun _ => 0) (l := -1) (r := 1) (t := 0) (by norm_num) (by norm_num)
    cv.continuousOn cg.continuousOn cdv.continuousOn continuousOn_const
    (fun s _ z _ => hv s z) (fun s _ z _ => hg s z)
  rw [← rect] at de
  have timeDerivative : e = 2 * ∫ z, (w z * u.val z) * L z ∂rectangleMeasure 1 1 := by
    calc
      _ = ∫ z, 2 * ((w z * u.val z) * L z) ∂rectangleMeasure 1 1 := by
        simpa [v, g, dv] using he.unique de
      _ = _ := integral_const_mul 2 _
  have ee : e = -2 * tangentSpatialOperatorFromCoefficients c j test := by
    rw [timeDerivative, eval]
    ring
  have mu : ν = rectangleMeasure 1 1 := by simp [normalized_rectangle_measure]
  have nrm (f : ℝ × ℝ → ℝ) (sf : Continuous f) :
      ‖(continuous_memLp_periodicRectangle 1 1 sf).toLp f‖ = lpNorm f 2 (rectangleMeasure 1 1) := by
    rw [Lp.norm_toLp, lpNorm, ← mu]
  change e + γ * (Real.sqrt ((lpNorm (partialX (fun z => v (0,z))) 2 (rectangleMeasure 1 1))^2 +
    (lpNorm (partialY (fun z => v (0,z))) 2 (rectangleMeasure 1 1))^2))^2 ≤ _ at hbound
  rw [e0, Real.sq_sqrt (by positivity), ee] at hbound
  change γ * (‖j.val.2.1‖^2 + ‖j.val.2.2‖^2) ≤
    2 * tangentSpatialOperatorFromCoefficients c j test +
      (2 * C₀ + 2 * C₁ + 2 * C₁^2 / γ + C₂) * ‖j.val.1‖^2
  have nj : ‖j.val.1‖ = lpNorm u.val 2 (rectangleMeasure 1 1) := nrm _ u.prop.1.continuous
  have nx : ‖j.val.2.1‖ = lpNorm (partialX u.val) 2 (rectangleMeasure 1 1) :=
    nrm _ (smooth_partialX _ u.prop.1).continuous
  have ny : ‖j.val.2.2‖ = lpNorm (partialY u.val) 2 (rectangleMeasure 1 1) :=
    nrm _ (smooth_partialY _ u.prop.1).continuous
  rw [nj, nx, ny]
  have normZero : ‖(0 : (periodicSobolevH1 1 1) →L[ℝ] ℝ)‖ = 0 :=
    norm_zero (E := (periodicSobolevH1 1 1) →L[ℝ] ℝ)
  have hZero : (C₂ + 2 * C₂^2 / γ) * ‖(0 : periodicSobolevHminusOne 1 1)‖ ^ 2 = 0 := by
    rw [normZero]
    ring
  change -2 * tangentSpatialOperatorFromCoefficients c j test +
      γ * ((lpNorm (partialX u.val) 2 (rectangleMeasure 1 1))^2 +
        (lpNorm (partialY u.val) 2 (rectangleMeasure 1 1))^2) ≤
    (0 + 2 * C₀ + 2 * C₁ + 2 * C₁^2 / γ + C₂) * (lpNorm u.val 2 (rectangleMeasure 1 1))^2 +
      (C₂ + 2 * C₂^2 / γ) * ‖(0 : periodicSobolevHminusOne 1 1)‖ ^ 2 at hbound
  rw [zero_add, hZero, add_zero] at hbound
  linarith only [hbound]

set_option maxHeartbeats 1500000 in
/-- The spatial weighted coercivity inequality for the physical tangent
extends to all periodic H¹ perturbations with zero marginal. -/
theorem tangent_weighted_spatial_energy (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (c : C) (hc : ∀ i z, z ∈ R → c i z = tangentCurrentCoefficientVector d z i)
    (u : H) (hu : periodicSobolevFibreProjection u = 0)
    (weight : smoothPeriodicFunctions 1 1) (hWeight : weight.val = tangentInverseFibreDensity d)
    (w wx wy : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (ew : (w : ℝ × ℝ → ℝ) =ᵐ[ν] weight.val)
    (ex : (wx : ℝ × ℝ → ℝ) =ᵐ[ν] partialX weight.val)
    (ey : (wy : ℝ × ℝ → ℝ) =ᵐ[ν] partialY weight.val)
    (ρmax a₀ m₀ η₀ P M B W : ℝ) (hρmax : ρmax < 1)
    (hρ : ∀ z, |d.rho z| ≤ ρmax) (ha₀ : 0 < a₀) (hm₀ : 0 < m₀)
    (hη₀ : 0 < η₀) (hP : 0 < P) (hW₀ : 0 ≤ W)
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ d.a x)
    (hη : ∀ y ∈ Icc (0 : ℝ) 1, η₀ ≤ d.eta y)
    (hm : ∀ z ∈ R, m₀ ≤ d.w z)
    (hπ : ∀ z ∈ R, d.p z / d.q z.1 ≤ P)
    (hM : ∀ z ∈ R, |partialY (tangentMixedMultiplier d) z| ≤ M)
    (hcoeff : TangentCurrentCoefficientBound d B)
    (hW : ∀ᵐ z ∂rectangleMeasure 1 1, |tangentInverseFibreDensity d z| ≤ W)
    (hWx : ∀ᵐ z ∂rectangleMeasure 1 1, |partialX (tangentInverseFibreDensity d) z| ≤ W)
    (hWy : ∀ᵐ z ∂rectangleMeasure 1 1, |partialY (tangentInverseFibreDensity d) z| ≤ W) :
    let S := periodicSobolevWeight w wx wy weight ew ex ey
    let α := 1 - ρmax
    let γ := min (α * a₀ / 4 * (m₀ / (P * m₀⁻¹))) (α / 2 * (η₀^2 / P))
    let C₀ := m₀⁻¹ * M^2 / (α * a₀)
    let K := Real.sqrt (3 * (B^2 + B^2 * B^2 + B^2 * B^2)) +
      Real.sqrt (3 * (B^2 + B^2 * B^2)) + B
    let C₁ := 4 * W * K
    let C₂ := 2 * W
    γ * (‖u.val.2.1‖^2 + ‖u.val.2.2‖^2) ≤ 2 * tangentSpatialOperatorFromCoefficients c u (S u) +
      (2 * C₀ + 2 * C₁ + 2 * C₁^2 / γ + C₂) * ‖u.val.1‖^2 := by
  intro S α γ C₀ K C₁ C₂
  let A := tangentSpatialOperatorFromCoefficients c
  have core (v : smoothPeriodicFunctions 1 1) (hv : marginal 1 v.val = 0) :
      let j := smoothPeriodicSobolevLinearJet 1 1 v
      γ * (‖j.val.2.1‖^2 + ‖j.val.2.2‖^2) ≤ 2 * A j (S j) +
        (2 * C₀ + 2 * C₁ + 2 * C₁^2 / γ + C₂) * ‖j.val.1‖^2 := by
    intro j
    rw [show S j = _ from periodicSobolevWeight_on_smooth w wx wy weight v ew ex ey]
    exact (tangent_weighted_spatial_energy_on_smooth d hx hy c hc v hv weight hWeight
      ρmax a₀ m₀ η₀ P M B W hρmax hρ ha₀ hm₀ hη₀ hP hW₀ ha hη hm hπ hM hcoeff hW hWx hWy).2
  simpa only [smul_apply, smul_eq_mul] using
    periodicSobolev_zero_fibre_energy_of_smooth ((2 : ℝ) • A) S γ
      (2 * C₀ + 2 * C₁ + 2 * C₁^2 / γ + C₂)
      (fun v hv => by simpa only [smul_apply, smul_eq_mul] using core v hv) u hu

/-- Realize the inverse fibre density and its two gradients by bounded
continuous coefficients without changing their values on the unit cell.
The three coefficients vary continuously in the supremum norm. -/
theorem exists_continuous_tangentInverseFibreWeightCoefficients {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (d : P → TorusLSVData)
    (hy : ∀ p, (d p).Ly = 1) (hd : TangentPrimitiveContinuity d) :
    ∃ (w wx wy : P → BoundedContinuousFunction (ℝ × ℝ) ℝ),
      Continuous w ∧ Continuous wx ∧ Continuous wy ∧
      ∀ p, ((w p : ℝ × ℝ → ℝ) =ᵐ[ν] tangentInverseFibreDensity (d p)) ∧
        ((wx p : ℝ × ℝ → ℝ) =ᵐ[ν] partialX (tangentInverseFibreDensity (d p))) ∧
        ((wy p : ℝ × ℝ → ℝ) =ᵐ[ν] partialY (tangentInverseFibreDensity (d p))) := by
  let embed : P × ↥R → P × (ℝ × ℝ) := fun v => (v.1, v.2.val)
  have cEmbed : Continuous embed := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have jet := tangentInverseFibreDensity_jet_continuity d 1 hy hd
  let f : C(P × ↥R, ℝ) := ⟨_, jet.value.comp cEmbed⟩
  let fx : C(P × ↥R, ℝ) := ⟨_, jet.dx.comp cEmbed⟩
  let fy : C(P × ↥R, ℝ) := ⟨_, jet.dy.comp cEmbed⟩
  obtain ⟨w, cw, ew⟩ := exists_continuous_unitRectangleExtension f
  obtain ⟨wx, cx, ex⟩ := exists_continuous_unitRectangleExtension fx
  obtain ⟨wy, cy, ey⟩ := exists_continuous_unitRectangleExtension fy
  have aeR : ∀ᵐ z ∂ν, z ∈ R := by
    have e : ν = rectangleMeasure 1 1 := by simp [ν, normalized_rectangle_measure]
    rw [e]
    exact rectangleMeasure_ae_mem 1 1
  exact ⟨w, wx, wy, cw, cx, cy, fun p =>
    ⟨aeR.mono (ew p), aeR.mono (ex p), aeR.mono (ey p)⟩⟩

/-- The physical inverse conditional density acts on the unit-periodic
Sobolev graph as a continuous family of multiplication operators. -/
theorem exists_continuous_tangentSobolevWeight {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (d : P → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1) (hd : TangentPrimitiveContinuity d) :
    ∃ (S : P → H →L[ℝ] H), Continuous S ∧
      (∀ p u v, let f := fun z => tangentInverseFibreDensity (d p) z * (u.val.1 z * v.val.1 z)
        Integrable f ν ∧ periodicSobolevMass 1 1 u (S p v) = ∫ z, f z ∂ν) ∧
      ∀ p, ∃ (w wx wy : BoundedContinuousFunction (ℝ × ℝ) ℝ) (g : smoothPeriodicFunctions 1 1)
        (ew : (w : ℝ × ℝ → ℝ) =ᵐ[ν] g.val) (ex : (wx : ℝ × ℝ → ℝ) =ᵐ[ν] partialX g.val)
        (ey : (wy : ℝ × ℝ → ℝ) =ᵐ[ν] partialY g.val),
        g.val = tangentInverseFibreDensity (d p) ∧ S p = periodicSobolevWeight w wx wy g ew ex ey := by
  obtain ⟨w, wx, wy, cw, cx, cy, e⟩ := exists_continuous_tangentInverseFibreWeightCoefficients d hy hd
  let g (p : P) : smoothPeriodicFunctions 1 1 := by
    refine ⟨tangentInverseFibreDensity (d p), ?_, ?_⟩
    · exact ((d p).smooth_q.comp contDiff_fst).div (d p).sp (fun z => ((d p).pp z).ne')
    · exact (congrArg₂ (PeriodicXY (tangentInverseFibreDensity (d p))) (hx p) (hy p)).mp
        ((periodic_liftX _ _ _ (d p).per_q).div (d p).per_p)
  let S (p : P) := periodicSobolevWeight (w p) (wx p) (wy p) (g p) (e p).1 (e p).2.1 (e p).2.2
  refine ⟨S, continuous_periodicSobolevWeight w wx wy cw cx cy g
    (fun p => (e p).1) (fun p => (e p).2.1) (fun p => (e p).2.2), ?_, ?_⟩
  · intro p u v
    refine ⟨?_, inner_periodicSobolevWeight_value (w p) (wx p) (wy p) (g p)
      (e p).1 (e p).2.1 (e p).2.2 u v⟩
    refine (L2.integrable_inner (𝕜 := ℝ) u.val.1 (S p v).val.1).congr ?_
    rw [show (S p v).val.1 = _ from periodicSobolevWeight_value (w p) (wx p) (wy p) (g p)
      (e p).1 (e p).2.1 (e p).2.2 v]
    filter_upwards [Analysis.lpBoundedMultiplier_coe (w p) v.val.1, (e p).1] with z hz hw
    rw [Real.inner_apply, hz, hw]
    ring
  · intro p
    exact ⟨w p, wx p, wy p, g p, (e p).1, (e p).2.1, (e p).2.2, rfl, rfl⟩

set_option maxHeartbeats 850000 in
/-- The exponentially discounted, clamped physical test satisfies the
symmetry, positivity and decay conditions of the weak time energy estimate. -/
theorem tangent_clamped_weighted_mass {T : ℝ} (hT : 0 ≤ T) (d : ↥(Icc 0 T) → TorusLSVData)
    (S₀ : ↥(Icc 0 T) → H →L[ℝ] H)
    (hmass : ∀ s u v, let f := fun z => tangentInverseFibreDensity (d s) z * (u.val.1 z * v.val.1 z)
      Integrable f ν ∧ periodicSobolevMass 1 1 u (S₀ s v) = ∫ z, f z ∂ν)
    (g dg : ℝ → ℝ × ℝ → ℝ)
    (hg : ∀ s : ↥(Icc 0 T), ∀ z, g s.val z = tangentInverseFibreDensity (d s) z)
    {b k g₀ : ℝ} (hb : 0 ≤ b)
    (hdg : ∀ s ∈ Icc 0 T, ∀ z, HasDerivAt (fun r => g r z) (dg s z) s)
    (hrel : ∀ s ∈ Icc 0 T, ∀ z, dg s z ≤ b * g s z)
    (hlower : ∀ s : ↥(Icc 0 T), ∀ᵐ z ∂ν, g₀ ≤ tangentInverseFibreDensity (d s) z) :
    let S (t : ℝ) := Real.exp (-(k + b) * t) • S₀ (Analysis.clampTimeInterval hT t)
    (∀ t u v, periodicSobolevMass 1 1 u (S t v) = periodicSobolevMass 1 1 v (S t u)) ∧
      (∀ t u, 0 ≤ periodicSobolevMass 1 1 u (S t u)) ∧
      (∀ t h : ℝ, 0 ≤ h → ∀ u,
        periodicSobolevMass 1 1 u (S t u) ≤
          Real.exp (-k * h) * periodicSobolevMass 1 1 u (S (t - h) u)) ∧
      ∀ t u, (Real.exp (-(k + b) * t) * g₀) * ‖u.val.1‖^2 ≤ periodicSobolevMass 1 1 u (S t u) := by
  intro S
  let c := Analysis.clampTimeInterval hT
  let e (t : ℝ) := Real.exp (-(k + b) * t)
  let w (t : ℝ) (z : ℝ × ℝ) := e t * tangentInverseFibreDensity (d (c t)) z
  have pairing (t : ℝ) (u v : H) : periodicSobolevMass 1 1 u (S t v) =
      ∫ z, w t z * (u.val.1 z * v.val.1 z) ∂ν := by
    change periodicSobolevMass 1 1 u (e t • (S₀ (c t) v)) = _
    rw [map_smul, smul_eq_mul, (hmass (c t) u v).2, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun z => (mul_assoc _ _ _).symm
  have integrable (t : ℝ) (u v : H) : Integrable (fun z => w t z * (u.val.1 z * v.val.1 z)) ν :=
    ((hmass (c t) u v).1.const_mul (e t)).congr (ae_of_all _ fun z => (mul_assoc _ _ _).symm)
  have wpos (t : ℝ) (z : ℝ × ℝ) : 0 ≤ w t z :=
    mul_nonneg (Real.exp_nonneg _) (div_nonneg ((d (c t)).q_pos z.1).le ((d (c t)).pp z).le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t u v
    rw [pairing, pairing]
    apply integral_congr_ae
    exact ae_of_all _ fun z => congrArg (w t z * ·) (mul_comm _ _)
  · intro t u
    rw [pairing]
    exact integral_nonneg_of_ae (ae_of_all _ fun z => mul_nonneg (wpos t z) (mul_self_nonneg _))
  · intro t h hh u
    have order (z : ℝ × ℝ) : w t z ≤ Real.exp (-k * h) * w (t - h) z := by
      have hp (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ g s z := by
        rw [hg ⟨s, hs⟩ z]
        exact div_nonneg ((d ⟨s, hs⟩).q_pos z.1).le ((d ⟨s, hs⟩).pp z).le
      have step := Analysis.exp_clamped_weight_le (k := k) hT hb
        (w := fun s => g s z) (dw := fun s => dg s z)
        (fun s hs => hdg s hs z) (fun s hs => hrel s hs z) hp t h hh
      change e t * g (c t).val z ≤ Real.exp (-k * h) * (e (t - h) * g (c (t - h)).val z) at step
      simpa only [hg, w] using step
    rw [pairing, pairing, ← integral_const_mul]
    refine integral_mono_ae (integrable t u u) ((integrable (t - h) u u).const_mul _) ?_
    exact ae_of_all _ fun z => ((mul_le_mul_of_nonneg_right (order z) (mul_self_nonneg _))).trans_eq
      (mul_assoc _ _ _)
  · intro t u
    rw [pairing]
    have I := L2.integrable_inner (𝕜 := ℝ) u.val.1 u.val.1
    have sq : (∫ z, u.val.1 z * u.val.1 z ∂ν) = ‖u.val.1‖ ^ 2 := by
      simpa only [Real.inner_apply] using
        (L2.inner_def (𝕜 := ℝ) u.val.1 u.val.1).symm.trans (real_inner_self_eq_norm_sq _)
    rw [← sq, ← integral_const_mul]
    refine integral_mono_ae ((by simpa only [Real.inner_apply] using I :
        Integrable (fun z => u.val.1 z * u.val.1 z) ν).const_mul _) (integrable t u u) ?_
    filter_upwards [hlower (c t)] with z hz
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (Real.exp_nonneg _)) (mul_self_nonneg _)

local instance weightedGraphNorm : NormedAddCommGroup (H →L[ℝ] H) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ H H
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The spatial inequality for the physical weighted test gives a value
estimate on the zero-trace graph. The decay of the time test absorbs the
lower-order term in the spatial inequality. -/
theorem norm_tangent_zero_fibre_value_le_of_spatial {T : ℝ} (hT : 0 ≤ T)
    (d : ↥(Icc 0 T) → TorusLSVData) (A : ℝ → H →L[ℝ] Dual)
    (S₀ : ↥(Icc 0 T) → H →L[ℝ] H) (cS₀ : Continuous S₀) (M₀ : ℝ≥0)
    (hM : ∀ s, ‖S₀ s‖ ≤ (M₀ : ℝ))
    (hmass : ∀ s u v, let f := fun z => tangentInverseFibreDensity (d s) z * (u.val.1 z * v.val.1 z)
      Integrable f ν ∧ periodicSobolevMass 1 1 u (S₀ s v) = ∫ z, f z ∂ν)
    (g dg : ℝ → ℝ × ℝ → ℝ)
    (hg : ∀ s : ↥(Icc 0 T), ∀ z, g s.val z = tangentInverseFibreDensity (d s) z)
    {b k g₀ γ D : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ k) (hγ : 0 < γ) (hrate : D + γ ≤ k * g₀)
    (hdg : ∀ s ∈ Icc 0 T, ∀ z, HasDerivAt (fun r => g r z) (dg s z) s)
    (hrel : ∀ s ∈ Icc 0 T, ∀ z, dg s z ≤ b * g s z)
    (hlower : ∀ s : ↥(Icc 0 T), ∀ᵐ z ∂ν, g₀ ≤ tangentInverseFibreDensity (d s) z)
    (hspatial : ∀ (t : ℝ) (x : H), periodicSobolevFibreProjection x = 0 →
      γ * (‖x.val.2.1‖^2 + ‖x.val.2.2‖^2) ≤
        2 * A t x (S₀ (Analysis.clampTimeInterval hT t) x) + D * ‖x.val.1‖^2)
    (u : periodicEnergyGraph 1 1 T) (F : Lp Dual 2 (volume.restrict (Ioc 0 T)))
    (hu : ∀ᵐ t ∂volume.restrict (Ioc 0 T), periodicSobolevFibreProjection (u.val.1 t) = 0)
    (weak : F =ᵐ[volume.restrict (Ioc 0 T)] fun t => A t (u.val.1 t) + u.val.2 t) :
    ‖u.val.1‖ ≤ ((M₀ : ℝ) / (Real.exp (-(k + b) * T) * (γ / 2))) * ‖F‖ := by
  let e (t : ℝ) := Real.exp (-(k + b) * t)
  let S (t : ℝ) : H →L[ℝ] H := e t • S₀ (Analysis.clampTimeInterval hT t)
  let c := e T * (γ / 2)
  have he : Continuous e := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have cS : Continuous S := he.smul (cS₀.comp (Analysis.clampTimeInterval hT).continuous)
  have cpos : 0 < c := mul_pos (Real.exp_pos _) (by positivity)
  have bound : ∀ t ∈ Icc 0 T, ‖S t‖ ≤ (M₀ : ℝ) := by
    intro t ht
    have eone : e t ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [hk, hb]) ht.1)
    have et : 0 ≤ e t := Real.exp_nonneg _
    calc
      ‖S t‖ ≤ e t * ‖S₀ (Analysis.clampTimeInterval hT t)‖ := by
        have hs := ContinuousLinearMap.opNorm_smul_le (e t) (S₀ (Analysis.clampTimeInterval hT t))
        simpa only [Real.norm_eq_abs, abs_of_nonneg et] using hs
      _ ≤ 1 * (M₀ : ℝ) := mul_le_mul eone (hM _) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have properties := tangent_clamped_weighted_mass (T := T) hT d S₀ hmass g dg hg
    (b := b) (k := k) (g₀ := g₀) hb hdg hrel hlower
  obtain ⟨symm, pos, decay, low⟩ := properties
  refine Analysis.norm_zeroTraceTimeGraph_value_le_of_weighted_pairing
    (periodicSobolevMass 1 1) S cS k M₀ bound symm pos decay u F cpos ?_
  filter_upwards [hu, weak, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hz ht htI
  let x := u.val.1 t
  let y := S₀ (Analysis.clampTimeInterval hT t) x
  let J := periodicSobolevMass 1 1
  have normSq : ‖x‖^2 ≤ ‖x.val.1‖^2 + (‖x.val.2.1‖^2 + ‖x.val.2.2‖^2) := by
    change (max ‖x.val.1‖ (max ‖x.val.2.1‖ ‖x.val.2.2‖))^2 ≤ _
    rcases max_cases ‖x.val.1‖ (max ‖x.val.2.1‖ ‖x.val.2.2‖) with h | h
    · rw [h.1]
      nlinarith only [sq_nonneg ‖x.val.2.1‖, sq_nonneg ‖x.val.2.2‖]
    · rw [h.1]
      rcases max_cases ‖x.val.2.1‖ ‖x.val.2.2‖ with h' | h'
      · rw [h'.1]; nlinarith only [sq_nonneg ‖x.val.1‖, sq_nonneg ‖x.val.2.2‖]
      · rw [h'.1]; nlinarith only [sq_nonneg ‖x.val.1‖, sq_nonneg ‖x.val.2.1‖]
  have hsp := hspatial t x hz
  have hsp' : γ / 2 * ‖x‖^2 ≤ A t x y + (k / 2) * (g₀ * ‖x.val.1‖^2) := by
    nlinarith only [hsp, mul_le_mul_of_nonneg_left normSq hγ.le,
      mul_le_mul_of_nonneg_right hrate (sq_nonneg ‖x.val.1‖)]
  have hEt : e T ≤ e t := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left htI.2 (by linarith only [hk, hb]))
  have hpair : A t x (S t x) = e t * A t x y := by
    change A t x (e t • y) = _
    rw [map_smul, smul_eq_mul]
  have hEq : F t (S t x) = A t x (S t x) + u.val.2 t (S t x) := congrArg (fun f : Dual => f (S t x)) ht
  change c * ‖x‖^2 ≤ F t (S t x) - u.val.2 t (S t x) + k / 2 * J x (S t x)
  calc
    _ = e T * (γ / 2 * ‖x‖^2) := mul_assoc _ _ _
    _ ≤ e t * (γ / 2 * ‖x‖^2) := mul_le_mul_of_nonneg_right hEt (by positivity)
    _ ≤ e t * (A t x y + (k / 2) * (g₀ * ‖x.val.1‖^2)) :=
      mul_le_mul_of_nonneg_left hsp' (Real.exp_nonneg _)
    _ = A t x (S t x) + k / 2 * ((e t * g₀) * ‖x.val.1‖^2) := by rw [hpair]; ring
    _ ≤ A t x (S t x) + k / 2 * J x (S t x) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (low t x) (by positivity)) _
    _ = _ := by
      let a := A t x (S t x)
      let w := u.val.2 t (S t x)
      let m := k / 2 * J x (S t x)
      exact (congrArg (fun f : ℝ => f - w + m) hEq |>.trans
        (congrArg (fun q : ℝ => q + m) (add_sub_cancel_right a w))).symm

end
end DufetelleMath.MathematicalFinance

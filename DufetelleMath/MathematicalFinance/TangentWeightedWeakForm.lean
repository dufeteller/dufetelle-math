import DufetelleMath.MathematicalFinance.TangentEnergyEstimate
import DufetelleMath.MathematicalFinance.TangentCoefficientOperators
import DufetelleMath.MathematicalFinance.TangentCoefficientContinuity
import DufetelleMath.MathematicalFinance.PeriodicSobolevWeight
import DufetelleMath.MathematicalFinance.PeriodicFibreProjection

/-! The spatial weighted coercivity inequality on the periodic Sobolev graph. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev H := periodicSobolevH1 1 1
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

end
end DufetelleMath.MathematicalFinance

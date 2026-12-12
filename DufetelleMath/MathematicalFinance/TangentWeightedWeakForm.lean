import DufetelleMath.MathematicalFinance.TangentEnergyEstimate
import DufetelleMath.MathematicalFinance.TangentCoefficientOperators
import DufetelleMath.MathematicalFinance.TangentCoefficientContinuity
import DufetelleMath.MathematicalFinance.PeriodicSobolevWeight
import DufetelleMath.MathematicalFinance.PeriodicFibreProjection
import Foundations.Analysis.TimeEnergyAveraging
import Foundations.Analysis.TimeEnergyOperator

/-! The spatial weighted coercivity inequality on the periodic Sobolev graph. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff InnerProductSpace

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

end
end DufetelleMath.MathematicalFinance

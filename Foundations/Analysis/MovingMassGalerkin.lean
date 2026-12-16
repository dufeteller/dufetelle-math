import Foundations.Analysis.LinearVolterraInitialValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Galerkin systems on finite test spaces with positive moving mass. -/

open Filter MeasureTheory Set
open scoped Matrix Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

section WeightedMass

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- The mass matrix of a finite collection of real test functions. -/
noncomputable def weightedMassMatrix (μ : Measure Ω) (w : Ω → ℝ)
    (basis : ι → Ω → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∫ ω, w ω * (basis i ω * basis j ω) ∂μ

omit [Fintype ι] in
/-- The real mass matrix is symmetric. -/
theorem weightedMassMatrix_transpose (μ : Measure Ω) (w : Ω → ℝ) (basis : ι → Ω → ℝ) :
    (weightedMassMatrix μ w basis)ᵀ = weightedMassMatrix μ w basis := by
  ext i j
  change (∫ ω, w ω * (basis j ω * basis i ω) ∂μ) = _
  refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
  dsimp only
  rw [mul_comm (basis j ω)]

/-- The matrix energy is exactly the weighted squared norm of the represented test. -/
theorem weightedMassMatrix_quadratic_form
    (μ : Measure Ω) (w : Ω → ℝ) (basis : ι → Ω → ℝ)
    (hI : ∀ i j, Integrable (fun ω => w ω * (basis i ω * basis j ω)) μ) (x : ι → ℝ) :
    Integrable (fun ω => w ω * (∑ i, x i * basis i ω) ^ 2) μ ∧
      x ⬝ᵥ (weightedMassMatrix μ w basis *ᵥ x) =
        ∫ ω, w ω * (∑ i, x i * basis i ω) ^ 2 ∂μ := by
  let term (i j : ι) (ω : Ω) := x i * (w ω * (basis i ω * basis j ω) * x j)
  have hterm (i j : ι) : Integrable (term i j) μ :=
    ((hI i j).mul_const (x j)).const_mul (x i)
  have hsum (i : ι) : Integrable (fun ω => ∑ j, term i j ω) μ :=
    integrable_finsetSum _ (fun j _ => hterm i j)
  have expand (ω : Ω) :
      w ω * (∑ i, x i * basis i ω) ^ 2 = ∑ i, ∑ j, term i j ω := by
    rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by dsimp [term]; ring)
  simp only [expand]
  refine ⟨integrable_finsetSum _ (fun i _ => hsum i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hsum i)]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hterm i j)]
  exact Finset.sum_congr rfl (fun j _ => by
    change x i * ((∫ ω, w ω * (basis i ω * basis j ω) ∂μ) * x j) = _
    simp only [term, integral_const_mul, integral_mul_const])

/-- Positive weights and independence modulo null sets give an invertible
Galerkin mass matrix. -/
theorem weightedMassMatrix_posDef
    (μ : Measure Ω) (w : Ω → ℝ) (basis : ι → Ω → ℝ)
    (hw : ∀ᵐ ω ∂μ, 0 < w ω)
    (hI : ∀ i j, Integrable (fun ω => w ω * (basis i ω * basis j ω)) μ)
    (hindependent : ∀ x : ι → ℝ, (fun ω => ∑ i, x i * basis i ω) =ᵐ[μ] 0 → x = 0) :
    (weightedMassMatrix μ w basis).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact Matrix.IsHermitian.ext (fun i j => by
      rw [star_trivial]
      exact congrArg (fun M : Matrix ι ι ℝ => M i j) (weightedMassMatrix_transpose μ w basis))
  · intro x hx
    rw [show star x = x from star_trivial x, (weightedMassMatrix_quadratic_form μ w basis hI x).2]
    have hnonneg : 0 ≤ᵐ[μ] fun ω => w ω * (∑ i, x i * basis i ω) ^ 2 := by
      filter_upwards [hw] with ω hω
      exact mul_nonneg hω.le (sq_nonneg _)
    have hInt := (weightedMassMatrix_quadratic_form μ w basis hI x).1
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) (Ne.symm ?_)
    intro hzero
    apply hx
    apply hindependent
    filter_upwards [hw, (integral_eq_zero_iff_of_nonneg_ae hnonneg hInt).mp hzero] with ω hω heq
    have hsq := (mul_eq_zero.mp heq).resolve_left hω.ne'
    rwa [pow_two, mul_self_eq_zero] at hsq

/-- At a tilt strictly below the envelope, the derivative is the
exponentially tilted first moment. -/
theorem hasDerivAt_expTilt_integral
    (μ : Measure Ω) {factor profile : Ω → ℝ}
    (hfactor : AEStronglyMeasurable factor μ) (hprofile : AEStronglyMeasurable profile μ)
    (hpos : ∀ᵐ ω ∂μ, 0 ≤ factor ω) {tilt upper : ℝ} (htilt : tilt < upper)
    (h₀ : Integrable (fun ω => Real.exp (upper * factor ω) * profile ω) μ)
    (h₁ : Integrable (fun ω => Real.exp (upper * factor ω) * (factor ω * profile ω)) μ) :
    HasDerivAt (fun a => ∫ ω, Real.exp (a * factor ω) * profile ω ∂μ)
      (∫ ω, Real.exp (tilt * factor ω) * (factor ω * profile ω) ∂μ) tilt := by
  let F (a : ℝ) (ω : Ω) := Real.exp (a * factor ω) * profile ω
  let F' (a : ℝ) (ω : Ω) := Real.exp (a * factor ω) * (factor ω * profile ω)
  have measurable (a : ℝ) : AEStronglyMeasurable (F a) μ :=
    (Real.continuous_exp.comp_aestronglyMeasurable (hfactor.const_mul a)).mul hprofile
  have measurable' : AEStronglyMeasurable (F' tilt) μ :=
    (Real.continuous_exp.comp_aestronglyMeasurable (hfactor.const_mul tilt)).mul (hfactor.mul hprofile)
  have norm_mono (ω : Ω) (hω : 0 ≤ factor ω) {a : ℝ} (ha : a ≤ upper) (v : ℝ) :
      ‖Real.exp (a * factor ω) * v‖ ≤ ‖Real.exp (upper * factor ω) * v‖ := by
    rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.exp _), Real.norm_eq_abs (Real.exp _),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hω))
      (norm_nonneg _)
  have int : Integrable (F tilt) μ := h₀.mono (measurable tilt)
    (hpos.mono (fun ω hω => norm_mono ω hω htilt.le (profile ω)))
  have hbound : ∀ᵐ ω ∂μ, ∀ a ∈ Iio upper, ‖F' a ω‖ ≤ ‖F' upper ω‖ :=
    hpos.mono (fun ω hω a ha => norm_mono ω hω (mem_Iio.mp ha).le (factor ω * profile ω))
  have hderiv : ∀ᵐ ω ∂μ, ∀ a ∈ Iio upper, HasDerivAt (F · ω) (F' a ω) a := by
    exact Eventually.of_forall (fun ω a _ => by
      have h := (((hasDerivAt_id a).mul_const (factor ω)).exp).mul_const (profile ω)
      exact h.congr_deriv (by dsimp only [F']; simp [mul_assoc]))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Iio_mem_nhds htilt)
    (Eventually.of_forall measurable) int measurable' hbound h₁.norm hderiv).2

/-- A common envelope for the first two moments makes each tilted mass
entry continuously differentiable on the open range of tilts. -/
theorem contDiffOn_expTilt_integral
    (μ : Measure Ω) {factor profile : Ω → ℝ}
    (hfactor : AEStronglyMeasurable factor μ) (hprofile : AEStronglyMeasurable profile μ)
    (hpos : ∀ᵐ ω ∂μ, 0 ≤ factor ω) {upper : ℝ}
    (h₀ : Integrable (fun ω => Real.exp (upper * factor ω) * profile ω) μ)
    (h₁ : Integrable (fun ω => Real.exp (upper * factor ω) * (factor ω * profile ω)) μ)
    (h₂ : Integrable (fun ω => Real.exp (upper * factor ω) * (factor ω * (factor ω * profile ω))) μ) :
    ContDiffOn ℝ 1 (fun a => ∫ ω, Real.exp (a * factor ω) * profile ω ∂μ) (Iio upper) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Iio.uniqueDiffOn]
  have hdiff (a : ℝ) (ha : a ∈ Iio upper) :=
    hasDerivAt_expTilt_integral μ hfactor hprofile hpos ha h₀ h₁
  refine ⟨fun a ha => (hdiff a ha).differentiableAt.differentiableWithinAt, ?_⟩
  have hcont : ContinuousOn
      (fun a => ∫ ω, Real.exp (a * factor ω) * (factor ω * profile ω) ∂μ) (Iio upper) :=
    fun a ha => (hasDerivAt_expTilt_integral μ hfactor (hfactor.mul hprofile) hpos ha h₁ h₂)
      |>.continuousAt.continuousWithinAt
  apply hcont.congr
  intro a ha
  rw [derivWithin_of_isOpen isOpen_Iio ha, (hdiff a ha).deriv]

end WeightedMass

section GalerkinEquations

open scoped Matrix.Norms.Elementwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ}

private noncomputable def matrixOperator : Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap

private theorem continuous_matrixOperator :
    Continuous (matrixOperator : Matrix ι ι ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ)) :=
  matrixOperator.continuous_of_finiteDimensional

private theorem matrixOperator_apply (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    matrixOperator M x = M *ᵥ x := rfl

/-- Inverting the positive mass matrix gives a unique integral solution for
an integrable source. Its initial trace is attained, and its coefficients
satisfy the original mass-matrix ODE almost everywhere. -/
theorem exists_unique_galerkin_mass_curve (hT : 0 ≤ T)
    (mass stiffness : C(Icc (0 : ℝ) T, Matrix ι ι ℝ))
    (hmass : ∀ t, (mass t).PosDef) (source : ℝ → ι → ℝ)
    (hsource : IntervalIntegrable source volume 0 T) (initial : ι → ℝ) :
    ∃! z : C(Icc (0 : ℝ) T, ι → ℝ),
      (∀ t : Icc (0 : ℝ) T, z t = initial +
        ∫ s in 0..t.1, (mass (projIcc 0 T hT s))⁻¹ *ᵥ
          (source s - stiffness (projIcc 0 T hT s) *ᵥ z (projIcc 0 T hT s))) ∧
      z ⟨0, le_rfl, hT⟩ = initial ∧
      ∀ᵐ t, t ∈ Ioo (0 : ℝ) T → ∃ dz : ι → ℝ,
        HasDerivAt (fun s => z (projIcc 0 T hT s)) dz t ∧
        mass (projIcc 0 T hT t) *ᵥ dz + stiffness (projIcc 0 T hT t) *ᵥ z (projIcc 0 T hT t) =
          source t := by
  have hdet (t : Icc (0 : ℝ) T) : IsUnit (mass t).det :=
    (Matrix.isUnit_iff_isUnit_det (mass t)).mp (hmass t).isUnit
  have hinv : Continuous (fun t => (mass t)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hRing : ContinuousAt Ring.inverse (mass t).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hdet t).ne_zero
    exact (continuousAt_matrix_inv (mass t) hRing).comp mass.continuous.continuousAt
  let inverse : C(Icc (0 : ℝ) T, (ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    ⟨fun t => matrixOperator (mass t)⁻¹, continuous_matrixOperator.comp hinv⟩
  let A : C(Icc (0 : ℝ) T, (ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    ⟨fun t => matrixOperator (-((mass t)⁻¹ * stiffness t)),
      continuous_matrixOperator.comp ((hinv.matrix_mul stiffness.continuous).neg)⟩
  let forcing (s : ℝ) := inverse (projIcc 0 T hT s) (source s)
  have hforcing : IntervalIntegrable forcing volume 0 T := by
    rw [intervalIntegrable_iff] at hsource ⊢
    refine (hsource.norm.const_mul ‖inverse‖).mono' ?_ ?_
    · have hEval : Continuous (fun p : ((ι → ℝ) →L[ℝ] (ι → ℝ)) × (ι → ℝ) => p.1 p.2) :=
        continuous_fst.clm_apply continuous_snd
      exact hEval.comp_aestronglyMeasurable
        ((inverse.continuous.comp continuous_projIcc).aestronglyMeasurable.prodMk hsource.1)
    · exact Eventually.of_forall (fun s =>
        ((inverse (projIcc 0 T hT s)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (inverse.norm_coe_le_norm _) (norm_nonneg _)))
  have combined (z : C(Icc (0 : ℝ) T, ι → ℝ)) (s : ℝ) :
      A (projIcc 0 T hT s) (z (projIcc 0 T hT s)) + forcing s =
        (mass (projIcc 0 T hT s))⁻¹ *ᵥ
          (source s - stiffness (projIcc 0 T hT s) *ᵥ z (projIcc 0 T hT s)) := by
    simp only [A, forcing, inverse, ContinuousMap.coe_mk, matrixOperator_apply, Matrix.neg_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  obtain ⟨z, ⟨hz, htrace, hderiv⟩, hunique⟩ :=
    exists_unique_linear_ae_differential_curve hT A forcing hforcing initial
  refine ⟨z, ⟨fun t => by simpa only [combined] using hz t, htrace, ?_⟩, ?_⟩
  · filter_upwards [hderiv] with t ht htime
    refine ⟨_, ht htime, ?_⟩
    rw [combined, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet _), Matrix.one_mulVec]
    exact sub_add_cancel _ _
  · intro f hf
    apply hunique f
    refine ⟨fun t => by simpa only [combined] using hf.1 t, hf.2.1, ?_⟩
    filter_upwards [hf.2.2] with t ht htime
    obtain ⟨dz, hd, hEq⟩ := ht htime
    rw [combined]
    refine hd.congr_deriv ?_
    rw [← eq_sub_of_add_eq hEq, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (hdet _), Matrix.one_mulVec]

end GalerkinEquations

section ExponentialTilt

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- The reference measure includes the original price and factor weights.
Only the Galerkin test acquires the time-dependent exponential factor. -/
noncomputable def expTiltMass (μ : Measure Ω) (factor : Ω → ℝ)
    (basis : ι → Ω → ℝ) (initialTilt speed t : ℝ) : Matrix ι ι ℝ :=
  weightedMassMatrix μ (fun ω => Real.exp ((initialTilt - speed * t) * factor ω)) basis

omit [Fintype ι] in
/-- Each entry has the moving-pivot derivative with coefficient `-speed`. -/
theorem hasDerivAt_expTiltMass_entry (μ : Measure Ω) {factor : Ω → ℝ} {basis : ι → Ω → ℝ}
    (hfactor : AEStronglyMeasurable factor μ) (hbasis : ∀ i, AEStronglyMeasurable (basis i) μ)
    (hpos : ∀ᵐ ω ∂μ, 0 ≤ factor ω) {a L t upper : ℝ} (htilt : a - L * t < upper)
    (i j : ι)
    (h₀ : Integrable (fun ω => Real.exp (upper * factor ω) * (basis i ω * basis j ω)) μ)
    (h₁ : Integrable (fun ω => Real.exp (upper * factor ω) * (factor ω * (basis i ω * basis j ω))) μ) :
    HasDerivAt (fun s => expTiltMass μ factor basis a L s i j)
      (-L * ∫ ω, Real.exp ((a - L * t) * factor ω) * (factor ω * (basis i ω * basis j ω)) ∂μ) t := by
  have hTilt : HasDerivAt (fun s => a - L * s) (-L) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul L).const_sub a
  have h := (hasDerivAt_expTilt_integral μ hfactor ((hbasis i).mul (hbasis j)) hpos htilt h₀ h₁)
    |>.comp t hTilt
  simpa only [Function.comp_def, expTiltMass, weightedMassMatrix, Pi.mul_apply, mul_comm _ (-L)] using h

/-- The mass matrix for any finite independent test space is positive
definite and continuous throughout the time interval. -/
theorem exists_expTiltMass_continuousMap
    (μ : Measure Ω) (factor : Ω → ℝ) (basis : ι → Ω → ℝ)
    (hfactor : AEStronglyMeasurable factor μ) (hbasis : ∀ i, AEStronglyMeasurable (basis i) μ)
    (hpos : ∀ᵐ ω ∂μ, 0 ≤ factor ω) {a L T upper : ℝ}
    (htilt : ∀ t ∈ Icc 0 T, a - L * t < upper)
    (h₀ : ∀ i j, Integrable (fun ω => Real.exp (upper * factor ω) * (basis i ω * basis j ω)) μ)
    (h₁ : ∀ i j, Integrable (fun ω => Real.exp (upper * factor ω) * (factor ω * (basis i ω * basis j ω))) μ)
    (hindependent : ∀ x : ι → ℝ, (fun ω => ∑ i, x i * basis i ω) =ᵐ[μ] 0 → x = 0) :
    ∃ mass : C(Icc (0 : ℝ) T, Matrix ι ι ℝ), ∀ t,
      mass t = expTiltMass μ factor basis a L t.1 ∧ (mass t).PosDef := by
  have continuous : Continuous (fun t : Icc (0 : ℝ) T => expTiltMass μ factor basis a L t.1) := by
    refine continuous_matrix (fun i j => continuous_iff_continuousAt.mpr (fun t => ?_))
    exact (hasDerivAt_expTiltMass_entry μ hfactor hbasis hpos (htilt t t.2) i j (h₀ i j) (h₁ i j))
      |>.continuousAt.comp continuous_subtype_val.continuousAt
  refine ⟨⟨_, continuous⟩, fun t => ⟨rfl, ?_⟩⟩
  refine weightedMassMatrix_posDef μ _ basis (Eventually.of_forall (fun _ => Real.exp_pos _))
    (fun i j => ?_) hindependent
  refine (h₀ i j).mono ((Real.continuous_exp.comp_aestronglyMeasurable
    (hfactor.const_mul (a - L * t.1))).mul ((hbasis i).mul (hbasis j))) ?_
  filter_upwards [hpos] with ω hω
  simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (htilt t t.2).le hω)) (by positivity)

end ExponentialTilt

section Energy

variable {ι : Type*} [Fintype ι]

/-- Differentiate the quadratic energy in moving coordinates.
Symmetry identifies the two terms where the derivative hits the state. -/
theorem hasDerivAt_moving_matrix_energy
    {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {z : ℝ → ι → ℝ} {dz : ι → ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t)
    (hz : HasDerivAt z dz t) (hsym : (M t)ᵀ = M t) :
    HasDerivAt (fun s => z s ⬝ᵥ (M s *ᵥ z s))
      (2 * (z t ⬝ᵥ (M t *ᵥ dz)) + z t ⬝ᵥ (M' *ᵥ z t)) t := by
  have zD := hasDerivAt_pi.mp hz
  have row (i : ι) : HasDerivAt (fun s => (M s *ᵥ z s) i)
      ((M' *ᵥ z t) i + (M t *ᵥ dz) i) t := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum (fun j _ => (hM i j).mul (zD j))
  have h : HasDerivAt (fun s => z s ⬝ᵥ (M s *ᵥ z s))
      (dz ⬝ᵥ (M t *ᵥ z t) + z t ⬝ᵥ (M' *ᵥ z t) + z t ⬝ᵥ (M t *ᵥ dz)) t := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum (fun i _ => ((zD i).mul (row i)).congr_deriv ?_)
    ring
  refine h.congr_deriv ?_
  have hs := Matrix.dotProduct_transpose_mulVec (M t) (z t) dz
  rw [hsym] at hs
  rw [← hs]
  ring

/-- The moving-mass term appears with positive coefficient `L/2`
in the Galerkin energy balance. -/
theorem moving_matrix_energy_balance
    {M : ℝ → Matrix ι ι ℝ} {W K : Matrix ι ι ℝ} {z : ℝ → ι → ℝ} {dz b : ι → ℝ}
    {t L : ℝ} (hM : ∀ i j, HasDerivAt (fun s => M s i j) (-L * W i j) t)
    (hz : HasDerivAt z dz t) (hsym : (M t)ᵀ = M t)
    (hEq : M t *ᵥ dz + K *ᵥ z t = b) :
    ∃ e', HasDerivAt (fun s => z s ⬝ᵥ (M s *ᵥ z s)) e' t ∧
      e' / 2 + L / 2 * (z t ⬝ᵥ (W *ᵥ z t)) + z t ⬝ᵥ (K *ᵥ z t) = z t ⬝ᵥ b := by
  have hD := hasDerivAt_moving_matrix_energy (M' := (-L) • W)
    (fun i j => by simpa only [Matrix.smul_apply, smul_eq_mul] using hM i j) hz hsym
  refine ⟨_, hD, ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hEq, dotProduct_add]
  ring

/-- The finite tilted Galerkin system attains its initial trace and satisfies
the moving-pivot energy identity almost everywhere. The stiffness matrix
represents the chosen spatial form on the test basis. -/
theorem exists_expTilt_galerkin_energy_curve [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (factor : Ω → ℝ) (basis : ι → Ω → ℝ)
    (hfactor : AEStronglyMeasurable factor μ) (hbasis : ∀ i, AEStronglyMeasurable (basis i) μ)
    (hpos : ∀ᵐ ω ∂μ, 0 ≤ factor ω) {a L T upper : ℝ} (hT : 0 ≤ T)
    (htilt : ∀ t ∈ Icc 0 T, a - L * t < upper)
    (h₀ : ∀ i j, Integrable (fun ω => Real.exp (upper * factor ω) * (basis i ω * basis j ω)) μ)
    (h₁ : ∀ i j, Integrable (fun ω => Real.exp (upper * factor ω) * (factor ω * (basis i ω * basis j ω))) μ)
    (hindependent : ∀ x : ι → ℝ, (fun ω => ∑ i, x i * basis i ω) =ᵐ[μ] 0 → x = 0)
    (stiffness : C(Icc (0 : ℝ) T, Matrix ι ι ℝ))
    (source : ℝ → ι → ℝ) (hsource : IntervalIntegrable source volume 0 T) (initial : ι → ℝ) :
    ∃ z : C(Icc (0 : ℝ) T, ι → ℝ),
      z ⟨0, le_rfl, hT⟩ = initial ∧
      let path (t : ℝ) := z (projIcc 0 T hT t)
      let W (t : ℝ) := weightedMassMatrix μ
        (fun ω => Real.exp ((a - L * t) * factor ω) * factor ω) basis
      ∀ᵐ t, t ∈ Ioo (0 : ℝ) T → ∃ e',
        HasDerivAt (fun s => path s ⬝ᵥ (expTiltMass μ factor basis a L s *ᵥ path s)) e' t ∧
        e' / 2 + L / 2 * (path t ⬝ᵥ (W t *ᵥ path t)) +
          path t ⬝ᵥ (stiffness (projIcc 0 T hT t) *ᵥ path t) = path t ⬝ᵥ source t := by
  obtain ⟨mass, hmass⟩ := exists_expTiltMass_continuousMap μ factor basis hfactor hbasis hpos
    htilt h₀ h₁ hindependent
  obtain ⟨z, ⟨_, htrace, hDiff⟩, _⟩ :=
    exists_unique_galerkin_mass_curve hT mass stiffness (fun t => (hmass t).2) source hsource initial
  refine ⟨z, htrace, ?_⟩
  dsimp only
  filter_upwards [hDiff] with t ht htime
  obtain ⟨dz, hz, hEq⟩ := ht htime
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self htime
  have hmass' : mass (projIcc 0 T hT t) = expTiltMass μ factor basis a L t := by
    rw [projIcc_of_mem hT ht']
    exact (hmass ⟨t, ht'⟩).1
  rw [hmass'] at hEq
  refine moving_matrix_energy_balance (fun i j => ?_) hz
    (weightedMassMatrix_transpose μ _ _) hEq
  simpa only [weightedMassMatrix, mul_assoc] using
    hasDerivAt_expTiltMass_entry μ hfactor hbasis hpos (htilt t ht') i j (h₀ i j) (h₁ i j)

end Energy

end DufetelleMath.Analysis

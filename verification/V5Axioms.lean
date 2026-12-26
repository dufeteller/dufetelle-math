import LSV.Calibration.V5

/-! Audit all declarations in the new modules and exercise the public API. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let modules := env.allImportedModuleNames
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut modCount : Nat := 0
  for h : i in [:modules.size] do
    if (`LSV.Calibration.V5).isPrefixOf modules[i] then
      modCount := modCount + 1
      for info in env.header.moduleData[i]!.constants do
        count := count + 1
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom {info.name}"
        if let .thmInfo _ := info then
          thms := thms + 1
        for dependency in ← collectAxioms info.name do
          unless allowed.contains dependency do
            throwError "{info.name} uses an unexpected axiom {dependency}"
  if thms == 0 then throwError "No V5 proofs loaded"
  logInfo m!"Audited {count} declarations including {thms} theorems in {modCount} V5 modules"

open MeasureTheory LSV LSV.Calibration.V5
set_option autoImplicit false

#print axioms LSV.Calibration.V5.Bounds.normalized_powers
#print axioms LSV.Calibration.V5.multiscale_comparison
#print axioms LSV.Calibration.V5.score_cover
#print axioms LSV.Calibration.V5.ScoreBands.summation
#print axioms LSV.Calibration.V5.Bounds.coefficient_control
#print axioms LSV.Calibration.V5.Problem.gap
#print axioms LSV.Calibration.V5.Stage.optimality
#print axioms LSV.Calibration.V5.Stage.coercivity
#print axioms LSV.Calibration.V5.Stage.continuous_solution
#print axioms LSV.Calibration.V5.Start.entry
#print axioms LSV.Calibration.V5.weighted_dissipation
#print axioms LSV.Calibration.V5.unweighted_scores
#print axioms LSV.Calibration.V5.log_slope
#print axioms LSV.Calibration.V5.oscillation_limit
#print axioms LSV.Calibration.V5.restore_conditional
#print axioms LSV.Calibration.V5.Logarithmic.powers
#print axioms LSV.Calibration.V5.Logarithmic.potential
#print axioms LSV.Calibration.V5.Logarithmic.scale_test
#print axioms LSV.Calibration.V5.Logarithmic.bounds
#print axioms LSV.Calibration.V5.Logarithmic.exponents
#print axioms LSV.Calibration.V5.Logarithmic.admissible_scale
#print axioms LSV.Calibration.V5.Logarithmic.initial
#print axioms LSV.Calibration.V5.Logarithmic.tail_second

example {d : Data} {P : Potential d} {D : Directions d} (B : Bounds P D)
    (h : B.betaMax = ((2 : ℝ) : WithTop ℝ)) {r : ℝ} :
    B.Allows r ↔ 1 < r ∧ r < 4/3 := by
  rw [Bounds.allows_finite h]
  norm_num

example : ¬ ∃ r : ℝ, r < 1 ∧ ∀ y > 0, |Logarithmic.rho y| ≤ r := by
  rintro ⟨r,hr,h⟩
  obtain ⟨y,hy,hh⟩ := Logarithmic.no_uniform_gap hr
  exact hh.not_ge (h y hy)

#print axioms LSV.Calibration.V5.scalar_score_bands
#print axioms LSV.Calibration.V5.strip_log_limit
#print axioms LSV.Interval.calibrated_weak_existence_log_moment
#print axioms LSV.Calibration.V5.calibrated_weak_rescaling
#print axioms LSV.Calibration.V5.calibrated_strong_rescaling
#print axioms LSV.Calibration.V5.relative_existence
#print axioms LSV.Calibration.V5.Restored.physical

/-- The discontinuous factor from Remark 2 applies to every admissible
interval model. This checks only the common rescaling of the variance. -/
theorem discontinuous_rescaling {d : Interval.Model} {P : Interval.Potential d}
    {D : Interval.Directions d} (A : Interval.Target d) (B : Interval.Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ)
    (ha : Interval.Autonomous d) (hu : Interval.FactorUnique d) :
    ∃ S : Interval.CalibratedSolution A B μ, Interval.Selected S ∧
      Interval.StronglyRealizable.{0} S ∧ Restored.{0} Logarithmic.scale S := by
  obtain ⟨S,hs,hg,h⟩ := calibrated_strong_rescaling.{0} A B μ hμ ha hu
  exact ⟨S,hs,hg,h _ (Logarithmic.scale.admissible_of_bounded Logarithmic.scale_bound S)⟩

#print axioms discontinuous_rescaling

#print axioms LSV.Calibration.V5.finite_rank_local
#print axioms LSV.Calibration.V5.Stage.generator_eq
#print axioms LSV.Calibration.V5.Stage.Projection.entry
#print axioms LSV.Calibration.V5.scalar_path
#print axioms LSV.Calibration.V5.bounded_evolution

/-- Exercise the finite system outside the class with a uniform gap and
a quadratic Lyapunov function, on the actual initial measure of Remark 2. -/
theorem logarithmic_local {T : ℝ} (hT : 0 < T) {ι : Type} [Fintype ι]
    (φ : ι → smoothCompactTests) (L ε : ℝ)
    (hL : ((Logarithmic.potential hT).rate + 4*(Logarithmic.potential hT).alpha)*T^2 ≤ L)
    (hε : 0 < ε) :
    let d := Logarithmic.data hT
    let A := finiteStage (Logarithmic.potential hT) φ L hL
    ∃ (Z : Coupling d Logarithmic.initialLaw (PriceSpace d))
      (J : A.Projection Z ε) (m : ℝ → ι → ℝ) (b : ℝ),
      PriceEquation d.a T Z.Q ∧ 0 < b ∧ b ≤ T ∧ Continuous m ∧
      m 0 = A.initial Logarithmic.initialLaw ∧ J.Solves φ m b := by
  obtain ⟨Z,hZ,h⟩ := finite_rank_local (Logarithmic.target hT)
    (Logarithmic.bounds hT) (Logarithmic.initial hT)
  obtain ⟨J,m,b,hb,hm,h₀,he,_⟩ := h ι φ L hL ε hε
  exact ⟨Z,J,m,b,hZ,hb.1,hb.2,hm,h₀,he⟩

#print axioms logarithmic_local

#print axioms LSV.Calibration.V5.PriceEquation.density
#print axioms LSV.Calibration.V5.Elliptic.score_density
#print axioms LSV.Calibration.V5.Elliptic.kernel
#print axioms LSV.Calibration.V5.Target.scalar_law
#print axioms LSV.Calibration.V5.Target.price_density

/-- A uniformly elliptic Lipschitz target with a corner at zero. -/
theorem corner_kernel {T : ℝ} (hT : 0 < T) :
    HasPositiveGaussianScalarKernel (fun z => 1 + min |z.2| 1) T := by
  let H : Elliptic (fun z => 1 + min |z.2| 1) T := {
    lo := 1
    hi := 2
    K := 1
    positive := zero_lt_one
    measurable := by fun_prop
    bounds := by
      intro _ _ x
      exact ⟨le_add_of_nonneg_right (le_min (abs_nonneg _) zero_le_one),
        by linarith [min_le_right |x| (1:ℝ)]⟩
    lip := by
      intro _ _
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [NNReal.coe_one,one_mul,Real.dist_eq,add_sub_add_left_eq_sub]
      have h := abs_abs_sub_abs_le_abs_sub x y
      simp only [min_def]
      split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [(abs_le.mp h).1,(abs_le.mp h).2,abs_nonneg (x-y)] }
  exact H.kernel hT.le

#print axioms corner_kernel

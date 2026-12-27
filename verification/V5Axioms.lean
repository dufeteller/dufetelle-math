/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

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

#print axioms LSV.Calibration.V5.Elliptic.scores
#print axioms LSV.Calibration.V5.Target.scalar_proposition
#print axioms LSV.Calibration.V5.weak_existence
#print axioms LSV.Calibration.V5.strong_existence
#print axioms LSV.Calibration.V5.Bounds.normalized_powers
#print axioms LSV.Calibration.V5.multiscale_comparison
#print axioms LSV.Calibration.V5.score_cover
#print axioms LSV.Calibration.V5.Parabolic.Flow.caccioppoli
#print axioms LSV.Calibration.V5.Parabolic.oscillation_step
#print axioms LSV.Calibration.V5.Parabolic.bmo
#print axioms LSV.Calibration.V5.Parabolic.john_nirenberg
#print axioms LSV.Calibration.V5.Parabolic.interior_gradient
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

#print axioms LSV.Calibration.V5.Bounds.integrated_dissipation
#print axioms LSV.Calibration.V5.Band.evolution
#print axioms LSV.Calibration.V5.Stage.Projection.initial_budget
#print axioms LSV.Calibration.V5.finite_rank_global
#print axioms LSV.Calibration.V5.finite_rank_global_smooth
#print axioms LSV.Calibration.V5.ScoreData.uniform_powers

/- Test the global construction with the factor, scale and singular law
of Remark 2. Only the price variance is replaced by the constant one. -/
namespace ConstantPriceTest
noncomputable section

open Logarithmic
variable {T : ℝ} (hT : 0 < T)

def model : Data := { data hT with a := fun _ => 1, ma := measurable_const }

def target : Target (model hT) where
  amin := 1
  amax := 1
  K := 0
  amin_pos := one_pos
  bounds := fun _ _ _ => ⟨le_rfl,le_rfl⟩
  lip := by simp [model]

def second : SecondDerivative (model hT) where
  ax := fun _ => 0
  axx := fun _ => 0
  K := 0
  mx := measurable_const
  mxx := measurable_const
  sections := by
    refine ae_of_all _ fun _ => ⟨?_,?_,ae_of_all _ fun _ => by simp⟩
    · exact Interval.SectionDerivative.smooth_line contDiff_const fun _ => hasDerivAt_const _ _
    · exact Interval.SectionDerivative.smooth_line contDiff_const fun _ => hasDerivAt_const _ _

def pot : Potential (model hT) :=
  let p := potential hT
  ⟨p.U,p.Ut,p.Uy,p.Uyy,p.R,p.mU,p.mt,p.my,p.myy,p.mR,p.continuous,p.dt,p.dy,p.dyy,p.C,
    p.C_pos,p.lower,p.upper,p.drift,p.proper,p.rate,p.rate_pos,p.G,p.integrable,p.majorant,
    p.alpha,p.alpha_pos,p.envelope⟩

def dirs : Directions (model hT) :=
  let f := directions hT
  ⟨f.l,f.aY,f.kY,f.ml,f.maY,f.mkY,f.logV,f.factor⟩

def control : Bounds (pot hT) (dirs hT) :=
  let b := bounds hT
  ⟨b.h,b.betaMax,b.one_lt,b.lt_max,b.C,b.positive,b.growth,b.entropy,b.powers⟩

theorem global_moments :
    ∃ (Z : Coupling (model hT) initialLaw (PriceSpace (model hT))) (L : ℝ)
      (hl : ((pot hT).rate + 4*(pot hT).alpha)*T^2 ≤ L),
      ∀ (ι : Type) [Fintype ι] (φ : ι → smoothCompactTests) (ε : ℝ), 0 < ε →
        let A := finiteStage (pot hT) φ L hl
        ∃ (J : A.Projection Z ε) (m : ℝ → ι → ℝ),
          Continuous m ∧ m 0 = A.initial initialLaw ∧ J.Solves φ m T := by
  have hμ : (pot hT).Initial initialLaw := initial hT
  obtain ⟨Z,_,L,_,_,h⟩ := finite_rank_global_smooth (target hT) (second hT) (control hT) hμ
  obtain ⟨hl,k⟩ := h L le_rfl
  refine ⟨Z,L,hl,fun ι inst φ ε hε => ?_⟩
  obtain ⟨J,m,hm,h₀,he,_⟩ := k ι φ ε hε
  exact ⟨J,m,hm,h₀,he⟩

#print axioms global_moments

/-- The selected plane law and the physical scale on the same example. -/
theorem joint :
    ∃ (Q : ℝ → ProbabilityMeasure ℝ) (p : Interval.Cylinder → ℝ)
      (ν : ℝ → ProbabilityMeasure (ℝ × ℝ)),
      Equation (target hT) (control hT) initialLaw Q p ν ∧
      (control hT).ScaleIntegrable Q ∧ Measurable ((model hT).physical p) ∧
      ∀ z, 0 < (model hT).physical p z := by
  have hμ : (pot hT).Initial initialLaw := initial hT
  obtain ⟨Q,p,ν,_,E,_⟩ := equation_exists_smooth (target hT) (second hT) (control hT) hμ
  exact ⟨Q,p,ν,E,admissible_scale hT Q,E.physical_borel⟩

#print axioms joint
#print axioms Sequence.compactness
#print axioms DensityLimit.generator_fluxes
#print axioms equation_exists
#print axioms equation_exists_smooth
#print axioms Equation.physical_conditional

/-- The nonuniform correlation example with the constant scalar target now
reaches both Itô equations and the whole range of (14). -/
theorem paths :
    ∃ (Q : ℝ → ProbabilityMeasure ℝ)
      (S : Solution (target hT) (control hT) initialLaw Q), S.Calibrated :=
  weak_smooth (target hT) (second hT) (control hT) (initial hT)
    (fun Z _ => admissible_scale hT Z.Q)

#print axioms Sequence.Limit.log_regular
#print axioms selected_smooth
theorem strong (hu : FactorUnique (model hT) initialLaw) :
    ∃ (Q : ℝ → ProbabilityMeasure ℝ)
      (S : Solution (target hT) (control hT) initialLaw Q),
      Selected S ∧ S.Calibrated ∧ StronglyRealizable.{0} S :=
  strong_smooth (target hT) (second hT) (control hT) (initial hT)
    (fun Z _ => admissible_scale hT Z.Q) (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩) hu

#print axioms strong
#print axioms strong_of_score
#print axioms strong_smooth
#print axioms pointwise_rotation
#print axioms Selected.same_law_unique
#print axioms paths
#print axioms weak_of_score
#print axioms weak_smooth
#print axioms Solution.density
#print axioms Sequence.plane_sobolev

end
end ConstantPriceTest

example {m M L B : ℝ} (hm : 0 < m) :
    ∃ D : ℝ, 0 < D ∧ ∀ {U : Parabolic.Flow} {A : Parabolic.Field},
      Parabolic.Controlled m M L B U A → 0 < B →
      (∫ w in Parabolic.cylinder (1/4), |U.g w|^(6:ℝ)) ≤ D*B^(6:ℝ) := by
  obtain ⟨D,hD,H⟩ := Parabolic.interior_gradient hm M L (by norm_num : (1:ℝ) ≤ 6)
  exact ⟨D,hD,fun h => H h⟩

#print axioms LSV.Calibration.V5.Multiplicative.existence
#print axioms LSV.Calibration.V5.LocalFactorBounds.unique
#print axioms LSV.Calibration.V5.Logarithmic.strong

open LSV.Calibration.V5.Logarithmic in
theorem corner_strong.{u} {T : ℝ} (hT : 0 < T) :
    ∃ S : Solution (target hT) (bounds hT) initialLaw ((target hT).prices initialLaw),
      S.Calibrated ∧ StronglyRealizable.{u} S ∧
        ∀ δ r : ℝ, 0 < δ → 1 < r → r < 4/3 →
          Interval.Sobolev (data hT).scalarModel ((data hT).scalarModel.extended S.p) δ r := by
  obtain ⟨S,_,he,hs⟩ := Logarithmic.strong.{u} hT
  exact ⟨S,he,hs,fun _ _ hδ hr hr' => S.regular hδ ((exponents hT).mpr ⟨hr,hr'⟩)⟩

#print axioms corner_strong

#print axioms LSV.Calibration.V5.quartic_scale
#print axioms LSV.Calibration.V5.graph_singular

#print axioms LSV.Calibration.V5.Elliptic.uniform_scores

#print axioms LSV.Calibration.V5.Solution.call_integrable
#print axioms LSV.Calibration.V5.Solution.call_price
#print axioms LSV.Calibration.V5.Solution.same_calls
#print axioms LSV.Calibration.V5.SABR.existence

example (H : SABR.Inputs) (A : Target (SABR.data H)) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hi : Interval.Multiplicative.Initial μ 8) :
    ∃ (B : Bounds (SABR.potential H (m := 8) (by norm_num)) (SABR.directions H))
      (S : Solution A B μ (A.prices μ)),
      StronglyRealizable.{0} S ∧ B.Allows (5/4) ∧ S.Calibrated := by
  obtain ⟨B,hB,S,_,hc,hs⟩ := SABR.existence.{0} H (by norm_num : (4:ℝ) < 8) A μ hi
  exact ⟨B,S,hs,(hB _).mpr (by norm_num),hc⟩

#print axioms LSV.Calibration.V5.CIRLoading.Orders.existence
#print axioms LSV.Calibration.V5.CIRLoading.deterministic
#print axioms LSV.Calibration.V5.CIRLoading.transformed_diffusion
#print axioms LSV.Calibration.V5.CIRLoading.parameters

example (H : CIRLoading.Inputs) (A : Target (CIRLoading.data H))
    (hf : 1 < CIRLoading.index H) :
    ∃ (O : CIRLoading.Orders H) (B : Bounds O.potential (CIRLoading.directions H))
      (S : Solution A B (⟨Measure.dirac (0,1),inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))
        (A.prices ⟨Measure.dirac (0,1),inferInstance⟩)),
      Selected S ∧ S.Calibrated ∧ StronglyRealizable.{0} S := by
  apply CIRLoading.deterministic H A _ hf (y := 1) one_pos
  · exact (ae_dirac_iff (by measurability)).mpr rfl
  · exact integrable_dirac (by simp)

#print axioms LSV.Calibration.V5.Bergomi.existence
#print axioms LSV.Calibration.V5.Bergomi.scale_eq
#print axioms LSV.Calibration.V5.Bergomi.unleveraged

example (H : Bergomi.Inputs) (A : Target (Bergomi.data H)) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hs : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), w.2 = 0)
    (hx : Integrable (fun w => Real.exp w.1) (μ : Measure (ℝ × ℝ))) :
    ∃ (B : Bounds (Bergomi.potential H (show 0 < 4*H.γ by linarith [H.hg]))
      (Bergomi.directions H)) (S : Solution A B μ (A.prices μ)),
      StronglyRealizable.{0} S ∧ B.Allows (5/4) ∧ S.Calibrated := by
  obtain ⟨B,hB,S,_,hc,h⟩ := Bergomi.existence.{0} H
    (by linarith [H.hg] : 2*H.γ < 4*H.γ) A μ hs hx
  have he : Bergomi.endpoint H (4*H.γ) = 2 := by
    have := H.hg
    unfold Bergomi.endpoint
    field_simp
    ring
  exact ⟨B,S,h,(hB _).mpr (by rw [he]; norm_num),hc⟩

#print axioms LSV.Calibration.V5.Jacobi.Orders.existence
#print axioms LSV.Calibration.V5.Jacobi.deterministic
#print axioms LSV.Calibration.V5.Jacobi.orthogonal
#print axioms LSV.Calibration.V5.Jacobi.action

example (H : Jacobi.Inputs) (A : Target (Jacobi.data H))
    (hl : 1 < Jacobi.index H (Jacobi.L H H.θ)) (hr : 1 < Jacobi.index H (Jacobi.R H H.θ)) :
    ∃ (O : Jacobi.Orders H) (B : Bounds O.potential (Jacobi.directions H))
      (S : Solution A B (⟨Measure.dirac (0,H.θ),inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))
        (A.prices ⟨Measure.dirac (0,H.θ),inferInstance⟩)),
      Selected S ∧ S.Calibrated ∧ StronglyRealizable.{0} S := by
  apply Jacobi.deterministic H A _ hl hr (y := H.θ) ⟨H.left,H.right⟩
  · exact (ae_dirac_iff (by measurability)).mpr rfl
  · exact integrable_dirac (by simp)

#print axioms LSV.Calibration.V5.Solution.moment
#print axioms LSV.Calibration.V5.Solution.fixedMean_conditional
#print axioms LSV.Calibration.V5.Solution.fixedMean_agrees
#print axioms LSV.Calibration.V5.CIRLoading.Orders.heston_finite
#print axioms LSV.Calibration.V5.SABR.finite
#print axioms LSV.Calibration.V5.Jacobi.Orders.finite
#print axioms LSV.Calibration.V5.Bergomi.finite

example {d : Data} {P : Potential d} {D : Directions d} {B : Bounds P D}
    {H : Target d} {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
    (S : Solution H B μ Q) (hi : Integrable (fun z => d.V (0,z)) (μ : Measure (ℝ × ℝ))) :
    Integrable (fun z => S.fixedMean (0,(Solution.observe d 0 z).1)) (S.law : Measure _) :=
  (S.fixedMean_conditional (Set.left_mem_Icc.mpr d.T_pos.le) (S.initial_finite.mpr hi)).1

#print axioms LSV.Calibration.V5.Bergomi.gaussian
#print axioms LSV.Calibration.V5.Bergomi.input_mean
#print axioms LSV.Calibration.V5.Bergomi.forward_curve
#print axioms LSV.Calibration.V5.Solution.expected_variance

example (H : Bergomi.Inputs) {P : Potential (Bergomi.data H)}
    {D : Directions (Bergomi.data H)} {A : Target (Bergomi.data H)}
    {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
    (S : Solution A B μ Q) (hs : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), w.2 = 0)
    (t : Set.Icc (0:ℝ) (Bergomi.data H).T) :
    (∫ z, Bergomi.input H t z ∂S.law.toMeasure) = H.ξ t :=
  Bergomi.input_mean S hs t

#print axioms LSV.Calibration.V5.Jacobi.Orders.both_drivers
#print axioms LSV.Calibration.V5.Jacobi.original
#print axioms LSV.Calibration.V5.FactorDrivers.strongly_realizable

example (H : Jacobi.Inputs) (O : Jacobi.Orders H) (A : Target (Jacobi.data H))
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hi : O.Initial μ) :
    ∃ (B : Bounds O.potential (Jacobi.directions H)) (S : Solution A B μ (A.prices μ)),
      S.Calibrated ∧ FactorDrivers.StronglyRealizable.{0} S := by
  obtain ⟨B,_,S,_,hc,_,h⟩ := O.both_drivers.{0} A μ hi
  exact ⟨B,S,hc,h⟩

#print axioms LSV.Calibration.V5.CIRLoading.Orders.reciprocal_existence
#print axioms LSV.Calibration.V5.CIRLoading.three_halves
#print axioms LSV.Calibration.V5.CIRLoading.exact_reciprocal
#print axioms LSV.Calibration.V5.CIRLoading.signed_price

example (H : CIRLoading.Inputs) (O : CIRLoading.Orders H) (hz : H.g₁ = 0)
    (A : Target (CIRLoading.data H)) (μ : ProbabilityMeasure (ℝ × ℝ)) (hi : O.Initial μ) :
    ∃ (B : Bounds O.potential (CIRLoading.directions H)) (S : Solution A B μ (A.prices μ)),
      S.Calibrated ∧ CIRLoading.Strong3.{0} S := by
  obtain ⟨B,_,S,_,hc,_,h⟩ := O.reciprocal_existence.{0} hz A μ hi
  exact ⟨B,S,hc,h⟩

#print axioms LSV.Calibration.V5.CIRLoading.canonical3
#print axioms LSV.Calibration.V5.CIRLoading.occupation3
#print axioms LSV.Calibration.V5.CIRLoading.regular3
#print axioms LSV.Calibration.V5.CIRLoading.Change.transport

example (H : CIRLoading.Inputs) (O : CIRLoading.Orders H) (hz : H.g₁ = 0)
    (A : Target (CIRLoading.data H)) (μ : ProbabilityMeasure (ℝ × ℝ)) (hi : O.Initial μ) :
    ∃ (B : Bounds O.potential (CIRLoading.directions H)) (S : Solution A B μ (A.prices μ)),
      CIRLoading.Strong3.{0} S ∧ ∀ δ r : ℝ, 0 < δ → 1 < r →
        r < 2*O.endpoint/(1+O.endpoint) →
        CIRLoading.Change.LocalSobolev ((CIRLoading.data H).scalarModel.late δ) r
          (CIRLoading.density3 S) := by
  obtain ⟨B,hB,S,_,_,_,h⟩ := O.reciprocal_existence.{0} hz A μ hi
  exact ⟨B,S,h,fun _ r hd hr hu => CIRLoading.regular3 S hz hd ((hB r).mpr ⟨hr,hu⟩)⟩

#print axioms LSV.Calibration.V5.CIRLoading.Orders.from_reciprocal
#print axioms LSV.Calibration.V5.CIRLoading.start3
#print axioms LSV.Calibration.V5.CIRLoading.Inputs3.coefficients
#print axioms LSV.Calibration.V5.CIRLoading.Inputs3.deterministic
#print axioms LSV.Calibration.V5.CIRLoading.on_price_inputs

example (C : CIRLoading.Inputs3) (A : Target (CIRLoading.data C.inputs)) :
    let μ : ProbabilityMeasure (ℝ × ℝ) := ⟨Measure.dirac (0,1),inferInstance⟩
    let ν := CIRLoading.toCIR (H := C.inputs) C.hg μ
    ∃ (O : CIRLoading.Orders C.inputs) (B : Bounds O.potential (CIRLoading.directions C.inputs))
      (S : Solution A B ν (A.prices ν)),
      Selected S ∧ S.Calibrated ∧ CIRLoading.StrongPrice3.{0} S ∧ CIRLoading.Strong3.{0} S := by
  apply C.deterministic.{0} A _ (v := 1) one_pos
  · exact (ae_dirac_iff (by measurability)).mpr rfl
  · exact integrable_dirac (by simp)

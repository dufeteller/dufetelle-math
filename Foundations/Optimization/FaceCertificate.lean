import Foundations.Optimization.RationalCertificate

/-!
# Exact certificates for forced face constraints

An unused row contains the antecedent coefficients before it is activated.
The submitted dual must prove that the corresponding consequent is at
most zero on the current region. A physical vector satisfying the
strict implication then satisfies the activated zero constraint.
-/

namespace DufetelleMath.Optimization

/-- A forced-face certificate names an unused row and proves a bound on a consequent. -/
structure FaceCertificate (I J : Type*) where
  row : I
  consequent : J → ℚ
  dual : UpperCertificate I ℚ

namespace LinearProblem

variable {I J : Type*} [DecidableEq I]

/-- Activate the reserved row as an equality to zero. -/
def activateFace (p : LinearProblem I J ℚ) (face : FaceCertificate I J) : LinearProblem I J ℚ :=
  { p with rows := fun i => if i = face.row then ⟨some 0, some 0⟩ else p.rows i }

/-- Activate all reserved rows in the submitted order. -/
def activateFaces (p : LinearProblem I J ℚ) : List (FaceCertificate I J) → LinearProblem I J ℚ
  | [] => p
  | face :: rest => (p.activateFace face).activateFaces rest

variable [Fintype I] [Fintype J]

/-- Validate the reserved row and the upper bound of zero on the consequent. -/
def verifyFace (p : LinearProblem I J ℚ) (face : FaceCertificate I J) : Bool :=
  (p.rows face.row).lower.isNone && (p.rows face.row).upper.isNone &&
    ({ p with objective := face.consequent } : LinearProblem I J ℚ).verifyUpper face.dual 0

/-- Verify a sequence, using exactly the rows proved active at each step. -/
def verifyFaces (p : LinearProblem I J ℚ) : List (FaceCertificate I J) → Bool
  | [] => true
  | face :: rest => p.verifyFace face && (p.activateFace face).verifyFaces rest

/-- The nonnegative antecedent and its physical implication hold at a point. -/
def RespectsFace (p : LinearProblem I J ℚ) (face : FaceCertificate I J) (x : J → ℝ) : Prop :=
  let v := multiply p.toReal.matrix x face.row
  0 ≤ v ∧ (0 < v → 0 < dot (fun j => (face.consequent j : ℝ)) x)

theorem verifyFace_sound_real {p : LinearProblem I J ℚ} {face : FaceCertificate I J}
    (hc : p.verifyFace face = true) {x : J → ℝ}
    (hx : p.toReal.Feasible x) (hface : p.RespectsFace face x) :
    (p.activateFace face).toReal.Feasible x := by
  have hdual := (Bool.and_eq_true_iff.mp hc).2
  have hzero := ({ p with objective := face.consequent } : LinearProblem I J ℚ).verifyUpper_sound_real
    hdual hx
  have hupper : dot (fun j => (face.consequent j : ℝ)) x ≤ 0 := by
    simpa [toReal] using hzero
  have hz : multiply p.toReal.matrix x face.row = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) hface.1
    have hpos' := hface.2 hpos
    exact (not_lt_of_ge hupper) hpos'
  refine ⟨hx.1, ?_, hx.2.2⟩
  intro i
  by_cases hi : i = face.row
  · subst i
    change (if face.row = face.row then (⟨some 0, some 0⟩ : Interval ℚ)
      else p.rows face.row).toReal.Contains
      (multiply p.toReal.matrix x face.row)
    simp [hz, Interval.toReal, Interval.Contains]
  · simpa only [activateFace, toReal, ite_eq_right hi] using hx.2.1 i

/-- Every respected physical implication makes a verified sequence of faces sound. -/
theorem verifyFaces_sound_real {p : LinearProblem I J ℚ} {faces : List (FaceCertificate I J)}
    (hc : p.verifyFaces faces = true) {x : J → ℝ} (hx : p.toReal.Feasible x)
    (hfaces : ∀ face ∈ faces, p.RespectsFace face x) :
    (p.activateFaces faces).toReal.Feasible x := by
  induction faces generalizing p with
  | nil => exact hx
  | cons face rest ih =>
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hc
    exact ih htail (verifyFace_sound_real hhead hx (hfaces face (by simp)))
      (fun r hr => hfaces r (by simp [hr]))

/-- After certified face removals, an accepted dual applies to every original
physical point satisfying the corresponding strict implications. -/
theorem verifyUpper_after_faces_sound_real {p : LinearProblem I J ℚ}
    {faces : List (FaceCertificate I J)} (hfaces : p.verifyFaces faces = true)
    {certificate : UpperCertificate I ℚ} {bound : ℚ}
    (hupper : (p.activateFaces faces).verifyUpper certificate bound = true)
    {x : J → ℝ} (hx : p.toReal.Feasible x)
    (hphysical : ∀ face ∈ faces, p.RespectsFace face x) :
    dot p.toReal.objective x ≤ (bound : ℝ) := by
  have heq : ∀ (steps : List (FaceCertificate I J)) (q : LinearProblem I J ℚ),
      (q.activateFaces steps).objective = q.objective := by
    intro steps
    induction steps with
    | nil => intro q; rfl
    | cons step rest ih => intro q; exact ih (q.activateFace step)
  simpa only [toReal, heq] using
    (p.activateFaces faces).verifyUpper_sound_real hupper (verifyFaces_sound_real hfaces hx hphysical)

end LinearProblem

end DufetelleMath.Optimization

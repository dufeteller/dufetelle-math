import Foundations.Optimization.FaceCertificate
import Mathlib.Data.Fin.VecNotation

/-!
# Exact replay of the V13 locked market face certificates

The coefficients, four submitted face duals and both objective duals come
from `transport_v13.py`, `faces_v13.py` and `faces_v13.json`.
The SHA-256 of the original JSON is
`b4bbb773036a7a7641a933c499e558351618a084bb352245930d1a519e60df06`.
The four future equality rows are present initially without side bounds.
-/

namespace DufetelleMath.Examples.V13LockedFaces

open DufetelleMath.Optimization

private def sparse {n : ℕ} (entries : List (Fin n × ℚ)) (i : Fin n) : ℚ :=
  (entries.lookup i).getD 0

def problem : LinearProblem (Fin 19) (Fin 16) ℚ where
  matrix i := sparse ((![
    [(0, 1), (1, 1)],
    [(2, 1), (3, 1)],
    [(2, -1)],
    [(0, -1), (2, 1)],
    [(1, 1), (3, -1)],
    [(0, 1), (2, -1)],
    [(4, 1)],
    [(4, -1), (8, 1), (12, 1)],
    [(5, -1), (9, 1), (13, 1)],
    [(6, -1), (10, 1), (14, 1)],
    [(7, -1), (11, 1), (15, 1)],
    [(0, -1), (8, 1), (9, 1), (10, 1)],
    [(2, -1), (9, 1), (10, 1), (11, 1)],
    [(1, -1), (12, 1), (13, 1), (14, 1)],
    [(3, -1), (13, 1), (14, 1), (15, 1)],
    [(0, 1)],
    [(9, 1)],
    [(11, 1)],
    [(13, 1)]] : Fin 19 → List (Fin 16 × ℚ)) i)
  rows := ![
    ⟨some 1, some 1⟩,
    ⟨some 1, some 1⟩,
    ⟨none, some 0⟩,
    ⟨none, some 0⟩,
    ⟨none, some 0⟩,
    ⟨some 0, some 0⟩,
    ⟨some 0, some 0⟩,
    ⟨some 0, some 0⟩,
    ⟨some 0, some 0⟩,
    ⟨some 0, some 0⟩,
    ⟨some 0, some 0⟩,
    ⟨some 0, some 0⟩,
    ⟨some 0, some 0⟩,
    ⟨some 0, some 0⟩,
    ⟨some 0, some 0⟩,
    ⟨none, none⟩,
    ⟨none, none⟩,
    ⟨none, none⟩,
    ⟨none, none⟩]
  objective := sparse [(8, 1), (9, 1), (12, 1), (13, 1)]
  massBudget := 6

private def dual (multipliers : List (Fin 19 × ℚ)) (cap : Fin 19 → ℚ) :
    UpperCertificate (Fin 19) ℚ :=
  ⟨sparse multipliers, cap, 0⟩

private def face (row : Fin 19) (target : List (Fin 16 × ℚ))
    (multipliers : List (Fin 19 × ℚ)) : FaceCertificate (Fin 19) (Fin 16) :=
  ⟨row, sparse target, dual multipliers (fun _ => 0)⟩

def faces : List (FaceCertificate (Fin 19) (Fin 16)) := [
  face 15 [(0, 1), (2, -1)] [(5, 1)],
  face 16 [(8, 1)] [(11, 1), (15, 1)],
  face 17 [(10, 1)] [(11, 1), (15, 1), (16, -1)],
  face 18 [(12, 1)] [(5, -1), (6, 1), (7, 1), (11, -1), (12, 1), (17, -1)]]

def naiveDual : UpperCertificate (Fin 19) ℚ := dual [(0, 1), (9, -1), (11, 1), (13, 1)] (sparse [(0, 1)])

def finalDual : UpperCertificate (Fin 19) ℚ := dual [(6, 1), (7, 1), (16, 1), (18, 1)] (fun _ => 0)

/-- This artificial optimizer places mass at the left limit of the threshold. -/
def relaxedWitness : Fin 16 → ℚ := sparse [(1, 1), (3, 1), (5, 1), (13, 1)]

/-- The archived atom in the columns of the reduced problem. -/
def physicalWitness : Fin 16 → ℚ := sparse [(1, 1), (3, 1), (6, 1), (14, 1)]

set_option maxRecDepth 8192 in
theorem naive_dual_verified : problem.verifyUpper naiveDual 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem four_faces_verified : problem.verifyFaces faces = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem final_dual_verified : (problem.activateFaces faces).verifyUpper finalDual 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem relaxed_witness_verified :
    problem.verifyFeasible relaxedWitness = true ∧ dot problem.objective relaxedWitness = 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem physical_witness_verified : (problem.activateFaces faces).verifyFeasible physicalWitness = true ∧
    dot problem.objective physicalWitness = 0 := by decide +kernel

set_option maxRecDepth 8192 in
example : (problem.activateFace (faces.headD (face 15 [] []))).verifyFaces faces = false := by decide +kernel

theorem physical_upper_zero {x : Fin 16 → ℝ} (hx : problem.toReal.Feasible x)
    (hface : ∀ rule ∈ faces, problem.RespectsFace rule x) :
    dot problem.toReal.objective x ≤ 0 := by
  simpa using LinearProblem.verifyUpper_after_faces_sound_real four_faces_verified final_dual_verified hx hface

end DufetelleMath.Examples.V13LockedFaces

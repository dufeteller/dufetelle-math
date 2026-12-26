import LSV.Calibration.CIR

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
    if (`LSV.Calibration.CIR).isPrefixOf modules[i] then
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
  if thms == 0 then throwError "No CIR proofs loaded"
  logInfo m!"Audited {count} declarations including {thms} theorems in {modCount} CIR modules"

open MeasureTheory LSV LSV.Calibration.CIR
set_option autoImplicit false

#print axioms LSV.Calibration.CIR.FactorEquation.transition
#print axioms LSV.Calibration.CIR.FactorEquation.inverse_moment
#print axioms LSV.Calibration.CIR.FactorEquation.small_ball
#print axioms LSV.Calibration.CIR.FactorEquation.occupation
#print axioms LSV.Calibration.CIR.FactorEquation.trace
#print axioms LSV.Calibration.CIR.Profile.score_mean
#print axioms LSV.Calibration.CIR.Profile.inverse_mean_bound
#print axioms LSV.Calibration.CIR.Profile.compensation
#print axioms LSV.Calibration.CIR.Profile.integrated_error

namespace CIRClient

def critical : Parameters := ⟨1,2,2,by norm_num,by norm_num,by norm_num⟩
def accessible : Parameters := ⟨1,1,2,by norm_num,by norm_num,by norm_num⟩

example {T t : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
    (h : FactorEquation critical T Q) (ht : t ∈ Set.Ioc 0 T) :
    ¬ Integrable (fun y => y⁻¹) (Q t : Measure ℝ) := by
  rw [(h.transition ht).inverse_first]
  norm_num [Parameters.ν,critical]

example {T t : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
    (h : FactorEquation accessible T Q) (ht : t ∈ Set.Ioc 0 T) :
    Integrable (fun y => y^(-(1/4:ℝ))) (Q t : Measure ℝ) ∧
      ¬ Integrable (fun y => y^(-(1/2:ℝ))) (Q t : Measure ℝ) := by
  rw [h.inverse_moment ht (by norm_num : (0:ℝ) ≤ 1/4),
    h.inverse_moment ht (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num [Parameters.ν,accessible]

example (P : Profile (1/2)) {r : ℝ} (hr : 0 < r) :
    P.loss r ≤ 8*r * P.edge r := by
  refine (P.compensated_approx hr).trans_eq ?_
  ring

end CIRClient

import Examples.ArchivedSPXAcquisition.February0939.Group00
import Examples.ArchivedSPXAcquisition.February0939.Group01
import Examples.ArchivedSPXAcquisition.February0939.Group02
import Examples.ArchivedSPXAcquisition.February0939.Group03
import Examples.ArchivedSPXAcquisition.February0939.Group04
import Examples.ArchivedSPXAcquisition.February0939.Observed
import Examples.ArchivedSPXSignalDiameters.February0939
import Mathlib.Tactic.FinCases

/-! Verified regret of the put request selected before seeing its quote. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal.Information.Acquisition.February0939

open Set

def requests : Fin 20 → PutRequest := ![
    Put00.request,
    Put01.request,
    Put02.request,
    Put03.request,
    Put04.request,
    Put05.request,
    Put06.request,
    Put07.request,
    Put08.request,
    Put09.request,
    Put10.request,
    Put11.request,
    Put12.request,
    Put13.request,
    Put14.request,
    Put15.request,
    Put16.request,
    Put17.request,
    Put18.request,
    Put19.request]
def widths : Fin 20 → ℚ := ![
    Put00.width,
    Put01.width,
    Put02.width,
    Put03.width,
    Put04.width,
    Put05.width,
    Put06.width,
    Put07.width,
    Put08.width,
    Put09.width,
    Put10.width,
    Put11.width,
    Put12.width,
    Put13.width,
    Put14.width,
    Put15.width,
    Put16.width,
    Put17.width,
    Put18.width,
    Put19.width]
def lowerBounds : Fin 20 → ℚ := ![
    Put00.lower,
    Put01.lower,
    Put02.lower,
    Put03.lower,
    Put04.lower,
    Put05.lower,
    Put06.lower,
    Put07.lower,
    Put08.lower,
    Put09.lower,
    Put10.lower,
    Put11.lower,
    Put12.lower,
    Put13.lower,
    Put14.lower,
    Put15.lower,
    Put16.lower,
    Put17.lower,
    Put18.lower,
    Put19.lower]
def upperBounds : Fin 20 → ℚ := ![
    Put00.upper,
    Put01.upper,
    Put02.upper,
    Put03.upper,
    Put04.upper,
    Put05.upper,
    Put06.upper,
    Put07.upper,
    Put08.upper,
    Put09.upper,
    Put10.upper,
    Put11.upper,
    Put12.upper,
    Put13.upper,
    Put14.upper,
    Put15.upper,
    Put16.upper,
    Put17.upper,
    Put18.upper,
    Put19.upper]
def chosen : Fin 20 := 4
def regret : ℚ := (174111776098722819373 / 26632914765157630314000000000000)

/-- The extra constraint concerns exactly the put selected before the reply. -/
theorem observed_is_chosen : Observed.request = requests chosen := rfl

noncomputable def diameters (i : Fin 20) : ℝ := requestDiameter first last (requests i) (widths i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem candidate_bounds (i : Fin 20) :
    diameters i ∈ Icc (lowerBounds i : ℝ) (upperBounds i : ℝ) := by
  fin_cases i
  · exact Put00.bracket
  · exact Put01.bracket
  · exact Put02.bracket
  · exact Put03.bracket
  · exact Put04.bracket
  · exact Put05.bracket
  · exact Put06.bracket
  · exact Put07.bracket
  · exact Put08.bracket
  · exact Put09.bracket
  · exact Put10.bracket
  · exact Put11.bracket
  · exact Put12.bracket
  · exact Put13.bracket
  · exact Put14.bracket
  · exact Put15.bracket
  · exact Put16.bracket
  · exact Put17.bracket
  · exact Put18.bracket
  · exact Put19.bracket

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem chosen_upper_minimal : ∀ i : Fin 20, upperBounds chosen ≤ upperBounds i := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem chosen_regret : diameters chosen - sInf (range diameters) ≤ (regret : ℝ) := by
  apply requestRegret_le diameters lowerBounds chosen (upperBounds chosen) regret (candidate_bounds chosen).2
    (fun c => (candidate_bounds c).1)
  exact (by decide +kernel : ∀ i : Fin 20, upperBounds chosen - lowerBounds i ≤ regret)

/-- The selected request's regret is strictly below one millionth of a basis point. -/
theorem regret_lt_millionth_basis_point : diameters chosen - sInf (range diameters) < 1 / 10^10 := by
  refine chosen_regret.trans_lt ?_
  norm_num [regret]

/-- The worst price diameter with the retained quotes and no additional request. -/
noncomputable def noRequestDiameter : ℝ :=
  legDiameter first last (range DufetelleMath.Examples.ArchivedSPXPrimal.Information.February0939.LegsNone.leg) DufetelleMath.Examples.ArchivedSPXPrimal.Information.February0939.LegsNone.width

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- No candidate can reduce the worst diameter by one millionth of a basis point. -/
theorem worst_reduction_lt_millionth_basis_point (i : Fin 20) :
    noRequestDiameter - diameters i < 1 / 10^10 := by
  have hbase : noRequestDiameter ≤ (DufetelleMath.Examples.ArchivedSPXPrimal.Information.February0939.LegsNone.upper : ℝ) :=
    DufetelleMath.Examples.ArchivedSPXPrimal.Information.February0939.LegsNone.bracket.2
  have hlow := (candidate_bounds i).1
  have hgap : ∀ j : Fin 20, DufetelleMath.Examples.ArchivedSPXPrimal.Information.February0939.LegsNone.upper - lowerBounds j < 1 / 10^10 := by
    decide +kernel
  have hgapReal : (DufetelleMath.Examples.ArchivedSPXPrimal.Information.February0939.LegsNone.upper : ℝ) - (lowerBounds i : ℝ) < 1 / 10^10 := by
    have hcast : ((DufetelleMath.Examples.ArchivedSPXPrimal.Information.February0939.LegsNone.upper - lowerBounds i : ℚ) : ℝ) < ((1 / 10^10 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr (hgap i)
    push_cast at hcast
    exact hcast
  linarith only [hbase, hlow, hgapReal]

end DufetelleMath.Examples.ArchivedSPXPrimal.Information.Acquisition.February0939

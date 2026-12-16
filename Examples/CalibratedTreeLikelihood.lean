import DufetelleMath.MathematicalFinance.CheckedCalibratedTreePrice
import DufetelleMath.MathematicalFinance.CalibratedTreeDefect

/-! Exact tests for the tangent-price gate and the a posteriori defect budget. -/

open DufetelleMath.MathematicalFinance

#guard checkedCalibratedTreeBounds (0 : ℚ) [1/4, 1/4] == some (9/16, 1/16)
#guard checkedCalibratedTreeBounds (2/31 : ℚ) [0, 0] == some (0, 0)
#guard checkedCalibratedTreeBounds (0 : ℚ) [1] == some (1, 0)
#guard checkedCalibratedTreeBounds (0 : ℚ) [1, 0] == none
#guard checkedCalibratedTreeBounds (0 : ℚ) [-1] == none
#guard checkedCalibratedTreeBounds (-1 : ℚ) [] == none

#guard calibratedTreeDefectBudget (2/31 : ℚ) 0 (fun _ => 1/4) (fun _ => 0) 4 == 0
#guard calibratedTreeDefectBudget (2/31 : ℚ) 0 (fun _ => 1/4) (fun n => if n == 0 then 1/100 else 1/200) 2 == 95/6200

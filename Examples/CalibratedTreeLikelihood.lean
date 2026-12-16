import DufetelleMath.MathematicalFinance.CheckedCalibratedTreePrice

/-! Exact positive and negative tests of the rational tangent-price gate. -/

open DufetelleMath.MathematicalFinance

#guard checkedCalibratedTreeBounds (0 : ℚ) [1/4, 1/4] == some (9/16, 1/16)
#guard checkedCalibratedTreeBounds (2/31 : ℚ) [0, 0] == some (0, 0)
#guard checkedCalibratedTreeBounds (0 : ℚ) [1] == some (1, 0)
#guard checkedCalibratedTreeBounds (0 : ℚ) [1, 0] == none
#guard checkedCalibratedTreeBounds (0 : ℚ) [-1] == none
#guard checkedCalibratedTreeBounds (-1 : ℚ) [] == none

/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.GeneralTheorem
import LSV.Autonomous.Application

/-!
# Strong realization of a calibrated law on an open factor interval

* `LSV.Interval.calibrated_weak_existence_log` gives a weak law with a
  locally Sobolev log normalizer for every admissible exponent.
* `LSV.Interval.calibrated_strong_existence` gives a common Borel map for
  prescribed Brownian inputs under factor autonomy and pathwise uniqueness.
* `LSV.Interval.Multiplicative.calibrated_existence` treats the positive
  mean-reverting example with volatility proportional to the factor.

The original interval, direct and strong-existence results remain available.
-/

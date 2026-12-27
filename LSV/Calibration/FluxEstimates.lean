/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.FluxRepresentatives
import LSV.Calibration.FluxEstimates.MixedPerturbation
import LSV.Calibration.FluxEstimates.TimeAndRates
import LSV.Calibration.FluxEstimates.RealFactorSmoothing

/-!
# Quantitative estimates for calibrated fluxes

This entry point covers Section 16.1 of *Local Stochastic Volatility*.
It contains stability, denominator regularisation, and convolution estimates
for given densities, including the smoothing application to the constructed
real-factor G0 law with variance independent of log-price.
-/

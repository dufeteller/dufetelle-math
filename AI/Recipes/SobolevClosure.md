# Mixed Sobolev closure on sections

Start with the exact parameter measure, the inner and outer intervals, a
jointly measurable field and its weak price derivative. When the bound
uses a marginal density $q$, keep its lower bound on the same selected
sequence as the energies. A positive lower bound converts estimates with
(q,dx) into Lebesgue-space estimates on the inner interval.

1. From the distributional derivative construct an absolutely continuous
   primitive on almost every section, with the original field as its
   almost-everywhere value.
2. For the inverse square root of the conditional moment, derive the
   centered conditional identity for $\partial_x M$. Use centering, Hölder and
   the inverse factor moment of order $\beta>1$ to obtain the exponent
   $2\beta/(1+\beta)$. Track both time-uniform sectional norms and the
   integrated derivative norm.
3. Extract one sequence with the density limit and the same bounds, then
   apply sectional Fatou and reconstruct a jointly measurable derivative.
4. Restrict conclusions to a strictly positive-time slab when the
   marginal lower bound was obtained there.

Use `DufetelleMath.Analysis.mixed_sobolev_primitive_closure` for the general passage and
`dfm.calibration.reciprocal-moment-regularity` for the calibrated
reciprocal moment. Keep the representative used by the stochastic
coefficient equal almost everywhere on the prescribed occupation.
[Analysis guide](../Domains/Analysis.md)

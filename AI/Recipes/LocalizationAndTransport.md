# Localization, Itô transport and restart

Use this route when integrals are local or the coefficients are controlled
only on compact domains. For a positive scalar factor, exhaust the state
space by intervals $[1/n,n]$. Intersect both paths' compact exits with
both integral localization sequences.

On each common stop, construct square-integrable martingale increments
and the actual bracket of their difference. For two noises, retain the
mixed compensator. Integrate the stopped identity, apply Gronwall or
the scalar smooth absolute-value test appropriate to the diffusion
modulus, and let the stops exhaust the horizon. Positivity on a compact
time interval supplies a pathwise lower bound for a positive continuous
factor trajectory.

To transfer the genuine Itô integral, pull back the uniform-grid sums
and their convergence, the full finite-energy clock and the stopping
sequence. Verify that the stochastic driver in the target filtration is
the pulled-back driver. For a deterministic restart, shift the filtration,
stops and integrand, subtract the value at the restart time, and transform
the bracket by changing the integration variable. The Brownian identities
under the shifted filtration certify the driver.

[Standalone Brownian restart example](../../Examples/DisciplinaryProbability.lean) ·
[Local Itô restart](../../LSV/StrongExistence/LocalItoRestart.lean) ·
[CIR path comparison](../../LSV/StrongExistence/CIRFactorIto.lean)

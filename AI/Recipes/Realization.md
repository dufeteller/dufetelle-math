# Strong realization, coupling and uniqueness

Start with a weak equation, a prescribed input law and a clear comparison
class. The most useful canonical space records both state paths and
Brownian paths. The Brownian independence certificate concerns the past
of both coordinates.

1. Map the source to the joint canonical space and transfer adaptedness,
   Brownian properties and local stochastic integral certificates.
2. Condition on the initial joint state and Brownian inputs. Build two
   copies of the paths. Verify that each copy retains the same law with
   its inputs and that both share the inputs.
3. Prove pathwise comparison on the coupled base. Use one stop for both
   paths. For a fixed calibrated log-price law, use the same M and
   the prescribed price marginal in the stopped energy estimate.
4. Diagonal equality makes the conditional kernel almost surely a point
   mass. Decode its measurable adapted path as a function of the inputs
   and transport the equation back to the requested Brownian base.
5. To prove uniqueness in law across two bases, apply the realization to
   the two laws with a common input distribution, then use the pathwise
   comparison on that one realization base.

Search the registry for
`dfm.calibration.strong-realization`,
`dfm.calibration.fixed-moment-pathwise-uniqueness` and
`dfm.calibration.fixed-moment-law-uniqueness`.
For a locally Lipschitz system the stopped difference comparison can be
simpler than a mixed Sobolev argument. For a law-dependent coefficient,
first identify the moments by a separate nonlinear comparison theorem.
[Scope of comparisons](../LIMITATIONS.md)

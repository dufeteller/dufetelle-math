# Proof strategies

Choose by the mathematical object and the conclusion.

| Task | Guide |
| --- | --- |
| Construct a calibrated weak law while identifying weighted fluxes and inverse moments | [Weak construction](Recipes/WeakConstruction.md) |
| Lift a selected weak law to a prescribed Brownian base, or compare solutions on different bases | [Realization and uniqueness](Recipes/Realization.md) |
| Stop a stochastic comparison, transport Itô integrals or restart at a given time | [Localization and restart](Recipes/LocalizationAndTransport.md) |
| Recover absolutely continuous sections and pass a joint energy bound to a common limit | [Sobolev and compactness](Recipes/SobolevClosure.md) |
| Identify a scalar marginal and compare two periodic calibrated fluxes | [Forward equations and coercivity](Recipes/ForwardComparison.md) |
| Close a relative entropy comparison, certify admissibility or reconstruct the comparator path law | [Periodic entropy and superposition](Recipes/PeriodicEntropy.md) |

Use the [glossary](../docs/GLOSSARY.md) to align names for probability
laws, conditional quotients, fluxes and strong realization. Treat
different choices of measure, time trace and conditional version as
separate Lean obligations.

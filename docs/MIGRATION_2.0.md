# Migrating to DufetelleMath 2.0

DufetelleMath keeps the historical entry imports. For the results in the
[rename manifest](../verification/declaration-renames.json), replace the former
Lean name with the current one. The manifest records the defining module,
statement fingerprint and checked axioms. Install the candidate at a specific
source revision with the Lean and Mathlib pins from that revision. See
[installation](../README.md#build-and-verify) and
[focused imports](IMPORTS.md).

## Recommended entry points

New code can import the discipline directly, for example
`DufetelleMath.StochasticCalculus`, or import the smallest useful module.
In particular, the Brownian definition, characterization and martingale
identities have focused imports independent of calibrated models. The
`DufetelleMath` aggregate is convenient for exploration.
Applications can still use `LSV`, `LSV.StrongExistence` and the three
historical main-existence entries.

| Historical import | Direct import for new code |
| --- | --- |
| `LSV.FiniteHorizonBrownian` for the Brownian record | `DufetelleMath.Probability.FiniteHorizonBrownian` |
| `LSV.FiniteHorizonBrownian` for deterministic-bracket characterization | `DufetelleMath.StochasticCalculus.BrownianCharacterization` |
| `LSV.FiniteHorizonBrownianMartingales` | `DufetelleMath.StochasticCalculus.BrownianMartingales` |
| `LSV.StrongExistence.StochasticTimeRestart` | `DufetelleMath.StochasticCalculus.DeterministicRestart` |
| `LSV.StrongExistence.Lemma156` | `DufetelleMath.PartialDifferentialEquations.MarginalFluxCoercivity` |

The [migration manifest](../verification/module-relocations.json) gives
the complete list of file relocations. The
[scientific catalogue](../science/CATALOGUE.md) gives the recommended
descriptive names, the focused imports and the scientific scope.
Historical import files that previously exposed additional dependencies
retain those dependencies when required by compatibility. The split
Brownian entry retains both the record and the characterization.

## Version policy

Public Lean declarations and verified compatibility imports are the
supported API. A scientific ID stays attached to its mathematical result
across changes in Lean spelling or file placement. Private proof terms,
generated artifacts and undocumented internals can evolve. Announce a
deprecation with its replacement and compatibility period before any
planned removal. The version is independent of bibliographic editions.

This migration changes the spellings listed in the [rename manifest](../verification/declaration-renames.json).
Each affected statement has one Lean name. Existing client code can keep its imports
and update the affected identifiers.

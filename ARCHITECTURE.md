# DufetelleMath architecture

DufetelleMath organizes formal mathematics around definitions, theorems
and disciplines. Lean declarations and their checked types are the
technical source of record. Scientific documentation explains their
meaning, scope and proof structure. Bibliographic sources provide
attribution and context.

## Domain responsibilities

| Domain | Responsibility |
| --- | --- |
| Analysis and measure theory | Finite sums, integration, differentiation, approximation, weak derivatives, Sobolev estimates, Hilbert and dual-space arguments. |
| Probability and stochastic processes | Conditional distributions, probability laws, moments, couplings, filtrations, path spaces and martingales. |
| Stochastic calculus | Stochastic integrals, stopping, brackets, Brownian reconstruction and transport identities. |
| Stochastic differential equations | Realization and uniqueness arguments whose signatures and dependencies are independent of specific models. |
| Partial differential equations | Weak formulations, parabolic scalar equations, trace and energy estimates, and entropy comparison. |
| Numerical analysis | Approximation schemes, consistency, local defects, compactness and limits of discrete laws. |
| Optimization | Finite linear inequalities and executable certificates with ordered-algebra proofs. |
| Mathematical finance | Calibration, local stochastic volatility, model-specific regularity, Heston and applications of the general tools. |
| Vendored material | The third-party fixed-point formalization with its provenance and license. |
| Examples and verification | Client exercises, compatibility checks, audited declarations and compiled environment tooling. |

The principle is dependency from applications toward general mathematics.
Analysis and measure theory may share results across their module
boundaries. Calculus on stochastic processes uses probability and
filtrations. Equations and approximation can share established results
across those disciplines when the module graph stays acyclic. The
[dependency policy](verification/architecture.json) lists the allowed
edges. The [compiled graph check](scripts/check_architecture.py) enforces
the policy on all library modules.

`Foundations` holds the reusable infrastructure and its established
imports. `DufetelleMath` provides the disciplinary entries and an
aggregate convenience import. `LSV` holds the application and historical
entry points during migration. The existing independent fixed-point
library keeps its original namespace.

## Definitions and theorem interfaces

Use Mathlib's measures, almost-everywhere equivalence, integrals, conditional
expectation and function spaces where they express the actual statement.
For probability laws, specify the underlying measurable space and source
measure. For stochastic identities, track the filtration, the driving
process and the exact integrand and compensator. For density comparisons,
track the initial trace, the order of exceptional sets, and the difference
between a one-time law and a law on paths.

A shared construction belongs in a general domain when its statement,
proof and direct imports are usable there. A prior certificate in a
specialized structure warrants inspection of that structure's fields and
constructors. Keep any useful specialization as a corollary when its
derivation and import cost are appropriate. Compare actual types and
hypotheses before combining definitions or proofs.

Public names should be descriptive. Give a durable scientific identifier
to major results in the registry, independent of their file or Lean name.
Use the disciplinary entry points as the documented imports. Keep historical
imports and important elaboration behavior. The
[declaration rename manifest](verification/declaration-renames.json) records
the canonical names and verifies the exact interfaces of former names. Private proof steps may
evolve under the same mathematical interfaces.

## Adding and moving code

Choose a module boundary around a coherent mathematical object or argument
with an identifiable group of users. Use a focused import where a
downstream proof can use the result on its own. Introduce a new discipline
when there is material to place there. Keep a substantial lemma with its
proof dependencies where that makes the code easier to read.

Before moving a declaration, check its type and proof dependencies, the
affected imports, instances, notations and client uses. Add the canonical
import and preserve the historical one. Verify the migration from both
paths. Compare compiled fingerprints and axioms. Demonstrate any proposed
change of representation in Lean and inspect the resulting mathematical
interface.

Before changing a public definition or an established discipline boundary,
record the mathematical reason and the effects on downstream imports.
Check the new dependency direction, compatibility and maintenance cost.
Use additive extensions for new areas of mathematics and the narrowest
migration that resolves an existing problem.

## Certification and contribution

Run the [verification command](CONTRIBUTING.md) and regenerate the
compiled inventory after changing the library. Check that the formal
statement has the intended mathematical scope, including fields of any
supporting structures. Preserve proof attributions and the provenance of
third-party source files.

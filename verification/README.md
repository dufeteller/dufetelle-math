# Reproducible verification

From the repository root, follow the [build and verification instructions](../README.md#build-and-verify).
`./scripts/verify.sh` compiles the library and the examples, checks dependency
revisions and the independence of the foundations, compares historical
imports, public declaration types and axiom sets, and compares the types and
referenced definitions of the two original G0 statements. It also checks the
Heston theorem and point specialization, the stochastic equations and the
correlation identity in [HestonAxioms.lean](HestonAxioms.lean). The positive-factor entry import,
main theorem, stochastic equations and principal proof steps are checked by
[PositiveFactorAxioms.lean](PositiveFactorAxioms.lean) and the verifier.
[DirectAxioms.lean](DirectAxioms.lean) checks that the two open-interval
statements have the same type. It checks the transitive axioms of every
new declaration and traces the dependencies of the second proof.
[AutonomousAxioms.lean](AutonomousAxioms.lean) checks the conditional moment
estimate, strong realization and the multiplicative example. It traces the
comparison and transfer steps and audits all modules under `LSV.Autonomous`.
[CorollaryAxioms.lean](CorollaryAxioms.lean) checks the three applications
of the open-interval theorem, their direct proof dependencies, deterministic
starts and transitive axiom sets. [Coexistence.lean](Coexistence.lean)
checks both generations of theorems together. [DeuxRegimes.lean](DeuxRegimes.lean)
applies the time-dependent Heston theorem to a two-regime example.

The script inventories dependencies and declarations, locates the catalogue
entries in the Lean environment and checks local Markdown links. Output is
written to the ignored directory `verification/local/`.
[Reference data and coverage](audit/README.md)

Build and check the HTML with the [doc-gen4 instructions](../docbuild/README.md).
The HTML checks cover module pages, navigation, selected declaration anchors
and the bibliography. Kernel checks establish the results under their Lean
hypotheses. Comparison with informal statements requires a mathematical review.

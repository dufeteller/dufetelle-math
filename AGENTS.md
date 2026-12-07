# Working in DufetelleMath

Read [Architecture](ARCHITECTURE.md) before changing an import boundary
and [Contribution guide](CONTRIBUTING.md) before changing a public declaration.
[AI/README.md](AI/README.md) provides Lean-backed lookup and proof-check commands.

- Use the pinned Lean and Mathlib revisions in the repository.
- Prefer a focused disciplinary import. Keep generic modules independent of calibrated models.
- Preserve historical imports, binder names and the mathematical meaning of public types.
  Record explicitly approved public renames in the declaration rename manifest.
- Treat a selected weak law, its conditional moment, its marginal curve and its full path law as distinct data. An existence theorem for one chosen law does not give nonlinear uniqueness.
- Confirm theorem names, types and import paths in Lean. Purely textual matches are leads.
- Run the example or client proof on the pinned toolchain and audit its transitive axioms.
- Update the scientific registry when a major result gets a supported descriptive name. Keep its permanent ID stable.

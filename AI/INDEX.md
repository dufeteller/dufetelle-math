# Local index schema 1

The normalized artifacts are gzipped UTF-8 JSON Lines. The SQLite database
is a derived query cache. Public IDs have the form `dfm.<discipline>.<result>`
and are resolved against the [registry](../science/registry.json).

| Field group | Origin |
| --- | --- |
| `name`, `kind`, `visibility`, `namespace`, `module`, `universes`, `signature`, `parameters`, `conclusion`, `type_fingerprint` | Compiled Lean declarations |
| `doc`, `location`, structure fields, coercions, simp and instance metadata | Lean environment extensions |
| `type_dependencies`, `value_dependencies`, `axiom_extra_dependencies`, `axioms` | Compiled statements, values and transitive axiom audit |
| `source`, `sufficient_import`, `project_import_closure` | Configured source ownership and compiled module graph |
| `domain`, `tier`, `classification_basis`, `api`, `status`, `scientific_id`, `keywords` | Editorial registry or explicit default classification |
| `statement`, `proof` in the reverse archive | Reverse lists of the respective direct declaration dependencies |
| `source_sha256`, registry SHA-256, implementation SHA-256 and artifact checksums | Regeneration provenance |

An isolated module import is also compiled for each registered result by
`--check-imports`. A public declaration's owning module is otherwise its
sufficient import by the Lean export model. Imports for internal and private
names are null. No module is labelled a minimal import. The project import
closure counts modules, with no weighting by file size or runtime.

A null source range means a compiled declaration has no source selection range.
The fallback location is the owning module. A null value dependency list records
a constant without an available definition or theorem body. A dependency can
belong to Lean, Mathlib or another pinned package. The index tracks external
dependency names without providing full index entries for those packages.
Overlapping declaration occurrences are reported in the inventory variants
archive. The default signature comes from the fixed combined import order.

Normalized artifacts and manifest are deterministic for the same inputs.
The SQLite binary representation may vary with the installed SQLite build.

[Machine-readable JSON Schema](index-schema.json)

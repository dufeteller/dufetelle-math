# Lean API documentation

The documentation project uses doc-gen4 at the commit for Lean 4.34.0.
Its separate Lake manifest records the documentation dependencies and the
same Mathlib dependency revisions as the parent project. Both commands share
the pinned Git checkouts under the root `.lake/packages`. The generated HTML
and documentation database live under `docbuild/.lake/build`.

From the repository root, prepare the pinned Lean dependencies first as
described in the [build instructions](../README.md#build-and-verify).
A C compiler and the SQLite development library are also needed by the
documentation generator. The full output check uses the loaded-module
inventory written by the library verifier.

```sh
DOCGEN_SRC=file lake -d docbuild build +VerificationImports:docs
python3 scripts/check_api_docs.py --coverage-output verification/local/api-doc-coverage.json
python3 -m http.server --bind 127.0.0.1 --directory docbuild/.lake/build/doc 8000
```

The HTML is served at `http://127.0.0.1:8000`. The target includes the
LSV modules, the standalone foundations, the compiled examples and the
vendored fixed-point library. The generator also includes the imported Lean and
Mathlib declarations needed for navigation. It provides declaration search,
signatures, module imports, source links, and a bibliography.

For a smaller generation target, use
`+Foundations.MeasureTheory.PowerIntegrability:docs` in place of
`+VerificationImports:docs`. For that smaller target, verify the output with `python3 scripts/check_api_docs.py --smoke`. The local source links use `DOCGEN_SRC=file`.
For a GitHub-hosted checkout, the default source links use its remote and
current commit.

The [scientific catalogue](../FORMALIZED_RESULTS_CATALOG.md) gives a
mathematical entry point, and the [scope guide](../docs/G0_FORMAL_SCOPE.md)
traces the main G0 theorem. Use those guides alongside the generated API
reference.

Open `LSV/Guide.html` in the generated site for topic and example links.
The source documents add the [import guide](../docs/IMPORTS.md) and
[glossary](../docs/GLOSSARY.md).

The coverage report identifies absent module introductions and selected
statements without docstrings in the generated documentation database.

## GitHub Pages

Select **GitHub Actions** as the Pages source in the repository settings.
From the default branch, run **Lean verification** with `publish_docs`
enabled. The workflow builds and verifies the documentation before it
uploads the site. A separate deployment job publishes the verified
artifact. Regular pushes and pull requests run the verification without
deploying a site.

# Bibliography and attribution

Use the [scientific catalogue](CATALOGUE.md) for the actual formal statements,
their hypotheses and the Lean files that prove them. The repository provides
the necessary model and analytical definitions in Lean. The accompanying
literature records attribution and the broader mathematical context.

- Romain Dufetelle, *Local Stochastic Volatility Models: Theory, Calibration
  and Numerical Methods*. [Zenodo record](https://doi.org/10.5281/zenodo.23647895)
- Romain Dufetelle, *Weak existence and exact calibration of local stochastic
  volatility models*. [Zenodo record](https://doi.org/10.5281/zenodo.23594980)
- Mathlib provides the foundational definitions and results used by the
  project. [Exact pinned revision](../MATHLIB_REV)
- The third-party fixed-point formalization keeps its original MIT licence
  and attribution. [Vendor notice](../LICENSE-NOTICE.md)
- For a reproducible software citation, record the release or source commit
  used together with the Lean and Mathlib pins. [Citation metadata](../CITATION.cff)

## Citing a reused result

Run `python3 scripts/math_search.py cite dfm.calibration.cir-first-weak`
or supply a fully qualified Lean name. For example, a paper invoking weak
existence for a CIR factor under a first moment assumption can cite
[Romain Dufetelle, 2026, Theorem 1(i)](https://doi.org/10.5281/zenodo.25671893).
If the formal proof is used, also credit DufetelleMath and identify the commit.
The [BibTeX file](DufetelleMath.bib) uses the keys shown below.

| Material used | Zenodo record | BibTeX key |
| --- | --- | --- |
| DufetelleMath across versions, including development checkouts | [Software](https://doi.org/10.5281/zenodo.24694795) | `Dufetelle2026Software` |
| Released software 2.4.0 | [Version 2.4.0](https://doi.org/10.5281/zenodo.25682936) | `Dufetelle2026Release240` |
| Released software 2.3.0 only | [Version 2.3.0](https://doi.org/10.5281/zenodo.25446612) | `Dufetelle2026Release` |
| General model, including weak existence and autonomous strong realization | [Exact Calibration of Local Stochastic Volatility Models, v1.1](https://doi.org/10.5281/zenodo.25661614) | `Dufetelle2026Lsv` |
| CIR factor without the Feller condition | [Exact Calibration of Local Stochastic Volatility Models with a CIR Factor, v1.0](https://doi.org/10.5281/zenodo.25671893) | `Dufetelle2026Cir` |
| Earlier real and positive factor constructions | [Weak existence and exact calibration, v1.0](https://doi.org/10.5281/zenodo.23594980) | `Dufetelle2026Weak` |
| Background and numerical methods from the monograph | [Book, v0.21](https://doi.org/10.5281/zenodo.23647895) | `Dufetelle2026Book` |

Choose one software record and cite each relevant paper once. Use a paper's
theorem number only when its assumptions and conclusion match the claim.
The [machine-readable map](citations.json) associates specific Lean declarations
with research references. A null locator identifies a related manuscript
without specifying a theorem number. An absent mapping makes no claim about
the source of the result. The [four-text guide](../docs/RESULTATS_CALIBRATION.md)
explains the correspondence between French and English numbering.

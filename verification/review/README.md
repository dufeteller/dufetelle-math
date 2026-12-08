# DufetelleMath 3.0 proof review

The reference is the local `origin/main` commit
`7d820b4588a6028330c16430c88354438340b94e`. The branch used for this review
is independent of the V13 checkout. The baseline uses Lean 4.34.0 and
Mathlib `5ed2965256430c3649e86755f9576b54eca72435`.

## Inventory and decisions

The reference contains 8,614 named `theorem` and `lemma` commands across
2,415 Lake library modules, with 7,987 propositions under `LSV`. The count
includes private auxiliaries. The inventory excludes anonymous `example`
commands, generated lemmas, structure projections and local proof steps.
Each row matches a written declaration to its compiled Lean name and owning
module. Module hints and catalogue assignments are provisional.

The current inventory contains 8,632 named propositions in 2,419 modules.
The 43 reviewed rows cover the martingale and weighted-convolution families.
Fifteen historical proofs use their canonical theorems.

- [inventory.tsv](inventory.tsv) contains the generated inventory.
- [decisions.jsonl](decisions.jsonl) records the manual review. Its key is the
  pair `(module, name)`. The six decisions are `already_general`,
  `extract_imports`, `generalize`, `extract_generic_lemma`, `specific`
  and `open`. A migration records its compiled canonical theorem separately.

From the repository root, regenerate the TSV after compiling and auditing the
library.

```sh
python3 scripts/library_inventory.py
python3 scripts/review_inventory.py
```

## Martingales and progressive time primitives

All nine theorems in [the pilot module](../../LSV/MartingalePrimitiveProduct.lean)
were reviewed, together with the joint measurability helper in
[LocalizedPredictableAverages](../../LSV/LocalizedPredictableAverages.lean).
Representative uses include the [drift-corrected product](../../LSV/DriftCorrectedProductAlgebra.lean),
[regular progressive primitives](../../LSV/RegularProgressivePrimitive.lean)
and the [positive-factor weak solution](../../LSV/PositiveFactor/Model/WeakSolution.lean).

The probability pairing uses Mathlib's conditional-expectation pull-out
identity, with almost-everywhere past measurability and integrability of the
weighted increment. On a past event the bound is on the increment. For the
primitive-product identities the model supplies the interval `[0,d.T]`.
The generic correction works on `[a,b]` and retains the simultaneous bound
on the driver and the product-measure integrability used in Fubini. The
progressive martingale theorem accepts discontinuous paths. The original
extension and correction are definitionally equal to the canonical
definitions at `a = 0`, so the historical declarations retain their types
and definitions.

Compiled internal dependencies exclude the root itself. The first count is
direct imports, the second is the transitive closure, and the last counts
`LSV` modules in that closure.

| Module | Reference | Pilot |
| --- | ---: | ---: |
| `LSV.MartingalePrimitiveProduct` | 2 / 769 / 695 | 3 / 772 / 695 |
| `LSV.LocalizedPredictableAverages` | 2 / 517 / 447 | 3 / 518 / 447 |
| `DufetelleMath.Probability` | 5 / 37 / 0 | 7 / 39 / 0 |
| `DufetelleMath.StochasticCalculus` | 4 / 17 / 0 | 5 / 20 / 0 |
| `DufetelleMath.Probability.MartingalePastIncrement` | — | 0 / 0 / 0 |
| `DufetelleMath.Probability.ProgressiveTimeIntegral` | — | 0 / 0 / 0 |
| `DufetelleMath.StochasticCalculus.MartingalePrimitiveProduct` | — | 2 / 2 / 0 |

The compiled graph check accepted 4,872 internal edges, compared with 4,865
on the reference. The Lean inventory matched 17 historical public signatures,
definitions, attributes and axiom sets in the changed modules. The ten
canonical theorems use only `propext`, `Classical.choice` and `Quot.sound`.
The two independent Lake clients compile separate disciplinary imports and
assert that the transitive import environment contains no `LSV` module.

```sh
lake build +LSV.MartingalePrimitiveProduct +DufetelleMath.Probability +DufetelleMath.StochasticCalculus
python3 scripts/check_independent_client.py --proof verification/review/PastIncrementClient.lean
python3 scripts/check_independent_client.py --proof verification/review/PrimitiveProductClient.lean
```

The martingale proof still uses the simultaneous bound for integrability in
time and law. A variant for unbounded drivers would require explicit joint
integrability hypotheses for the terms in the Fubini identity.

## Weighted measure convolution

The [historical module](../../LSV/ScalarMeasureMollification.lean) pairs
a kernel translate with a weighted probability measure. The reviewed users
include the [occupation estimates](../../LSV/ScalarMollifiedOccupationConvergence.lean)
and the [mollified resolvent evolution](../../LSV/ScalarMollifiedResolventEvolution.lean).
The canonical definition is Mathlib's real convolution with the weight as
the first factor and the given measure as the integration measure. The
historical definition keeps the order of factors used by its clients.

The slice, derivative and smoothness results take an L¹ weight, so they
apply beyond uniformly bounded weights and probability measures. The mass
identity accepts integrable kernels, using Mathlib's convolution and Fubini.
Joint measurability takes a general s-finite kernel. Narrow continuity in
the historical theorem supplies the measurable Markov kernel used there.
The scalar evolution retains the weak equation for its specific generator.
Monotonicity in the weight and uniform convolution bounds are recorded as
open extraction candidates.

| Module | After martingales | After convolution |
| --- | ---: | ---: |
| `LSV.ScalarMeasureMollification` | 2 / 549 / 497 | 3 / 550 / 497 |
| `DufetelleMath.MeasureTheory` | 2 / 46 / 0 | 3 / 47 / 0 |
| `DufetelleMath.MeasureTheory.WeightedConvolution` | — | 0 / 0 / 0 |

The compiled graph check accepted 4,874 internal edges. The independent
client exercises a Dirac measure and uses the derivative theorem with a
general integrable weight.

```sh
lake build +LSV.ScalarMeasureMollification +DufetelleMath.MeasureTheory
python3 scripts/check_independent_client.py --proof verification/review/WeightedConvolutionClient.lean
```

The next family is
[exponential Sobolev transport](../../LSV/Analysis/ExponentialSobolevTransport.lean).
The boundary cutoff uses local integrability of the transported root divided
by the normal coordinate. This is the property to preserve in the general
statement.

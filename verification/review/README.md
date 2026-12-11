# DufetelleMath 3.0 proof review

The reference is the local `origin/main` commit
`7d820b4588a6028330c16430c88354438340b94e`. The branch used for this review
is independent of the V13 checkout. The baseline uses Lean 4.34.0 and
Mathlib `5ed2965256430c3649e86755f9576b54eca72435`.

## Inventory and decisions

The reference contains 8,659 authored propositions in 2,415 Lake library
modules, with 8,030 propositions under `LSV`. This comprises 8,614
`theorem` and `lemma` commands and 45 instances compiled as kernel
theorems. The count includes private auxiliaries. The inventory excludes
anonymous `example` commands, generated lemmas, structure projections
and local proof steps. Each row matches a written declaration to its
compiled Lean name and owning module. Module hints and catalogue
assignments are provisional.

Of the 8,659 reference propositions, 94 are reviewed and 8,565 are
pending. The reviewed count includes 18 traced through private
replacements. There are 8,725 propositions and 160 reviewed rows in the
current inventory, and 57 historical proofs use canonical theorems. The review script checks that each baseline key
remains present or has a recorded replacement in the ledger.

- [reference-2.0.tsv.gz](reference-2.0.tsv.gz) holds the compiled source census keys at the 2.0.0 reference.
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

The later [order and norm batch](#order-and-norm-of-weighted-convolution) treats the
three candidates recorded here.

## Exponential Sobolev transport

The [historical statements](../../LSV/Analysis/ExponentialSobolevTransport.lean)
specialize the [canonical results](../../DufetelleMath/Analysis/ExponentialSobolevTransport.lean).
The representative clients are
[Heston Sobolev regularity](../../LSV/Heston/Model/SobolevRegularity.lean)
and the [positive-factor Sobolev bridge](../../LSV/PositiveFactor/Scaffold/PhysicalSobolevBridge.lean).
Their global Lᵖ hypotheses for (p>1) imply the local integrability needed
by the new interface.

On the positive half-plane the proof pulls compactly supported tests back
through the exponential map. When extending by zero, local integrability of
the transported field divided by the normal coordinate dominates the
derivative of the cutoff on its transition strip. Thus the canonical
boundary extension and weak derivative transport only require the local
bounds used by those tests. The generic `expRoot_lp` keeps the positive
exponent needed for the Lᵖ change of variables. The private cutoff and
change-of-variable lemmas have individual decisions and a reference link
in the ledger.

| Module | After convolution | After Sobolev transport |
| --- | ---: | ---: |
| `LSV.Analysis.ExponentialSobolevTransport` | 3 / 74 / 47 | 4 / 75 / 47 |
| `DufetelleMath.Analysis` | 3 / 62 / 0 | 4 / 63 / 0 |
| `DufetelleMath.Analysis.ExponentialSobolevTransport` | — | 1 / 16 / 0 |

The weak derivative types are defined in the foundations library. Their Lean
names use the historical namespace while their defining modules are in the
analysis discipline.

The compiled graph accepted 4,877 internal imports. The audit matched seven
historical public declarations and their axiom sets. The independent Lake
client checked the local-integrability interface without an `LSV` import.

```sh
lake build +LSV.Analysis.ExponentialSobolevTransport +DufetelleMath.Analysis
python3 scripts/check_independent_client.py --proof verification/review/ExponentialSobolevClient.lean
```

## Primitive products and drift compensation

The three [integrated scalar identities](../../LSV/ScalarIntegralProductRule.lean)
apply to arbitrary oriented intervals. The product identity uses Mathlib's
product rule for absolutely continuous functions. The square identity uses
equal factors, and the set-integral form covers nondecreasing endpoints.
The [stochastic specializations](../../LSV/DriftCorrectedProductAlgebra.lean)
reuse this rule for time primitives. The pathwise compensation identity
takes integrability of the two cross products. A deterministic simultaneous
bound on each strongly progressive martingale driver supplies this
integrability almost surely by Fubini, including for discontinuous drivers.
The planar covariance construction uses the continuous specialization.

| Module | After Sobolev transport | After drift compensation |
| --- | ---: | ---: |
| `LSV.ScalarIntegralProductRule` | 0 / 0 / 0 | 1 / 1 / 0 |
| `LSV.DriftCorrectedProductAlgebra` | 2 / 774 / 697 | 3 / 777 / 697 |
| `DufetelleMath.Analysis` | 4 / 63 / 0 | 5 / 64 / 0 |
| `DufetelleMath.Probability` | 7 / 39 / 0 | 8 / 41 / 0 |
| `DufetelleMath.StochasticCalculus` | 5 / 20 / 0 | 6 / 23 / 0 |
| `DufetelleMath.Analysis.IntervalPrimitiveProduct` | — | 0 / 0 / 0 |
| `DufetelleMath.Probability.ProgressivePrimitiveProduct` | — | 2 / 2 / 0 |
| `DufetelleMath.StochasticCalculus.DriftCorrectedProduct` | — | 2 / 5 / 0 |

The compiled graph accepted 4,886 edges. The signature and axiom audit
matched ten public declarations in the affected historical modules. The
independent client proves a square identity on a reversed interval and uses
the pathwise compensation under cross-term integrability.

```sh
lake build +LSV.DriftCorrectedProductAlgebra +DufetelleMath.Analysis +DufetelleMath.Probability +DufetelleMath.StochasticCalculus
python3 scripts/check_independent_client.py --proof verification/review/DriftProductClient.lean
```

## Regular versions and energy primitives

The [energy primitive](../../LSV/LocalizedEnergyPrimitive.lean) is the time
primitive of the squared process. Progressivity gives adaptation. Pathwise
integrability of the square gives continuity and nonnegativity gives
monotonicity. The generic monotonicity lemma works for a pathwise
almost-everywhere nonnegative integrand.

The [regular version of a signed time primitive](../../LSV/RegularProgressivePrimitive.lean)
and the regular energy version both replace the exceptional paths. The
canonical path repair theorem accepts an arbitrary path property and any
deterministic fallback satisfying that property. Relative completion
makes the common full-measure set measurable in each past sigma-algebra.
The energy stopping argument uses the increasing case. The Heston
Brownian reconstruction uses the continuous signed primitive.

| Module | After drift compensation | After regular versions |
| --- | ---: | ---: |
| `LSV.LocalizedEnergyPrimitive` | 1 / 522 / 451 | 2 / 525 / 451 |
| `LSV.RegularProgressivePrimitive` | 2 / 778 / 698 | 3 / 779 / 698 |
| `DufetelleMath.Probability` | 8 / 41 / 0 | 9 / 42 / 0 |
| `DufetelleMath.Probability.RegularProcessVersion` | — | 2 / 4 / 0 |

The compiled graph accepted 4,891 internal edges. Six historical public
declarations, including the generated primitive congruence lemma, retained
their signatures and axioms. The independent client proves an everywhere
lower bound using the constant-one fallback.

```sh
lake build +LSV.RegularProgressivePrimitive +LSV.LocalizedEnergyPrimitive +DufetelleMath.Probability
python3 scripts/check_independent_client.py --proof verification/review/RegularVersionClient.lean
```

## Order and norm of weighted convolution

A bounded measurable kernel suffices for slice integrability against an L¹
weight. For a nonnegative kernel, positivity and almost-everywhere order of
the weights pass to the integral. The norm is controlled by a uniform bound
on the kernel times the L¹ norm of the weight. The original flux sandwich
uses the two constant weights from its ellipticity bounds and the scalar
law uses the constant weight one.

The compiled graph retains 4,891 internal edges. The signature and axiom
audit matched 25 previously public constants in the historical and
disciplinary modules. The independent measure theory client checks that a
step kernel preserves the order of the weights.

```sh
lake build +LSV.ScalarMeasureMollification +DufetelleMath.MeasureTheory
python3 scripts/check_independent_client.py --proof verification/review/WeightedConvolutionClient.lean
```

## Spatial convolution and measure kernels

The former [planar derivative](../../LSV/SpatialWeightedConvolutionC1.lean)
and [L¹ and occupation bounds](../../LSV/SpatialWeightedConvolutionL1.lean)
specialize the general weighted convolution on a second-countable normed
additive group. The L¹ estimate uses translation invariance of the output
measure. The Fréchet derivative is obtained by dominated convergence on a
real normed space, using the kernel and derivative bounds and integrability
of the weight. The kernel parametric results take a measurable s-finite
kernel directly. The historical probability curve supplies this kernel by
narrow continuity.

| Module | After scalar order bounds | After spatial convolution |
| --- | ---: | ---: |
| `LSV.SpatialWeightedConvolutionC1` | 1 / 277 / 238 | 2 / 278 / 238 |
| `LSV.SpatialWeightedConvolutionL1` | 2 / 282 / 243 | 2 / 283 / 243 |
| `DufetelleMath.MeasureTheory` | 3 / 47 / 0 | 4 / 48 / 0 |
| `DufetelleMath.MeasureTheory.WeightedKernelConvolution` | — | 0 / 0 / 0 |

The compiled graph accepted 4,893 internal edges, and ten historical
public constants kept their interfaces and axiom sets. The independent
client exercises a three-dimensional output space and a measurable kernel
whose parameter is discrete.

```sh
lake build +LSV.SpatialWeightedConvolutionL1 +DufetelleMath.MeasureTheory
python3 scripts/check_independent_client.py --proof verification/review/SpatialKernelClient.lean
```

## Measure kernels from narrowly continuous laws

The [historical kernel](../../LSV/NarrowContinuousKernel.lean) is used for
occupation measures, including the spatial convolution and CIR inverse
moment estimates. The canonical construction uses Portmanteau on open
sets, then Borel set induction. The resulting measurable evaluations
supply a measurable map to measures and the probability masses give a
Markov kernel.

| Module | After spatial convolution | After narrowly continuous kernels |
| --- | ---: | ---: |
| `LSV.NarrowContinuousKernel` | 1 / 248 / 209 | 2 / 249 / 209 |
| `DufetelleMath.Probability` | 9 / 42 / 0 | 10 / 43 / 0 |
| `DufetelleMath.Probability.NarrowContinuousKernel` | — | 0 / 0 / 0 |

The compiled graph accepted 4,895 internal edges. Four historical public
constants kept their signatures and axiom sets, including the Markov
instance. The independent client evaluates a narrowly continuous family
on singletons and synthesizes its Markov instance.

```sh
lake build +LSV.NarrowContinuousKernel +DufetelleMath.Probability
python3 scripts/check_independent_client.py --proof verification/review/NarrowKernelClient.lean
```

The full `scripts/verify.sh` run succeeded on the Sobolev checkpoint
`9f8baeb`, matching 8,654 historical public declarations and 1,627 historical
modules. The subsequent batches have targeted builds, independent clients
and compiled graph and interface audits.

## Gaussian regularity and derivatives along a finite basis

The C¹–C³ spatial regularity files for the Gaussian weighted law, its
density and their quotient were reviewed. For C², the historical proof
uses the general weighted convolution theorem with the two coordinate
derivatives of the Gaussian kernel. The signed weight is integrable under
the source measure. The Gaussian kernel and its derivatives supply the
uniform bounds. A single bound on the kernel controls the convolution
pointwise by the L¹ norm of the weight, including for the six Gaussian jets.

The finite-basis criterion reconstructs arbitrary directional derivatives
as finite linear combinations of basis derivatives. The planar C³ proof
also uses this criterion after identifying the mixed derivatives by
symmetry. The original quotient proofs use the strict positivity of the
Gaussian density to apply Mathlib's quotient rule.

| Module | After narrowly continuous kernels | After Gaussian regularity |
| --- | ---: | ---: |
| `LSV.SpatialGaussianLawC1` | 3 / 283 / 242 | 4 / 285 / 242 |
| `LSV.SpatialGaussianLawC2` | 1 / 295 / 254 | 2 / 297 / 254 |
| `LSV.SpatialGaussianLawC3` | 1 / 296 / 255 | 1 / 298 / 255 |
| `DufetelleMath.Analysis` | 5 / 64 / 0 | 6 / 65 / 0 |
| `DufetelleMath.MeasureTheory` | 4 / 48 / 0 | 5 / 50 / 0 |
| `DufetelleMath.Analysis.FiniteBasisDerivatives` | — | 0 / 0 / 0 |
| `DufetelleMath.MeasureTheory.WeightedKernelConvolutionRegularity` | — | 2 / 2 / 0 |

All 13 historical public declarations in the changed files preserve
their interfaces and kernel axiom sets. The architecture check passed
for 4,901 internal edges. The independent client applies both generic
regularity results in dimension three, checks the norm bound for a
signed kernel, and checks that both disciplinary imports load zero
`LSV` modules.

```sh
lake build +LSV.SpatialGaussianQuotientC3Bounds +DufetelleMath.Analysis +DufetelleMath.MeasureTheory
python3 scripts/check_independent_client.py --proof verification/review/FiniteBasisConvolutionClient.lean
```

## Integration by parts for spatial jets

The support of a compact C¹ test and its directional derivative makes
each continuous product integrable under additive Haar measure. This
gives integration by parts for C¹ fields, and applying it twice
transfers the derivatives to the test in reverse order. The mixed jet
in the historical planar proof uses symmetry of the smooth test's
second derivatives to recover its chosen coordinate order.

| Module | After Gaussian regularity | After directional pairing |
| --- | ---: | ---: |
| `LSV.SpatialGaussianJetPairing` | 2 / 294 / 253 | 3 / 295 / 253 |
| `LSV.SpatialGaussianLawC3` | 1 / 298 / 255 | 1 / 299 / 255 |
| `DufetelleMath.Analysis` | 6 / 65 / 0 | 7 / 66 / 0 |
| `DufetelleMath.Analysis.DirectionalIntegrationByParts` | — | 0 / 0 / 0 |

All four theorems in the historical module were reviewed. Five
historical public declarations, including the adjoint sign definition,
keep their interfaces and kernel axiom sets. The architecture check
passed for 4,903 internal edges. The independent client tests a constant
field and pairs two directions in dimension three.

```sh
lake build +LSV.SpatialGaussianQuotientC3Bounds +DufetelleMath.Analysis
python3 scripts/check_independent_client.py --proof verification/review/DirectionalPairingClient.lean
```

## Local derivative bounds for quotients

The first-order estimate covers vector-valued numerators divided by a
real function. Its lower bound is on the magnitude of the denominator
at the evaluation point. For the second-order directional bound, local
continuity supplies a neighborhood on which to apply the quotient rule.
The historical C¹ and C² Gaussian estimates use their positive density
bound and the bounds on the smoothed law and its jets.

| Module | After directional pairing | After quotient estimates |
| --- | ---: | ---: |
| `LSV.SpatialGaussianQuotientBounds` | 2 / 287 / 244 | 3 / 288 / 244 |
| `LSV.SpatialGaussianQuotientC2Bounds` | 2 / 302 / 258 | 3 / 303 / 258 |
| `LSV.SpatialGaussianQuotientC3Bounds` | 2 / 306 / 262 | 2 / 307 / 262 |
| `DufetelleMath.Analysis` | 7 / 66 / 0 | 8 / 67 / 0 |
| `DufetelleMath.Analysis.QuotientDerivativeBounds` | — | 0 / 0 / 0 |

All six historical theorems in the C¹ and C² quotient files were
reviewed. Their public signatures and axiom sets match the preceding
checkpoint. Four proofs use canonical theorems. The architecture check
passed for 4,906 internal edges. The independent client checks a
vector-valued numerator and the local bound for `1 / x` at `x = -1`.

```sh
lake build +LSV.SpatialGaussianQuotientC3Bounds +DufetelleMath.Analysis
python3 scripts/check_independent_client.py --proof verification/review/QuotientDerivativeClient.lean
```

The full verification at `604144f` was interrupted during compilation.
Run `scripts/verify.sh` on the current branch to verify the combined
changes since the last completed global check.

Continue with the [rational quotient jet formulas](../../LSV/SpatialQuotientJets.lean)
and the [third-order bounds](../../LSV/SpatialGaussianQuotientC3Bounds.lean).
The second directional quotient rule and pointwise bounds on rational
expressions are candidates for extraction. The Gaussian application
supplies bounds on the six jets and a positive lower bound on the density.

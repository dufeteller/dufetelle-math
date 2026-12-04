# Calibrated weak existence with a positive factor

The [main theorem](../LSV/MainTheorems/PositiveFactorCalibratedWeakExistence.lean)
formalizes the general positive-factor construction of *Local Stochastic
Volatility Models*, v0.21, §14.1.1. Its inputs are the local variance in (H1),
the bounds and section regularity in (P1)–(P4), and the admissible joint initial
law. In Lean these are `LocalVariance`, `PositiveParameters`, `PositiveInput`
and `PositiveInitial`.

## Assumptions and conclusion

The drift and diffusion scale satisfy (P1) and (P2) on the positive half-line.
The prescribed positive variance satisfies (P3) after normalization by
$e^{-c_0(t)}$. The correlation in (P4) may depend on $(t,x,y)$.
The coefficients are Borel in time. The section derivative bounds involve
only the factor derivatives of $s$, $\log v$ and $\rho$.

The initial law is supported on $\mathbb R\times(0,\infty)$. It has all
positive factor moments, inverse factor moments of orders $0<p<\nu$, and
all absolute polynomial and positive exponential log-price moments. The
threshold is $\nu=2A/s_+^2>g_*$ with $g_*=\max\{1,\gamma+\omega\}$.

The [solution interface](../LSV/PositiveFactor/Model/WeakSolution.lean) gives
a continuous weak solution on a single physical path law. It recovers the
joint initial law, keeps $Y$ positive on the whole horizon, and supplies the
integral equation for $dY_t=\mu(t,Y_t)\,dt+s(t,Y_t)\sqrt{Y_t}\,dB_t$ and the
covariation $d\langle W,B\rangle_t=\rho(t,X_t,Y_t)\,dt$. The price equation
uses the exact conditional quotient for almost every time. The law of $X_t$
equals the target scalar law at every time, and $e^{X_t}$ is a true
martingale.

On each positive-time strip the physical occupation density has integrable
first weak spatial derivatives. Its $1/r$ root and both weak spatial
derivatives belong to $L^r$ for $1<r<2\nu/(\nu+g_*)$.

The common construction uses `PositiveInitialData`, which retains the
factor moment assumptions and requires integrability of $e^{X_0}$ for
the price coordinate. The book statement supplies these conditions through
`PositiveInitial`. The [Heston theorem](HESTON_FORMAL_SCOPE.md) uses the common
construction directly with its original price integrability hypothesis.

## Lean entry point

```lean
import LSV.MainTheorems.PositiveFactorCalibratedWeakExistence

#check LSV.PositiveFactor.PositiveInput
#check LSV.PositiveFactor.PositiveInitial
#check LSV.PositiveFactor.positive_factor_calibrated_weak_existence
#check LSV.PositiveFactor.PositiveFactorWeakSolution.factorIto_original
#check LSV.PositiveFactor.PositiveFactorWeakSolution.correlation_original
```

## Proof structure

| Step | Where to read |
| --- | --- |
| Logarithmic approximations and (M1) | [Local convergence](../LSV/PositiveFactor/Scaffold/PrimitiveM1.lean) and [selection of G0 approximations](../LSV/PositiveFactor/Scaffold/SelectedG0.lean) |
| Moments and the integrated defect | [Generator comparison and moment estimates](../LSV/PositiveFactor/Scaffold/PrimitiveMomentAssembly.lean) and [defect along the selected laws](../LSV/PositiveFactor/Scaffold/PrimitiveDefectAssembly.lean) |
| Occupation and entropy budgets for (M2)–(M4) | [Occupation powers](../LSV/PositiveFactor/Scaffold/SelectedOccupationBudgets.lean), [conditional powers](../LSV/PositiveFactor/Scaffold/PrimitiveConditionalAssembly.lean) and [spatial source bounds](../LSV/PositiveFactor/Scaffold/PrimitiveWeakDerivatives.lean) |
| Common law and identification of the physical generator | [Compactness on the selected sequence](../LSV/PositiveFactor/Scaffold/PrimitiveCommonLimitAssembly.lean), [physical flux convergence](../LSV/PositiveFactor/Scaffold/PrimitivePhysicalFluxes.lean) and [limiting martingale problem](../LSV/PositiveFactor/Scaffold/PrimitiveApproximationMartingale.lean) |
| Reconstruction and (M5) | [Brownian reconstruction](../LSV/PositiveFactor/Scaffold/PrimitiveReconstruction.lean) and [physical Sobolev transport using the limiting coefficient](../LSV/PositiveFactor/Scaffold/PrimitiveLimitEnergy.lean) |

The [axiom audit](../verification/PositiveFactorAxioms.lean) is part of the
standard verifier.

# Three applications of the open-interval theorem

The [general theorem](OPEN_INTERVAL.md) is the result released in v2.1.0.
The three applications below were added in v2.2.0. Their hypotheses
are the coefficient and initial-law conditions of Sections 8–10 of the
French manuscript (V9). Lean constructs the Lyapunov function, verifies
the analytic bounds and applies the general theorem.

```lean
import LSV.Corollaries

open LSV.Interval.Corollaries

#check real_calibrated_weak_existence
#check positive_factor_calibrated_weak_existence
#check heston_calibrated_weak_existence
```

All names in this guide are relative to `LSV.Interval.Corollaries`.

| Application | Focused import | Inputs beyond the scalar target and the joint law | Strict range for $r$ |
| --- | --- | --- | --- |
| [Real factor](../LSV/Corollaries/Real.lean) | `LSV.Corollaries.Real` | `RealProfile`, price integrability and a Gaussian moment | $1<r<2$ |
| [Positive factor](../LSV/Corollaries/Positive.lean) | `LSV.Corollaries.Positive` | `PositiveProfile`, `PositiveInitial` | $1<r<2\nu/(\nu+g_*)$ |
| [Time-dependent Heston](../LSV/Corollaries/Heston.lean) | `LSV.Corollaries.Heston` | `HestonData`, strict Feller inequality, `PositiveInitial` | $1<r<2\nu/(\nu+1)$ |

[Guide en français](COROLLAIRES.md) · [Two-regime Heston example](../verification/DeuxRegimes.lean)

## Reading the conclusion

Given a witness `S : Solution A μ rMax`, use `S.selected` for the
[complete solution](../LSV/Interval/GeneralTheorem.lean). It gives the
pair of continuous processes, both Brownian drivers, the integral equations,
confinement for the whole time interval on a common event and a true
price martingale. The Borel denominator is positive and is the conditional
moment at almost every time. The log-price marginal is calibrated at **every**
maturity and has a strictly positive continuous density for positive times.
The joint law admits the given density on almost every time slice.

The field `S.range` is an equivalence for all real exponents. The method
`S.regularity` uses that equivalence for the same zero-extended joint
density on every positive-time slab. It gives the spatial derivatives of
the root in $L^r(dt\,dx\,dy)$ and of the density in $L^r(dt;L^1(dx\,dy))$.
The theorem selects a law without asserting uniqueness of the nonlinear
equation or equality with any independently constructed law.

## Common assumptions

The [model and target](../LSV/Interval/Model.lean) keep the finite positive
horizon and the scalar assumptions (H). The real and positive cases allow
$b,\eta,V,\rho$ to depend on $(t,x,y)$. All value bounds apply on the
physical domain. For a fixed interior anchor the normalization in
`Model` follows from the value bounds. Take $y_*=0$ and use the two
Gaussian bounds with exponent one on the line. At $y_*=1$ on the half-line
(P3) gives $c/2^u\le V\le 3C$. A single upper constant or a single lower
constant in a profile can be obtained by a finite maximum or minimum.

[Sections](../LSV/Corollaries/Sections.lean) uses locally absolutely
continuous representatives equal to the specified sections almost everywhere,
as in the general theorem. The fields give the price derivative of $\log V$
and the factor derivatives of the noise coefficient, correlation and
$\log V$. In the positive case the noise field here is $s$, before
multiplication by $\sqrt y$. For zero correlation the alternative
in `Sections.factor` allows both correlation derivative and the unused
factor derivative of $\log V$ to be set to zero. No factor regularity of
$V$ is needed in this case. The proof differentiates the identically zero
mixed flux. A common full-measure set in the real profile may be obtained
by intersecting the derivative estimates at exponents $1/n$, $n\ge1$.

The initial price must be integrable. The joint law can be dependent
or singular. The [point-law lemmas](../LSV/Corollaries.lean) and
[checked applications](../verification/CorollaryAxioms.lean) include
deterministic starts for all three results.

## How the proofs fit together

1. **The real line.** The [real profile](../LSV/Corollaries/Gaussian.lean)
   combines $yb\le B(1+y^2)$, bounded positive $\eta$ and the uniform
   sub-Gaussian bounds on $b,1/\eta,V,1/V$ and the specified derivatives.
   The initial moment is $\mathbb E\exp(2\lambda Y_0^2)<\infty$ for some
   $\lambda>0$. Use $U=R=\exp(\lambda e^{-Kt}(1+y^2))$.
   The [construction](../LSV/Corollaries/RealProfile.lean) gives an
   infinite power ceiling.

2. **The positive half-line.** The [profile](../LSV/Corollaries/PositiveData.lean)
   lists (P1)–(P4) with $\eta=s\sqrt y$. For every $a<\nu$, the
   inequality $a s^2\le2b$ must hold uniformly in time and price
   for all sufficiently small $y>0$. This is the strict-sublevel
   formulation of the local lower limit since $s>0$. We require
   $\nu>g_*=\max(1,\gamma+\omega)$. Positive integer moments imply
   all positive real moments by `PositiveInitial.moment`. Inverse
   moments are needed only for $0<p<\nu-1$.

   In the [generator estimate](../LSV/Corollaries/TwoPowers.lean),
   combine $W=1+y^q+y^{-p}$ before bounding the drift. Choosing
   $q_n=\nu+2+n$ and $p_n=(\nu-1)(1-1/(n+2))$ ensures $q_n\ge p_n$,
   so $W'_n\ge0$ already on $[1,\infty)$. Near zero the drift gains
   one inverse power. This gives
   $\mathcal A W_n+c_n y^{-1-p_n}\le C_n W_n$ with $c_n>0$.
   No affine lower drift bound on the half-line is required.

   The [series](../LSV/Corollaries/Series.lean) uses a different
   normalization from the manuscript. A constant $K_n>0$ bounds the sum
   of the five absolute values of $W_n,-C_nW_n,W'_n,W''_n,c_n y^{-1-p_n}$
   relative to $L(y)=\exp(y+y^{-p_0/2})$. Take

   $$a_n=\frac{2^{-n}}{e^{C_n}K_n+\mathbb E|W_n(Y_0)|}.$$

   This gives the common bound $2^{-n}L(y)$ for each component after
   multiplication by $a_ne^{-C_nt}$ for $t>-1$, and the integral bound
   $2^{-n}$ for the potential term at zero. Thus
   [termwise differentiation](../LSV/Corollaries/Convergence.lean)
   and [initial integrability](../LSV/Corollaries/Initial.lean) hold
   for the same series. The [potential](../LSV/Corollaries/HalfLine.lean)
   is $U=1+\sum_n a_ne^{-C_nt}W_n$ and
   $R=U+\sum_n a_ne^{-C_nt}c_n y^{-1-p_n}$. The first summand controls
   $y^2+y^{-p_0}$ over the horizon.

   The [growth estimates](../LSV/Corollaries/Rate.lean) encode
   $|f|\le C_\epsilon R^{a+\epsilon}$ for every $\epsilon>0$ on
   the physical domain, where $R\ge1$. The orders of $y$ and $1/y$
   are $0$ and $1/\nu$. Two orders with sum below one are absorbed by
   $R(y)+R(z)$, since each weight is bounded by the sum. This handles
   $V(y)/V(z)$ without an auxiliary Young exponent. The
   [directional estimates](../LSV/Corollaries/PositiveCosts.lean)
   give the exact power ceiling $\nu/g_*$.

3. **Heston–LSV.** The [time-dependent data](../LSV/Corollaries/HestonData.lean)
   have bounded positive Borel $\kappa,\theta,\xi$, a positive lower
   bound on $\xi$ and uniformly subunit absolute correlation. The ratio
   uses the three parameters at the same time. Its infimum $\nu$ over
   the closed time interval must exceed one. For each $a<\nu$ take
   $\delta=(\nu-a)c^2/(2K)$ where $c\le\xi$ and $\kappa\le K$.
   This proves the required local inequality. With $V=y$, $\gamma=1$
   and $\omega=0$, the positive theorem applies directly. The lemma
   `HestonData.index_of_constant_ratio` covers the constant case.

## Compatibility and checks

The three historical entry points in [MainTheorems](../LSV/MainTheorems)
retain their names, hypotheses and solution types. In particular the
historical Heston theorem uses a different assumption on inverse moments.
The new theorems use their own namespace and can be imported alongside them.
The focused audit inspects the direct applications in the proof terms,
checks the absence of the three historical applications in that import
and audits transitive axioms of every declaration in the new modules.

```sh
lake build LSV.Corollaries
lake env lean verification/CorollaryAxioms.lean
```

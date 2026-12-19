# Calibrated weak existence on an open factor interval

**Scientific ID** · `dfm.calibration.open-interval-weak-existence`

[Statement and proof](../LSV/Interval/GeneralTheorem.lean) ·
[Input definitions](../LSV/Interval/Model.lean) ·
[Client proofs and axiom audit](../verification/IntervalAxioms.lean)

This is the open-interval theorem of Section 2 of the French manuscript
*Existence faible et calibration exacte des modèles de volatilité locale stochastique* (V9). The theorem
constructs one law on continuous paths from coefficients and an initial
distribution. It also constructs the reference scalar law. No candidate
conditional moment, forward solution or superposition principle is an input.

```lean
import LSV.Interval.GeneralTheorem

open LSV.Interval MeasureTheory

example {d : Model} {P : Potential d} {D : Directions d}
    (A : Target d) (B : Bounds P D) (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    Nonempty (CalibratedSolution A B μ) :=
  calibrated_weak_existence A B μ hμ
```

## Correspondence with the hypotheses

The price coordinate $x$ is the **logarithm** of price. Let
$w=(t,x,y)$, with $0\le t\le T$ and $y\in I$.

- **Domain and values.** `Model` takes $T>0$ and a nonempty open
  order-connected subset $I$ of the real line. Its chosen point
  `anchor` is the normalization point for $V$ and $1/V$. The fields
  $b,\eta,V,\rho$ are Borel functions of all three coordinates,
  $\eta,V>0$ and $|\rho|\le\rho_*<1$. The formal functions are total.
  A Borel function on the strip can be extended by a constant off it.
  Value bounds hold on the physical domain. A value off the strip cannot
  change an integral along a path that stays inside it.
- **(H) Scalar target.** `Target` bounds $a(t,x)$ above and away from zero.
  At almost every time the specified price section is continuous and has
  two successive weak derivatives with a common bound on the sum of their
  absolute values. `SectionDerivative` uses a locally absolutely
  continuous representative agreeing almost everywhere with the section.
  [TargetSections](../LSV/Interval/TargetSections.lean) relates this
  representation to testing against smooth compactly supported functions.
  There is no time derivative of $a$.
- **(L) Lyapunov function.** `Potential` gives a $C^{1,2}$ function
  $U(t,y)$, with one-sided time derivatives at the endpoints, and a
  measurable $R(t,y)$. Uniformly in price,
  $1+cy^2\le U\le R$ and
  $U_t+bU_y+\eta^2 U_{yy}/2+R\le CU$.
  The union in time of each sublevel is contained in a compact subset
  of $I$. For every $\epsilon>0$ the sum
  $R+|U_t|+|U_y|+|U_{yy}|$ is bounded by $C_\epsilon e^{\epsilon U}$.
  The uniform drift inequality is essential to this statement.
- **Initial law.** `P.Initial μ` means $\mu(\mathbb R\times I)=1$,
  $\int e^x\,d\mu<\infty$ and $\int U(0,y)\,d\mu<\infty$.
  A probability on the strip is represented by its pushforward under
  inclusion. There is no density, independence or lower log-price tail
  hypothesis. Initial point masses in the strip meet these moment conditions.
- **(C) Derivatives.** `Directions` supplies Borel versions of the
  section derivatives $\ell=\partial_x\log V$,
  $a_Y=\partial_y(\eta^2)$ and $k_Y=\partial_y(\rho\eta\sqrt V)$.
  The section representatives are locally absolutely continuous for
  almost every choice of the other variables. The two derived fields
  `drift` and `mixed` are $(b-a_Y/2)/\eta$ and $k_Y/\sqrt V$.
- **(C) Bounds.** For $P_{yz}=V(t,x,y)/V(t,x,z)$, the bound in
  `Bounds.entropy` is
  $$(|b|+\eta^2)^h+\mathrm{drift}^2+\mathrm{mixed}^2+
       P_{yz}\ell^2\le C(R(t,y)+R(t,z)).$$
  The exceptional null set in $(t,x,y)$ is independent of $z\in I$.
  `Bounds.growth` records the pointwise part for $(|b|+\eta^2)^h$,
  as required by the convention on value bounds in Section 2. A common
  constant can be obtained by taking a maximum. `Bounds.powers` bounds
  $\eta^{-2\beta}+P_{yz}^{\beta}$ pointwise by
  $C_\beta(R(t,y)+R(t,z))$ for every $1<\beta<\beta_*$.
  The same $U,R$ and $1<h<\beta_*$ work throughout. The upper endpoint
  belongs to `WithTop ℝ`, so $+\infty$ is allowed.

## Reading a solution

Fix a witness `S : CalibratedSolution A B μ`. The fields below use
the same `S.law` and `S.p`.

| Claim | Lean fields and precise meaning |
| --- | --- |
| Canonical realization | `initial` gives the joint law at zero. `sde` uses the relative completion of the natural filtration of the pair. `nonexit` places the almost-sure quantifier outside the quantifier over the whole interval of time. |
| Two drivers and the product | `sde.priceBrownian` and `sde.factorBrownian` give Gaussian increments independent of the past in that filtration. `sde.correlation` says that the product minus the time integral of $\rho$ is a martingale. |
| Stochastic equations | `sde.priceIto` and `sde.factorIto` identify the continuous local Itô integrals. `sde.equations` gives both integral equations at every time on a common event of probability one. |
| Integrability | `coefficients` integrates $A,\rho\eta\sqrt A,\eta^2,b$ against time times the path law. The price drift is $-A/2$. |
| Exact moment | `denominator` gives a positive Borel version. `exact` gives both integrabilities and equality to conditional expectation given the current log price at almost every time. |
| Every maturity | `calibration` identifies the law with `S.target.Q` for every $t\in[0,T]$. `S.priceDensity` is Borel, continuous and strictly positive in price, bounded by $C/\sqrt t$ for every $0<t\le T$. `price` asserts true martingality of the exponential. |
| Joint density | `occupation` is an equality of measures. `slices` gives the joint law for almost every time. `density_zero` expresses the zero extension off the strip. `density_integrable` includes the entire time horizon. |
| Spatial derivatives | `regularity` gives the two whole-plane Sobolev estimates simultaneously. `raw_derivatives` also gives the integrable weak derivatives directly on each positive-time slab. |

The [effective variance](../LSV/Interval/Conditioning.lean) is literally
$a(t,x)V(t,x,y)/M(t,x)$, with `M = d.denominator S.p`.
[ExactMoment](../LSV/Interval/PathConditioning.lean) uses the pullback
of the Borel sigma algebra by evaluation of the first component at the
current time. The same denominator occurs in the
[stochastic equations](../LSV/Interval/StochasticEquation.lean).
The [scalar solution](../LSV/Interval/ScalarConstruction.lean) starts at
the first marginal of $\mu$. It has its own scalar path space. The
calibration field ties its one-time laws to the selected pair.

For $f=$ `d.extended S.p`, [Sobolev](../LSV/Interval/SobolevExistence.lean)
expresses the mixed norms by components. The root $f^{1/r}$ and both
spatial weak derivatives belong to $L^r(dt\,dx\,dy)$ on $[\delta,T]$.
For $f$ and both of its spatial weak derivatives the spatial $L^1$
norm is in $L^r(dt)$. [DirectionalRegularity](../LSV/Interval/SobolevDirection.lean)
records the weak identities on almost every time slice, the measurable
derivative fields and the inverse chain rule. This is the componentwise
meaning of the two Bochner space conclusions. Integrability in time at
order one follows also from finiteness of the time interval.

The chosen density precedes both $\delta>0$ and $r$.
[Bounds.allows_finite and Bounds.allows_infinite](../LSV/Interval/Gradient.lean)
prove that $1<r<2$ and $r/(2-r)<\beta_*$ give precisely
$1<r<2\beta_*/(1+\beta_*)$ for finite $\beta_*$ and $1<r<2$ otherwise.
The endpoint is excluded.

## Proof route

The steps below describe the original proof. The
[ambient moment proof](PREUVE_DIRECTE.md) replaces the finite systems and
identifies the planar equation directly. Both constructions use the same
scalar input and the path arguments in steps 3 and 4.

1. Construct the scalar diffusion and its density. Keep that marginal
   fixed while solving the finite equations in an exponential family.
   The [finite-dimensional construction](../LSV/Interval/GalerkinExistence.lean)
   and the [energy estimate](../LSV/Interval/DissipativeExistence.lean)
   produce conditional densities and uniform estimates.
2. Use a single strong limit to identify the calibrated fluxes in the
   [interior equation](../LSV/Interval/InteriorExistence.lean).
   Pass weak derivative identities to the zero extension, then use
   truncated logarithmic barriers to obtain the
   [equation on the plane](../LSV/Interval/PlanarExistence.lean).
3. [Change time](../LSV/Interval/ClockEquation.lean) using one plus the
   expected absolute generator coefficients. This gives bounds in mean for
   the selected curve. The linear Gaussian approximation and path-limit
   arguments adapt the whole-space construction in `LSV.Classical` to that
   normalized equation. [Superposition](../LSV/Interval/Superposition.lean)
   returns to the physical clock. The
   [maximal barrier argument](../LSV/Interval/PathConfinement.lean)
   upgrades marginal support to simultaneous confinement.
4. [Reconstruct the Brownian integrals](../LSV/Interval/PathSDE.lean).
   The [local price martingale](../LSV/Interval/PathPrice.lean) has
   constant expectations by calibration and the scalar estimate.
   Transfer the conditional expectation through the joint law.

This result does not assert uniqueness of the nonlinear path law, strong
realization, strict positivity of the joint density or convergence rates.
The [three applications](INTERVAL_COROLLARIES.md) derive the real, positive
and time-dependent Heston corollaries from this theorem. Kernel checking applies
to the formal proof. The correspondence above explains the mathematical
interpretation of its definitions.

## Verification

With the pinned dependencies available, run

```sh
lake build LSV.Interval.GeneralTheorem
lake env lean verification/IntervalAxioms.lean
```

The client audit checks every declaration originating in the imported
`LSV.Interval` modules, including generated auxiliaries, for transitive
axioms outside `propext`, `Classical.choice` and `Quot.sound`.
The full `./scripts/verify.sh` also checks library-wide compatibility.

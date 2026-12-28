# Backward comparison with factor variance measurable in time

## Result

In [variable factor variance](VARIABLE_FACTOR_RESOLVENT.md)
remove the entire time approximation requirement on $D=\eta^2$.
The variance can be Borel in time, with arbitrary positive uniform
lower and finite upper bounds. Keep its uniform spatial Lipschitz
bounds and the other hypotheses of the chosen theorem. In the
single-label version uniform continuity in price, uniformly in
time and factor, suffices in place of price Lipschitz continuity
of $D$. The factor Lipschitz bound is retained.

This gives the same one-time comparison and the same conditional
path conclusion. We prove it by replacing the frozen energy estimate
with a short-interval dual estimate. All norms without time indices
in the dual estimates are over space-time.

## 1. The backward estimate

On $I=[s,r]$ of length $h\le1$ use the zero-terminal-value problem
$$
 -2\phi_t-K\phi_{xx}-D\phi_{yy}+\lambda(t)\phi=f .
 \tag{1}
$$
Here $K>0$ is fixed, $f\in L^2$, and the nonnegative damping is
bounded on the interval but the estimates below are independent
of its bound. For a vector use a separate damping per component.
Initially take $D$ spatially Lipschitz. Reverse time to a zero
initial value problem with $+2\phi_t$.

Testing by $-\phi_{yy}$ gives, without differentiating $D$,
$$
 \sup_t\|\phi_y(t)\|_2^2+\|\phi_{xy}\|_2^2+\|\phi_{yy}\|_2^2
 \le C_K\|f\|_2^2 .
$$
Indeed the two positive integrals have coefficients $K$ and $D$
and the damping gives a nonnegative gradient term. Move
$D\phi_{yy}$ to the right and test the remaining equation by
$-\phi_{xx}$ and then by $\phi$. Cauchy-Schwarz and the zero
initial value give
$$
 \sup_t\|\phi(t)\|_{H^1}+\|\nabla^2\phi\|_2\le C_K\|f\|_2 .
 \tag{2}
$$
These bounds justify existence in $L^2_t H^2\cap H^1_t L^2$ by
continuation from the constant heat operator. More explicitly
interpolate $D$ from a positive constant and $\lambda$ from zero.
The equation bounds $\|\phi_t\|_2$ with a constant allowed to
depend on the damping bound. The resulting uniform inverse estimate
in the zero-trace space gives invertibility in finitely many
Neumann steps from the constant case, which follows by spatial
Fourier transform. Time smoothing in that space justifies the
tests, with $H^1$ traces. No time derivatives of coefficients
are taken.

Now test the full equation by $-2K\phi_{xx}$. After time integration
drop the nonnegative terminal energy in reversed time and the
damping. Use $-2K f\phi_{xx}\le |f|^2+K^2|\phi_{xx}|^2$.
The identity
$$
 \int D\phi_{yy}\phi_{xx}
 =\int D\phi_{xy}^2+
   \int D_y\phi_x\phi_{xy}-\int D_x\phi_x\phi_{yy}
$$
follows by two integrations by parts. The last two terms cost
$C\sqrt h\|f\|_2^2$ by (2). Consequently
$$
 K^2\|\phi_{xx}\|_2^2+2K\|\sqrt D\,\phi_{xy}\|_2^2
 \le (1+C_K\sqrt h)\|f\|_2^2 . \tag{3}
$$
The leading constant tends to one even with arbitrarily fast time
oscillations. Also $\|\nabla\phi\|_4\le C_K\|f\|_2$ by planar
interpolation and (2).

## 2. Dual contraction with an initial trace

Suppose in distributions
$$
 2v_t+\lambda v=\partial_{xx}U+2\partial_{xy}W+
 \partial_{yy}(Dv)+\sum_i\partial_i F_i+F_0 ,
$$
with $v$ and fluxes square integrable on the interval and trace in
$H^{-1}$. Suppose the principal pair satisfies
$\|U\|\le M\|v\|$ and
$\langle U,v\rangle-\|W/\sqrt D\|^2\ge c\|v\|^2$,
as in the preceding note. Select $K$ so that
$\theta^2=1-2c/K+M^2/K^2<1$. Pair with (1). The initial term
is $2\langle v(s),\phi(s)\rangle$ and the remaining second-order
term is
$$
 \int (U-Kv)\phi_{xx}+2W\phi_{xy}.
$$
By (3) its absolute value is at most
$\theta(1+C_K\sqrt h)^{1/2}\|v\|_2\|f\|_2$.
All pairings follow by density, using (2) and the negative Sobolev
trace. If the lower-order fluxes at each date have spatial norms
bounded by $B(t)\|v(t)\|_2$, they cost at most
$C_K\|B\|_{L^2(I)}\|v\|_2\|f\|_2$ by (2).
For small $h$ and small $\|B\|_{L^2(I)}$ both contributions
together are a strict contraction. Taking the supremum over unit
$f$ gives
$$
 \|v\|_2\le C\big(\|v(s)\|_{H^{-1}}+\mathcal R\big). \tag{4}
$$
Here $\mathcal R$ can include the $L^2$ norms of additive errors
in any second, first or zeroth order flux, and the $L^{4/3}$
norm of a first-order error by the last estimate of section 1.
The constants are independent of the damping bound.

For $D$ only uniformly continuous in price, use in (1) a spatial
price mollification $D_0$ within $e$ in supremum norm. The gap
persists with $c/2$ for small $e$. The additional second-order
error costs $e C_K\|v\|_2\|f\|_2$ by (2), whose constant does
not involve derivative bounds. Choose $e$ first, then $h$ in
(3) for that fixed mollification. This proves the claimed variant.

## 3. Application from measure data

Use the notation of [moving centers](CORRELATED_MOVING_CENTER.md)
and [two negative energies](TWO_NEGATIVE_ENERGIES.md). The algebra
of the fluxes, their gaps and the product rules are exactly those
of variable factor variance. We detail how to use (4) in place
of an energy differential inequality.

* For factor-only convolution $v=d^\epsilon$, the principal pair
  is $Av,\rho\eta\sqrt A\,v$. Put the convolved reference errors
  and all three commutators into $\mathcal R$. Their $L^2$
  bounds are uniform as in variable factor variance. For the
  factor drift error $g=(bd)^\epsilon$ one has
  $\|g(t)\|_1\le C$ and
  $\|g(t)\|_2\le C(\|v(t)\|_2+2\|r(t)\|_2)$, where $r$ here
  denotes the reference density. Hence
  $\|g\|_{4/3}^{4/3}\le C\int_I(\|v(t)\|_2^{2/3}+
  \|r(t)\|_2^{2/3})dt$. The second term is integrable even
  at zero in the single-center case since $\|r(t)\|_2\le Ct^{-1/2}$.
  The first gives a cost at most $C\|v\|_2^{1/2}$ in (4),
  absorbable by Young. In the finite-label case start on positive
  strips with the uniform initial Fourier trace there. Thus weak
  compactness gives the same unsmoothed integrability. Convolved
  initial traces on each positive piece are uniformly bounded
  by the price marginal Fourier estimate in
  [finite mixtures](FINITE_LABEL_ENERGY.md).
* In the single-center case apply (4) without convolution on
  $[0,s]$ for small $s$. The reference errors have squared
  integral $O(s)$, and the true drift is now a lower order term.
  Thus $\int_0^s\|d\|_2^2\le Cs$. Apply (4) to the truncated
  center products using the product rule and this estimate, giving
  $\int_0^s\|Zd\|_2^2\le Cs$ after Fatou. Both negative trace
  energies at $s$ are also $O(s)$: for each unscaled unknown
  $v=d,Zd$, its equation bounds $\int_0^s\|v_t\|_{H^{-2}}^2$
  by $Cs$ from these same flux estimates. Integrate the chain
  rule for $\|v\|_{H^{-1}}^2$ from zero and use Cauchy-Schwarz.
  On later pieces or for finite labels use the same truncations
  with the positive initial traces, as in the linked proofs.
* For the initial pair $(d,Zd/b_*)$ use damping $0$ in the first
  component and $2b_*'/b_*$ in the second, where $b_*=t^\alpha$
  or the increasing width of finite mixtures. It is bounded on
  every compact positive initial subinterval. The lower order
  coefficient is $C(1+b_*^{-1})$ in $L^2$ near zero. Apply
  (4) from any positive date to a fixed sufficiently small end
  date, with no additive errors. The right side tends to zero
  by the two traces, while the constants remain uniform.
* On the remaining strip the principal gap of
  [common projection](COMMON_MIXED_PROJECTION.md) holds with
  the mixed norm divided by $\sqrt D$. The projected remainder
  is still first order. Apply (4) successively on finitely many
  short pieces. The trace is zero at each new left endpoint
  by continuity. The one-time and path conclusions follow as
  before.

This removes a regularity requirement on the primitive factor
variance in time. It does not derive the reference estimates,
allow arbitrary initial factor laws or remove uniform ellipticity.
The proof is analytical without Lean verification.

[Unbounded factor transport](UNBOUNDED_FACTOR_TRANSPORT.md) allows a globally Lipschitz unbounded drift plus a bounded Borel term.

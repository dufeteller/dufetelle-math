# Absorbing price concentrations by both Fisher dissipations

This is a conditional analytical extension of [price comparison](PRICE_CURRENT.md).
Keep its model, strip regularity and initial lower bound. **Replace**
its pointwise current assumption as follows. Symbols $s,S,h,k,q,\beta$
are as there. Put $W=S^2+|\beta|S$ and $z=(x-x_0)/\sqrt t$.

[Mixed diffusion](MIXED_CURRENT.md) extends this argument to some correlations vanishing at the initial time.

## Hypotheses replacing the current bound

At each time partition price into intervals $I$ given by
$\int_0^z(1+|u|)du\in[j,j+1)$ for integers $j$. Their lengths
$r$ are uniformly comparable to $\sqrt t/(1+|z|)$ throughout each
interval. Write $w_I=\int_I W\,dx$.

1. For the reference flux assume a decomposition
   $ks=kb_0+\partial_y(kT_0)$ in the factor variable,
   with $|T_0|\le C$, $|b_0|\le L(t,x)$ and
   $\sup_{t,I}\int_I (|\beta|+L)dx<\infty$.
   This includes $T_0=0$ for scores bounded in the factor with a
   locally integrable price envelope. It also permits unbounded
   scores. For example a summand $\alpha(y-\mu)$ under a Gaussian
   conditional flux of variance $\sigma^2$ and mean $\mu$ uses
   $T_0=-\alpha\sigma^2$. This illustrates the decomposition only.
2. Require
   $$
     A(t)=\sup_I \frac{w_I/r+w_I^2}{1+\inf_I |z|^2}
       \ \in L^1(0,T).
   $$

Then the two path laws coincide. The second condition admits narrow
price spikes. For instance on a central cell for $t<1$ a potential
$W=t^{-2}$ on a fraction $t^2$ of the cell and zero elsewhere
has bounded $A$ although its pointwise maximum is not integrable.
This example concerns the potential, not a constructed solution.
The decomposition is an additional condition, so no unconditional
ordering of the two comparison criteria is asserted.

## Differentiating the Hellinger distance

Write $P=h/q$, $R=k/q$, $H^2=\int(\sqrt P-\sqrt R)^2dy$,
$Y^2=\int P|\ell_y|^2dy$, $X^2=\int P D^2dy$, with $\ell,D$
as in price comparison. The production estimate there holds with
$H$ in place of the truncated entropy square root, since the actual
estimates use only Hellinger distance, including after inverse tilt.
Retaining both dissipations gives
$$
 2E'\le CE-c\int q(X^2+Y^2)dx+C\int qWH^2dx.
$$
The new point is a spatial estimate for the same $H$. Put
$u=\sqrt{P/R}$. Since $a(\log R)_x=s+\beta(n/v-1)$,
$$
 (H^2)_x=\int R(u-1)u\ell_x\,dy+
 a^{-1}\int R(u-1)^2[s+\beta(n/v-1)]\,dy.
$$
The first term costs at most $H(X+C|\beta|H)$ by the definition
of $D$ and $|\Delta|\le CH$. For the score term integrate its
factor derivative by parts **before** Cauchy-Schwarz:
$$
 \int R(u-1)^2s=\int Rb_0(u-1)^2-\int RT_0(u-1)u\ell_y .
$$
The cost is at most $L H^2+C H Y$. To justify the identity truncate
in the factor variable. The cutoff derivative costs at most a constant
times the tail mass of $P+R$. All remaining products are integrable
on positive compact price strips by the stated regularity and bounds.
This yields
$$
 |(H^2)_x|\le C H(X+Y)+C(|\beta|+L)H^2 .
$$
No division by $H$ at zeros is required.

## Cell estimate and closure

On a cell put $M=\int_I H^2dx$, $D_I=\int_I(X^2+Y^2)dx$.
Integrating the preceding inequality with an integrating factor in
either direction from a point with $H^2\le M/r$ gives
$$
 \sup_I H^2\le C(M/r+\sqrt{M D_I}).
$$
The exponential factor is uniformly bounded by hypothesis 1.
Also $\sup_I q\le C\inf_I q$ by integrating
$(\log q)_x=(\beta-a_x-a)/a$. Consequently for any $\eta>0$,
$$
 \int_I qWH^2\le \eta\int_I q(X^2+Y^2)
  + C_\eta(w_I/r+w_I^2)\int_I qH^2 .
$$
Indeed multiply the supremum estimate by $w_I\sup_I q$ and
apply Young to the mixed term. Summing with sufficiently small
$\eta$ leaves $CA(t)\int q(1+z^2)H^2$. Since $H^2\le2$ and
$\int qH^2\le CE$, the Gaussian splitting and Osgood argument of
price comparison apply unchanged. Its joint trace proof and the
passage from marginal to path laws do not use the former pointwise
bound.

## What the integrated estimate still misses

Even on one central cell, the [integrated estimate](RESIDUAL_CURRENT.md)
alone does not supply hypothesis 2. To isolate time concentration
take dyadic times $t_n=2^{-n}$, $n\ge2$, and a scalar potential
$S^2=t_n^{-5/2}$ throughout the central cell for
$t_n<t<t_n+t_n^3$, zero otherwise. For a Gaussian price marginal
the cell has constant probability. Thus the integral against $q$
up to time $T$ is $O(\sqrt T)$, yet the integral of $w_I^2$ for
$W\ge S^2$ on the nth pulse is at least a constant times
$t_n^3 t_n t_n^{-5}=t_n^{-1}$. These are scalar test functions,
not a counterexample to uniqueness. The integrated estimate also
controls only the own-law part of $S^2$. Both issues remain when
attempting to deduce this criterion directly from the model.

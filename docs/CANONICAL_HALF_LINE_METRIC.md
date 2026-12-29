# Canonical half-line metric, mixed pairing and physical parameter derivatives

Use [cutoff-independent coercivity](CUTOFF_INDEPENDENT_THRESHOLD_METRIC.md).
The auxiliary metric can be defined without subsequence selection,
and the assumption $K\in H$ in Section 5 there is unnecessary.
This is a statement about the threshold operator, not yet the full
stochastic equation.

## 1. Spaces and a frequency estimate

On $0<z<\infty$ let $w=z^{-q}$ below one and $w=z^p$ above,
$q>2$, $p>0$. Write
$$
 H=L^2(w\,dz),\qquad D=L^2(zw\,dz),\qquad
 D'=L^2((w/z)\,dz).
$$
The last two spaces are paired using $w\,dz$. They need not be
nested. Define $JG=\int G$ on $D$. It is bounded with squared
norm $1/q+1/p$. Let
$$
 R_\omega G=(1+i\omega)\int_0^\infty
                    \frac{G(z)}{(z+i\omega)^2}\,dz .
$$
Use complex conjugation in frequency pairings and real spaces
for the metric. Initially take compact inputs away from zero.
The elementary integral
$$
 \frac1{2\pi}\int_{\mathbb R}
 \frac{1+\omega^2}{(z^2+\omega^2)(v^2+\omega^2)}\,d\omega
 =\frac{1+zv}{2zv(z+v)} \tag{1}
$$
follows by partial fractions and continuity on the diagonal.

For $H\times H$ bound the right side by
$((zv)^{-1/2}+(zv)^{-3/2})/4$. The functions $z^{-1/2}$ and
$z^{-3/2}$ are in $L^2(dz/w)$ by the strict exponent bounds.
Thus $R:H\to L^2(d\omega/(2\pi))$ is bounded.
For $D\times D'$ instead use
$$
 \frac{1+zv}{2zv(z+v)}
 \le \frac12\left(v^{-1}+z^{-1}v^{-2}\right).
$$
Here $1,z^{-1}$ are square integrable against $dz/(zw)$,
and $v^{-1},v^{-2}$ against $v\,dv/w(v)$. Hence
$$
 \int |R_\omega G|\,|R_\omega U|\,\frac{d\omega}{2\pi}
 \le C\|G\|_D\|U\|_{D'}. \tag{2}
$$
Finally $\sqrt{1+\omega^2}/(z^2+\omega^2)\le z^{-2}+1/(2z)$
gives $\|RU\|_\infty\le C\|U\|_{D'}$.
These extensions agree on intersections by truncation, with
frequency zero immaterial for $D$ inputs.

## 2. Canonical metric and exact identity

For a probability with CDF $F$ set $K=F-1_{z\ge1}$. Assume
$\|K\|_{D'}\le B$ and mass at least $\theta$ on $[1/L,L]$.
Put
$$
 a_K(\omega)=1+R_\omega K,\qquad
 P_K(G,U)=\operatorname{Re}\int
 \frac{R_\omega G\,\overline{R_\omega U}}{|a_K(\omega)|^2}
 \frac{d\omega}{2\pi}.
$$
By the parent CDF calculation $\operatorname{Re}a_K\ge\theta/L$.
Indeed the formula follows at nonzero frequency directly by
integrating the indicator difference against the probability.
Thus $P_K$ is a bounded positive form on $H$, and also a bounded
pairing on $D\times D'$ by (2).

The split operator $T_0$ is bounded $D\to D'$: use the parent
left Hardy bound and on the right
$\int_1^\infty z^{p-1}(\int_z^\infty G)^2dz
\le(4/p^2)\int_1^\infty z^{p+1}G^2dz$ by integration by parts
and density. Thus $T_F=T_0+KJ$ is bounded $D\to D'$.
The exact identity is
$$
 P_K(G,T_FG)=\tfrac12|JG|^2,\qquad G\in D. \tag{3}
$$
For compact $G$ away from zero, truncate $K$ to $[1/n,n]$,
giving $K_n$ of the clipped probability. For $n$ large the
free output $T_0G$ is supported in that interval. The finite
integral identity in Section 4 of the parent proof is exactly
(3) for $K_n$ by its frequency formula and Plancherel.
Now $K_n\to K$ in $D'$, $a_{K_n}\to a_K$ uniformly, and
$T_{F_n}G\to T_FG$ in $D'$. Use (2) to pass to the limit.
Density in $D$ proves (3) with no graph domain assumption.

Take $c_0=1-2/q$ and the fixed number $b=B^2/c_0$.
Then $Q_K=\langle\cdot,\cdot\rangle_H+bP_K$ on $H$ has a
canonical extension as a pairing on $D\times D'$ by the same
formula. The parent Young estimate gives
$$
 Q_K(G,T_FG)\ge(c_0/2)\|G\|_D^2,\qquad
 \|G\|_H^2\le Q_K(G,G)\le C\|G\|_H^2\quad(G\in H)
$$
where the first inequality is for $G\in D$.
In particular the Riesz operator of $Q_K$ on $H$ maps
$D\cap H$ boundedly into $D$ in the $D$ norm, by testing
against compact inputs in $D'$ and duality.

## 3. Physical derivatives

The parameter map is smooth locally on the open set in $D'$
where $\inf_\omega |1+R_\omega K|>0$ (equivalently use the
essential infimum). Use the fixed $b$ even as the input varies.
For a direction $E\in D'$,
$$
 dP_K[E](G,U)=
 -2\operatorname{Re}\int
 R_\omega G\,\overline{R_\omega U}
 \frac{\operatorname{Re}(\overline{a_K}R_\omega E)}
 {|a_K|^4}\frac{d\omega}{2\pi}.
$$
The $D'\to L^\infty$ bound and Taylor's formula give a remainder
$O(\|E\|_{D'}^2)$ in both bilinear norms, uniformly if the
denominator has a common positive lower bound and perturbations
are sufficiently small. In particular along any locally absolutely
continuous parameter curve in $D'$,
$$
 \|\partial Q_K\|_{H\times H}+
 \|\partial Q_K\|_{D\times D'}\le C\|\partial K\|_{D'}
$$
almost everywhere on the stated family. More generally the same
argument uses just the sup norm of the change in $a_K$.
For the size-biased law this denominator is
$$
 a_K(\omega)=\frac{1+i\omega}{\pi(V)}
                  \pi\left(\frac{V}{V+i\omega}\right).
$$
This formula describes the parameter to be controlled. It does
not assert differentiability for arbitrary conditional probabilities.

## 4. Finite selection for noncompact multiplier values

Suppose uniformly
$\pi(V^{-\gamma})/\pi(V)\le C$ and
$\pi(V^{1+\eta})/\pi(V)\le C$ for $\gamma,\eta>0$ and $V>0$
almost surely. Choose $2<q<2+2\gamma$ and $0<p<2\eta$.
The parent envelope estimates give integrable squared tails
in $D'$ uniformly, including when $\eta\le1/2$.
Consequently the family of size-biased laws has compact closure
in the weak topology on $(0,\infty)$ by tightness, and the CDF
map minus the reference step is continuous there into $D'$ by
dominated convergence at continuity points. The same uniform
envelopes hold on the closure by weak convergence or approximation
at continuity points.

For two such CDFs the fixed metric at the first obeys
$$
 Q_K(G,T_{\widetilde F}G)\ge
 (c_0/2-C\|\widetilde K-K\|_{D'})\|G\|_D^2
$$
by (2) and the rank-one difference. Therefore finitely many
metrics and a smooth partition in finitely many bounded continuous
observables of the size-biased probability suffice for a common
positive margin, exactly by the finite-cover construction in
[finite moment metrics](FINITE_MOMENT_THRESHOLD_METRIC.md).
One may use smooth compact tests: on this tight family they
generate the weak topology. In original conditional variables
these observables are $\pi(V\varphi(V))/\pi(V)$.
Uniformly small errors in these finitely many observables are
allowed after shrinking the cover radii.

This solves the parameter and pairing issue at the operator
level. Controlling those observables along the physical solution,
the singular threshold approximation and the full price and mixed
fluxes remains necessary. No general uniqueness result or Lean
verification is claimed.

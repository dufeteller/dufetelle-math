# A single intrinsic wing average for multiplier dispersion

In [nonconcentrating Fisher comparison](NONCONCENTRATING_FISHER_VARIANCE.md)
keep its strip Fisher modulus, price doubling, joint point and bounded
elliptic coefficient hypotheses. Drop the essential supremum of
conditional dispersion at each time. Write
$$
 R(t,x)=\sqrt{1+(x-x_0)^2/t},\quad
 d(t,x)=\sqrt t/R(t,x),\quad
 B(t,x)=[x-c d(t,x),x+c d(t,x)]
$$
with a fixed sufficiently small $c>0$ within the scalar doubling range.
Set $b(s,l)^2=\mathrm{Var}_{\pi(s,l)}V(s,l,\cdot)$ and define
$$
 U(t,x)=\frac{1}{d(t,x)^2}
 \int_{t-d(t,x)^2}^{t}
 \frac{\int_{B(t,x)} b(s,l)^2 q_s(dl)}{q_s(B(t,x))}\,ds .
$$
A sufficient condition for full path uniqueness is that for every
fixed $\epsilon>0$
$$
 \lim_{t\downarrow0}\sup_{|x-x_0|\ge\epsilon} U(t,x)=0. \tag{1}
$$
The supremum in this statement concerns deterministic window centers,
not pointwise versions of conditional laws. No family of shrinking
relative radii is needed. In fact it suffices to check one sufficiently
small fixed $\epsilon$ with sufficiently small limsup, with thresholds
depending on the proof constants.

## 1. Keep the normalized price average in the weak equation

Use the parent notations $S=N+R$, short time length $At/S^2$ and
price bump radius $c_0\sqrt t/S$. Take $c_0<c/4$.
At base $(t,x)$ let $I$ be the support interval of the price bump.
The only occurrence of the small dispersion in the parent comparison
is in the pure price term of the normalized weak equation. At a date
$s$ its contribution to the $L^1$ derivative bound is at most
$$
 \frac{CS^2}{t}
 \frac{\int_I b(s,l)q_s(dl)}{q_s(I)} .
$$
Indeed normalized multiplier tilting changes the conditional density
in $L^1$ by at most $b/n_2$, convolution is contractive, and doubling
compares the bump mass to that of $I$. The comparison uses $s\ge t/2$
and $d(s,x)$ comparable to $d(t,x)$. No change is needed to the
separate positive-excess estimate, which never used small dispersion.

## 2. The central region is automatic up to a small constant

The finite-branch tail argument retained in the parent proof gives
$\pi_{s,l}(|Y-y_0|^{2\alpha})\le C(\sqrt s+|l-x_0|)^{2\alpha}$
in physical coordinates, where $0<\alpha\le1$ is the factor exponent.
This follows by integrating the conditional Gaussian probability tail
outside the scaled cone. Subtract $V(s,l,y_0)$ in the variance.
For $|x-x_0|<\epsilon$ and $l\in I$ this gives
$b(s,l)\le C(\epsilon+\sqrt t)^\alpha$.
The integrated error is thus at most $CA(\epsilon+\sqrt t)^\alpha$.

## 3. Cover the required wing clock by the single test

For $|x-x_0|\ge\epsilon$, $R\to\infty$ uniformly as $t\downarrow0$,
so $R\le S\le2R$ eventually for fixed $N$. The whole short interval
lies in $[t/2,t]$. Start at $t_0=t$ and take
$t_{i+1}=t_i-d(t_i,x)^2$ until the short interval is covered.
Since $d(u,x)=u/\sqrt{u+(x-x_0)^2}$, on $[t/2,t]$ its ratio
to $d(t,x)$ lies in $[1/2,1]$. Thus at most $4A+2$ intervals
are used. For small enough $t$ even the final overshoot stays above
$t/2$ since $(A+1)/R^2\to0$ uniformly in the wings.

On each piece $I\subset B(t_i,x)$, and the ratio of radii is
bounded by $2c/c_0$. A fixed number of doublings at the integration
date bounds $q_s(B(t_i,x))/q_s(I)$ uniformly, with $c$ chosen small
at the outset. Apply Cauchy–Schwarz in the normalized price measure
and then in time. The integrated error of Section 1 is at most
$$
 C_A \sup_{t/2\le u\le t,\ |x-x_0|\ge\epsilon}\sqrt{U(u,x)} .
$$
Indeed each integrated average is bounded by $d(t_i,x)^2\sqrt{U(t_i,x)}$
times a fixed constant and $S^2d(t,x)^2/t\le4$.

Keep the metric parameter order of the parent proof. After fixing
all smoothing parameters, first choose $\epsilon$ small for Section 2,
then time small for both estimates. This gives the same chi-square
tolerance and critical closure. The later strip argument needs only
bounded dispersion. The result follows on path space.

## 4. A coefficient-only check for intermittent dependence

One can replace $b$ in the test by the full oscillation of $V$
in the factor. For example take
$V=1+\lambda\,1_E(t)\psi(x)H(y)$, with bounded $|\psi|,|H|\le1$,
$H$ Hölder, $|\lambda|<1$, $\psi$ supported in a bounded price set,
and $E$ the union of $[2^{-n},2^{-n}+2^{-3n}]$ for $n\ge1$.
In the wings away from $x_0$, windows meeting this support have
$d(t,x)^2$ between constant multiples of $t^2$ for small $t$.
Their time intersection with $E$ has length $O(t^3)$ by dyadic
spacing, so the averaged oscillation test holds even though the
instantaneous coefficient oscillation need not decay. This checks
the dispersion input only, not the Fisher condition.

This does not infer (1) from unconditional variance estimates. The
remaining Fisher modulus is uniform in time and price windows.
No Lean verification is claimed.

# Rotating factor directions with measurable amplitude

Keep the background hypotheses of [fixed test localization](FIXED_TEST_LOCALIZATION.md)
including the joint point start, full (H), spatial primitive bounds,
bounded ellipticity, strict correlation gap, global score, trace,
kernel and strip comparison inputs. Replace the fixed scalar test
and its moment hypotheses as follows.

Let $F(x,y)$ be a finite vector of bounded Lipschitz profiles. Write
$$
 V(t,x,y)=b(t,x)+\lambda(t,x)e(t,x)^\top F(x,y)
$$
where $e$ has unit length and $0\le\lambda\le C$. All three coefficients
are uniformly spatially Lipschitz and measurable in time. Retain
the uniform positive lower bound on $V$. Assume
$f=R[F]$ is spatially Lipschitz with constant $Ct^{-\kappa}$,
$0\le\kappa<1/2$. For $\Sigma=\operatorname{Cov}_R(F)$ assume
only that for every fixed $K$ its spatial oscillation on distances
$\le Kt$ tends uniformly to zero as $t\downarrow0$.

Use the following one-sided averaged condition on the direction:
$$
 B(t)=\sup_{0<r\le t^2}
 \frac1r\int_t^{t+r}\|e(s,\cdot)-e(t,\cdot)\|_\infty\,ds
 \longrightarrow 0
$$
in measure on shrinking dyadic slabs. If $\lambda$ may vanish,
also require for every $\delta>0$ a $c_\delta>0$ such that
outside dates of vanishing slab fraction, at every $x$ with
$\lambda(t,x)\ge\delta$, each such forward interval has average
$\lambda(s,x)\ge c_\delta$. This is automatic for amplitude
bounded away from zero.

Then the one-time and trajectory uniqueness conclusions of fixed
test localization hold without an entropy growth threshold.
The assumptions on conditional moments and other analytic inputs
are additional.

## 1. A sufficient time condition with no pointwise modulus

It suffices that on $[s,2s]$ the integral of the supremum-norm
translation difference at each lag $0<r\le4s^2$ be bounded by
$Cs^{1-\gamma}\sqrt r$ for some $\gamma<1$.
Indeed dominate the supremum defining $B$ by twice the sum of
forward averages at lengths $4s^2 2^{-j}$, $j\ge0$. Fubini and
the geometric series give slab average $O(s^{1-\gamma})$.
This bound is independent of price and covers arbitrarily short
terminal scales simultaneously.

## 2. Freezing only the direction of the test

Take good dates with $B(t)=o(1)$ and centers where
$v(t,x)=\lambda(t,x)^2 e(t,x)^\top\Sigma(t,x)e(t,x)\ge d$.
Set $p=e(t,x)$, $h=t/(1+|x-x_0|)$ and test with $p^\top F$.
The reference mean $n=b+\lambda e^\top f$ has the required
spatial bound. The mixed moment $R[(p^\top F)V]$ has vanishing
oscillation on each scaled compact by the assumptions on $f,\Sigma$,
uniformly in unit $p$ and at all intervening dates.

The two frozen tests $p^\top F,(p^\top F)^2$ of section 1 of
fixed test localization give
$$
 p^\top\Sigma(t+h^2r,x)p=p^\top\Sigma(t,x)p+O(r)+o(1)
$$
uniformly for $0\le r\le1$. Only vanishing spatial oscillation
of the second moment was needed in the test calculation. Thus
this quadratic form is bounded below by $d/(2\|\lambda\|_\infty^2)$
for small fixed scaled times along the sequence. At the center
$\lambda(t,x)\ge\sqrt d/\|F\|_\infty$ (the zero profile is trivial).
With subscripts denoting evaluation at $(t+h^2r,x)$,
$$
 \int_0^u \frac{a_r}{n_r}
 \operatorname{Cov}_{R_r}(p^\top F,V_r)\,dr
 =\int_0^u\frac{a_r\lambda_r}{n_r}p^\top\Sigma_r e_r\,dr
 \ge c_d u-Cu B(t).
$$
Indeed the error on replacing $e_r$ by $p$ uses bounded covariance
and the definition of $B$. The positive main term uses the average
amplitude condition and ellipticity. This is sufficient for the
two-test elimination, even though the covariance may be negative
at individual intervening dates. The scalar midpoint conclusion
therefore holds at every fixed positive variance threshold on
good dates. No single fixed direction has to work at every date.

## 3. Spatial cutoff with no derivative of the covariance

The spatial oscillation of $v$ over distances $Kt$ is $o(1)$ by
the representation. Convolve $v(t,\cdot)$ at the **constant**
price radius $t$ with a smooth compactly supported probability
kernel. The smoothed variance differs by $o(1)$ uniformly and
its derivative is $o(1)/t$ by subtracting the center value.
For fixed $d$ take the smooth cutoff of the smoothed variance
divided by $d$ as in [two moment localization](TWO_MOMENT_LOCALIZATION.md).
Its high part is contained in $v\ge d/2$ and the low part in
$v\le3d$ for small times. The enlarged cells there stay above
$d/4$ when meeting the high part. The extra term in $tE'$ is
$o_d(1)E/t$, hence $o_d(1)EY$ since $Y\ge c/t$ in the nonzero
case. Its logarithmic average after normalization vanishes.
Use the unrestricted estimate on discarded dates. The remainder
of the conditional gradient and entropy closure is unchanged.
Equality at each date then gives trajectory equality by the
separate fixed-coefficient strip argument.

## Example of the coefficient conditions

Take $F=(\tanh y,\cos y)$ and
$e(t)=(\cos\lfloor\log_2 t\rfloor,\sin\lfloor\log_2 t\rfloor)$.
The directions have bounded variation on enlarged dyadic slabs,
so the translation criterion holds with $\gamma=0$.
Take $b=3$ and any measurable $\lambda(t)\in[1/2,1]$.
This gives a uniformly positive bounded multiplier. The directions
visit opposite half-planes and there is no common increasing order
of the factor levels: comparing $y=1$ with $y=-1$ yields both signs.
This example verifies only the primitive coefficient conditions.
The section estimates and background comparison hypotheses have
not been derived for it. No Lean verification is claimed.

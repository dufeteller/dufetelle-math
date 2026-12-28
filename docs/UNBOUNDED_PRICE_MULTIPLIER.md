# An unbounded multiplier by conjugation and a weighted price operator

> **Scope correction.** [Necessary wing growth](NECESSARY_WING_GROWTH.md) rules out a uniformly bounded reference mean on either wing for the exponential examples under its assumptions. This also excludes an affine log-mean scale. The coefficient checks below do not establish applicability to those examples.

## Conditional theorem

Consider the log price with (H), a common point start, independent
drivers and unit factor diffusion. Let the factor drift be bounded
Borel and uniformly Lipschitz in the factor. Use the common calibrated
price density $q$. Suppose
$$
 1\le W(y),\quad |W'|\le C W,\quad
 c W\le V(t,x,y)\le C W,\quad |\partial_y V|\le C W
$$
with locally Lipschitz profiles. Thus $W$ can grow exponentially.
For this result require both conditional means $m=P(V),n=R(V)$
to be uniformly bounded above. Their lower bounds are automatic.
The competitor need not have an assumed joint density.

Choose $w(y)=\exp(L\sqrt{1+y^2})$ with $L$ large enough that
$W^2/w$ is bounded and $W/w$ square integrable, for example
$L>2C+2$ with the logarithmic derivative bound above.
Write $Z=\tanh(y-y_0)$. Assume the reference density sections satisfy
$$
 \sup_x\|wR\|_2\le C t^{-1/4},\qquad
 \sup_x\|ZwR\|_2=o(1) \tag{1}
$$
near zero, using factor norms and essential suprema.
On positive strips assume approximation in
$L^\infty_{t,x} L^2_y(w^2dy)$ by smooth nonnegative profiles $S$
supported in a bounded factor interval with bounded first time and
first and second spatial derivatives. Each approximation may have
its own constants and support.

Then one-time joint laws agree on the whole horizon. Fixed-reference
uniqueness in law from the initial state suffices for trajectory
uniqueness. This is a separate branch of the comparison argument.
In particular the bound on the competitor mean is an additional
hypothesis, not a consequence of calibration proved here.

## 1. Conjugation and the dual estimate

Write $d=p-r$, $A=aV/m$, $A_r=aV/n$, $L_p=A p-A_r r$.
Multiplication by $e^{x/2}$ changes the price operator
$\partial_{xx}+\partial_x$ into $-P_0$ where
$P_0=-\partial_{xx}+1/4$. Thus for $v=e^{x/2}wd$ the principal
terms of $2v_t$ are
$$
 -W P_0 U+v_{yy},\qquad U=e^{x/2}wL_p/W .
$$
The remaining terms are a factor divergence and a zeroth order
term with bounded coefficients times $v$, by the product rule and
the bounded logarithmic derivatives of $w$ through order two.
All manipulations may first be made against compactly supported
tests.

On a short interval of length $h$ use the backward problem
$$
 -2\phi_t+K W_N P_0\phi-\phi_{yy}+\lambda(t)\phi=f,\qquad
 W_N=\min(W,N)
$$
with zero terminal value and bounded nonnegative damping.
Vector components may have separate dampings. Constants are
uniform in $N\ge1$ and the damping bound. After time reversal
test by $K W_N P_0\phi$. Write
$B_N=\|\sqrt{W_N}P_0^{1/2}\phi\|_2^2$ at each time.
The time term gives $K B_N'$. Integration in $y$ yields the
positive term $K\|\sqrt{W_N}P_0^{1/2}\phi_y\|_2^2$ and an error
bounded by half that term plus $C_K B_N$, since
$|W_N'|\le C W_N$. Here $P_0^{1/2}$ acts only in price.
Thus Young and Grönwall give $\sup B_N\le C_K\|f\|_2^2$
and, by retaining the coefficient in
$2\langle f,KW_NP_0\phi\rangle\le\|f\|^2+\|KW_NP_0\phi\|^2$,
$$
 \|K W_N P_0\phi\|_2^2\le(1+C_K h)\|f\|_2^2 . \tag{2}
$$
Move the price term to the right and test by $-\phi_{yy}$ to get
$\sup\|\phi_y\|_2+\|\phi_{yy}\|_2\le C_K\|f\|_2$.
These estimates control $L^2_t H^2$ and $L^\infty_t H^1$.
For fixed $N$ existence follows by continuation from a constant
profile exactly as in [backward duality](BACKWARD_FACTOR_DUALITY.md),
interpolating $W_N$ with one. The time derivative bound may depend
on the damping. For terminal value $g$ smooth and compactly supported
the same tests add $C_K\|g\|_{\mathcal H}^2$ to the squared bounds,
where
$$
 \|g\|_{\mathcal H}^2=\int W(|g_x|^2+|g|^2/4)+|g_y|^2\,dx\,dy
$$
with the integral understood over the whole sum.

Suppose $\|U\|\le M\|v\|$ and $\langle U,v\rangle\ge c_0\|v\|^2$.
Then $\|U-Kv\|\le K\theta\|v\|$ with $\theta<1$ for large $K$.
Pair against the backward solution cut off only in $y$ at radius
$R_0$, taking $N$ large enough for $W_N=W$ on that support.
Price differentiation never hits this cutoff. The factor cutoff
errors vanish by the uniform dual bounds. For fixed factor cutoff
one may first remove a price cutoff since $W$ is then bounded.
By (2) the principal error costs at most
$\theta(1+C_K h)^{1/2}\|v\|_2\|f\|_2$.
Exactly as in backward duality, for lower order coefficients bounded
in spatial operator norm by $B(t)$, short length and small
$\|B\|_{L^2_t}$ give
$$
 \|v\|_{L^2_{t,x,y}}\le C(\|v(s)\|_{\mathcal H^*}+\mathcal R).
 \tag{3}
$$
Here $s$ is the left endpoint and $\mathcal R$ includes $L^2$
errors in the normalized flux $U$ or lower order terms.
The factor cutoffs are uniformly bounded on $\mathcal H$.
Testing with $f=0$ and arbitrary compact terminal data gives the
terminal $\mathcal H^*$ bound by the same right side plus
$C(1+\|B\|_2)\|v\|_2$. This uses the cutoff argument of
[transport duality](UNBOUNDED_FACTOR_TRANSPORT.md).
No global integrability of $Wv$ is needed.

## 2. Integrability and initial trace

Put $H=(A-A_r)r$. Bounded factor drift and diffusion give all fixed
exponential moments of $|Y|$ and displacement moments of order $j$
bounded by $C_j t^{j/2}$. The scalar Gaussian upper bound gives
$\sup_x e^x q_t(x)\le C t^{-1/2}$. By subtracting $V(t,x,y_0)$,
the derivative bound and conditional Jensen give
$\int q|m-n|^2\le Ct$. Hence
$$
 \|e^{x/2}wH/W\|_2^2\le C,\qquad
 \|e^{x/2}ZwH/W\|_2^2\le C
$$
in space near zero by (1). Both remain bounded on positive strips.

First convolve the conjugated weighted equation only in the factor.
The positive measure $e^{x/2}w(p+r)$ has price marginal with
squared $L^2_x$ norm at most $Ct^{-1/2}$ by conditional Jensen,
the scalar bound and the factor moments. Thus the convolved
difference at radius $\epsilon$ has square norm at most
$C\epsilon^{-1}t^{-1/2}$.
For the price term use normalized smoothed flux
$(WU)^\epsilon/W$. Its diagonal part differs from
$(A/W)v^\epsilon$ by at most $C\epsilon$ times the smoothing of
the positive weighted measure, since for $|y-y'|\le\epsilon\le1$
we have $|A(y')-A(y)|/W(y)\le C\epsilon$.
The additive normalized forcing has uniformly bounded $L^2$ norm
by local comparability of $W$. The lower order coefficients from
the factor product rule are uniformly Lipschitz in $y$ (use the
divergence form for the drift), giving the same vanishing
commutator estimate. The convolved initial difference is zero.
The weak dual tests are valid after spatial cutoff since the
smoothed equation has locally square integrable fluxes and
distributional traces. Weighted continuity against compact tests
follows from path continuity and the stated moments.

Apply (3) with the uniformly positive bounded diagonal $A/W$.
Weak compactness gives $v\in L^2$ near zero. Reapply (3) without
smoothing on $[0,s]$ to get
$$
 \|v\|_{L^2([0,s]\times\mathbb R^2)}+\|v(s)\|_{\mathcal H^*}
 \le C\sqrt s .
$$
The same holds for $Zv$ by the bounded factor derivatives of $Z$,
since the additional factor terms cost $C\|v\|_2$.
For integrability on later short pieces the smoothed initial
traces are uniformly bounded in $H^{-1}$ by the price marginal
Fourier estimate of [finite mixtures](FINITE_LABEL_ENERGY.md)
applied to the weighted measures. This controls $\mathcal H^*$
as $W\ge1$. Thus the weighted integrability holds throughout.

## 3. Initial contraction

Take the pair $(v,t^{-\alpha}Zv)$ with $1/4<\alpha<1/2$.
As in [two energies](TWO_NEGATIVE_ENERGIES.md), the rank-one
term uses $l=\int Vd\,dy$ with the constant $V(t,x,y_0)$
subtracted. Its scalar functional after conjugation has norm at
most $Ct^\alpha$ since
$$
 \int\frac{|V-V(t,x,y_0)|^2}{w^2(1+t^{-2\alpha}Z^2)}\,dy
 \le C t^{2\alpha}.
$$
Indeed $|V-V(t,x,y_0)|\le C W |Z|$ by local Lipschitz continuity
and the envelope. By (1) the relative error in the normalized
pair of price fluxes is at most
$C(t^{\alpha-1/4}+\sup_x\|ZwR\|_2)=o(1)$.
Apply (3) with damping $2\alpha/t$ in the second component
from positive dates. The lower order cost is $C(1+t^{-\alpha})$,
square integrable. The two terminal estimates above give vanishing
left endpoint norm as the initial date tends to zero. This proves
initial equality.

## 4. Positive strips

Choose $s=S+\delta W/w^2$ with approximation error at most
$\delta$ in the stated norm. For this step assume $W$ smooth with
bounded $W'/W,W''/W$, or replace it **in this weight only** by a
smooth comparable profile obtained by convolution at unit scale.
Write $w_1=\sqrt{W/s}$ using the same smooth profile in numerator
and denominator. For clarity one can choose that smooth comparable
profile as the envelope $W$ from the outset, since all hypotheses
are invariant under this replacement. Then $w_1$ is comparable
to $w$ and has bounded relative derivatives on the strip for fixed
approximation. Its price and time derivatives vanish outside the
compact factor support of $S$. Consequently differentiating the
price multiplier produces lower order terms with bounded coefficients
there, even in the presence of $W$.

Put $n_s=\int Vs$, $v_1=e^{x/2}w_1 d$, $f=d/s$.
Then $|n_s-n|\le C\delta$ by $V/w\in L^2$, and
$\|w_1(R-s)\|_2\le C\sqrt\delta$.
Replacing $R/n$ by $s/n_s$ in the exact price flux
$A(d-Rl/n)$ costs $O(\sqrt\delta)\|v_1\|_2$ after multiplication
by $e^{x/2}w_1/W$, using $|l|\le C e^{-x/2}\|v_1\|_2$.
The inner product of the replaced normalized flux with $v_1$ is
$$
 e^x(a/m)\left[\int Vs f^2-l^2/n_s\right].
$$
The bracket dominates $c\int Ws f^2$ because $V\ge cW$,
$\int sf=0$ and
$\int Ws f^2\le 2(1+\int Ws\int(s/W)/(\int s)^2)
\int Ws(f-b)^2$ for every constant $b$, by Cauchy-Schwarz.
The prefactor in this last inequality is uniformly bounded.
The normalized flux is also bounded in norm relative to $v_1$.
Thus choosing $\delta$ small gives the strict gap in (3).
The strip starts at equality and finite iteration finishes the
comparison. Common conditional means give the fixed-law conclusion.

The bounded conditional means, independent drivers, reference
concentration and approximation are extra. This does not yet
cover general unbounded LSV models under (H), (L), (C).
This argument is analytical and not Lean-certified.

[Weighted mixed duality](WEIGHTED_MIXED_DUALITY.md) includes strict correlation and envelopes that approach zero.

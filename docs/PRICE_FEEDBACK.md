# Price-dependent drift and diffusion of the factor

This extension of [moving correlation](MOVING_CORRELATION.md) drops
autonomy. It uses an exponential upper tail and a logarithmic
uniqueness estimate. The comparison is for the original calibrated
equation, from a price atom to equality of path laws.

The [profile perturbation argument](PROFILE_PERTURBATION.md) permits nonmonotone unbounded multipliers depending on time and price.

## Assumptions

Keep the target, initial law, $V=Y$ in level coordinates, scale $B$,
strict signed test on the reference, normalized reference moments,
and small correlation assumptions of that note. Keep the two
unconditional moment assumptions on solutions, with the additional
bound $\sup_t E e^{a_0Y_t}<\infty$ for some $a_0>0$.
Allow $b(t,x,y)$ and $d(t,x,y)=yg(t,x,y)$ with the same factor
bounds uniform in price, including $g-2b\le-c+C y$. Suppose they
are locally Lipschitz in price with
$$
 |g_x|\le K,\qquad |b_x|\le K(1+y)
$$
almost everywhere in price for all time and level values. There is
no smallness constraint on $K$. The correlation threshold may depend
on the data. A fixed monotone change of the original factor is still
allowed provided all transformed assumptions hold.

The additional exponential bound follows for instance from an
exponential initial moment. Indeed if $b\le C(1+y)$ and $g\le C$,
choose $0<r(0)\le1$ within that moment and $r(t)=r(0)e^{-2Ct}$.
The drift of $\exp(r(t)Y_t-Ct)$ is nonpositive by Ito's formula.
Localization and Fatou give the bound with $a_0=r(T)$.
No implication from HLC to the full reference assumptions is claimed.

## Two different powers

Use a sufficiently small $\eta>0$ as in the moving correlation proof
but modify the nonlinear weight to
$$
 W(v)=\max(v^{-2-\eta},1),\qquad
 w=W(y/B),\qquad v=y/B.
$$
Only the lower exponent is perturbed. In the signed calculation
keep the upper log primitive unchanged, with zero exponential power.
The perturbation error on the lower piece is still bounded by
$C\eta(X+l^2+u^2)$ including the mean multiplier, by the proof of
[the signed criterion](SIGNED_TAIL.md). Above the cut
$\int_1^\infty v d_0^2=\int |r'|^2$ exactly.
Consequently in the notation of the moving correlation note
$$
 mP_*\ge c_0(E+S^2),\qquad E=\int Wv d_0^2,\qquad
 \int_0^1 W e_0^2\le C P_* .
$$
Here $m,n$ are the competing and reference means in units of $B$,
$S=n-m$, and $d_0,e_0$ are the two CDF differences. The last bound
uses exactly the same small-mean annulus as before.
In physical variables $P=\int w FJ_{\rm pr}=a q^2 B P_*$.
All mixed functional estimates remain valid with the factor
$B^\eta$ removed throughout, since the upper part of
$\int v\sqrt W\,dP_2$ only requires a first moment.

For $N\ge2$ we have the pointwise truncated flux estimate
$$
 \int_0^N w J_{\rm pr}^2\,dy\le C N(1+\log N)P .
$$
To see this take $L=\max(1,N/B)\le C N$. If $m$ is below a
sufficiently small fixed threshold then $S$ is bounded away from
zero and $P_*$ is bounded below. Use $|e_0|\le1$ on $[1,L]$.
Otherwise, writing $U_0(v)=\int_v^\infty d_0$, the upper identity is
$m e_0=v d_0+U_0-S(1-G_2)$. The upper log trace $u=U_0(1)$ has
$u^2\le C(E+S^2)$ by Cauchy-Schwarz on the lower piece and
$u=S-l$. Hence
$|U_0(v)|^2\le C(1+\log L)(E+S^2)$ on $[1,L]$.
Since $\int_1^L v^2d_0^2\le L E$, division by $m^2$ gives the claim.

## Increasing the price resolvent parameter

Set $R=(\partial_x+\lambda)^{-1}$, $D=I-\lambda R$,
$U=RF$, $Z=\sqrt w U$, with constant $\lambda\ge1$.
Write $\mathcal E=\int e^x Z^2\,dx\,dy$,
$\mathcal P=\int e^x P\,dx$ and
$\mathcal D=\int e^x(y Z_y^2+Z^2/y)\,dx\,dy$ at each time.
The weighted convolution norm of $R$ in $L^2(e^x w)$ is at most
$C/\lambda$ by the polynomial ratio condition and Young, uniformly
in $y$. This is unchanged by extra powers of $y$ in the measure.
The adjoint of $D$ is uniformly bounded in the mixed test norm by
the same estimate with reciprocal weight.

For $h=b,d$ we have
$R(h F_y)=h U_y-R(h_x U_y)$, first on compact factor strips,
by the measure product rule in [direct comparison](POINT_CUMULATIVE.md).
The diffusion correction after testing is bounded by
$C K\mathcal D/\lambda$, since
$\sqrt{wy}|U_y|$ and $\sqrt{y/w}|(wU)_y|$ have squared norms
bounded by $C\mathcal D$ in the price-weighted measure.
For the drift correction use $|b_x|\le K(1+y)$ to bound its cost by
$$
 (C K/\lambda)(\mathcal D+\mathcal Y),
 \qquad \mathcal Y=\int e^x y Z^2\,dx\,dy .
$$
Indeed the constant part pairs $\sqrt{wy}U_y$ with $Z/\sqrt y$
and the linear part with $\sqrt y Z$. Take $\lambda$ large, depending
on $K$ and the factor reserve. No price derivative of $a$ or of the
conditional means enters this commutator.

The price operator on the flux is $\partial_x+(1-\lambda)D$.
Integration against $e^x wU$ cancels the local zeroth-order terms,
leaving the former negative pairing and weight derivative, plus
$$
 \lambda(\lambda-1)\int e^x w U R J_{\rm pr}\,dx\,dy .
$$
On $y\le N$ the absolute value of this last term is at most
$\mathcal P/4+C_\lambda N(1+\log N)\mathcal E$ by the truncated
estimate. At $y>N$ the weight is bounded for $N\ge2$ by a fixed
polynomial in price. By total mass cancellation and the exponential
factor moment,
$\int |F|\,dx\le C e^{-a_0 y}$ there. The price convolution estimate
of the moving correlation note gives
$\int e^x w U^2\,dx\le C e^{-c_1 y}$ for $y\ge2$.
Since $|J_{\rm pr}|\le C q$,
$\int e^x w |R J_{\rm pr}|^2\,dx\le C t^{-1/2}$ there.
Thus the remaining absolute cost is at most
$C(1+t^{-1/2})e^{-c_2 N}$ after decreasing $c_2>0$.
Also $\mathcal Y\le N\mathcal E+C e^{-c_2 N}$.

## Localization and integrability

On compact strips in positive levels the radial derivative $U_y$
is square integrable even with $e^x$ times fixed polynomial weights.
Here is a justification for using global price norms before removing
the factor cutoff. For a single solution tilt the time marginal in
the factor by the weight $e^{j|X_t|}$ for any fixed $j>0$, without
normalization. Its restriction to a compact positive level strip has
a space-time square integrable density. Indeed pair two independent
copies and dominate the two weights by their path suprema. All moments
of those suprema are finite by the bounded scalar target marginals
and Doob's inequality applied to powers and inverse powers of the
true martingale $e^X$ (use conditional Jensen at the terminal date).
The difference of the factors has uniformly bounded second moments
of its terminal local times, uniformly over levels, by Tanaka,
the square isometry and the drift and moment bounds. On the event
both factors are in the strip the bracket rate is bounded below.
The occupation formula followed by Cauchy-Schwarz therefore bounds
the squared mollifications of the weighted restricted marginal in
space-time, exactly as in the direct argument. Price convolution of
these sections now proves the asserted bound on $U_y$.

Use compact factor cutoffs and first remove the price cutoff on each
strip. The commutator estimates still hold with the squared factor
cutoff, since it commutes with $R$. Differentiating that cutoff gives
an extra product bounded by a small multiple of the cutoff dissipation
plus a constant times $\int e^x y|\chi'|^2 Z^2$. The mixed bound uses
the full finite integrated price pairing and the cutoff test norm
as in the previous proof. All endpoint errors vanish by the same
lower moment and the improved upper decay. In particular
$\int e^x w|FJ_{\rm pr}|$ is time integrable by the Gaussian price
bound. First use the finite full price cost and $\mathcal Y$ to get
integrated global factor dissipation by absorption and Fatou.
One can then pass in the energy identity by dominated convergence
and Cauchy-Schwarz for all gradient products. For the mixed functional
use convergence of the cutoff tests in its integrated test norm.
This gives an absolutely continuous representative of the energy
with zero initial value. Equivalently localize the time identity
against a smooth time test up to the initial date before taking limits.

## Logarithmic closure

After absorbing the weight derivative and the small covariance cost
as in the moving correlation note, for almost every time and every
integer $N\ge2$ we have
$$
 \mathcal E'\le C N(1+\log N)\mathcal E+
 C(1+t^{-1/2})e^{-c_2N}.
$$
Whenever $0<\mathcal E<e^{-2}$ choose
$N=2+\lceil c_2^{-1}\log(1/\mathcal E)\rceil$.
The resulting modulus is bounded by a constant times
$(1+t^{-1/2})\mathcal E\log(1/\mathcal E)
(1+\log\log(1/\mathcal E))$.
Its reciprocal without the time coefficient has divergent integral
at zero by two logarithmic substitutions. Integrate from the last
crossing of an arbitrarily small positive value to the first
crossing of a fixed small one. This proves $\mathcal E=0$, hence
equality of all joint marginals.

## The weighted restart

For path laws use the linear comparison in the preceding note with
$w=y^{-2-\eta}$ everywhere and the new price resolvent.
The denominator $M=Bn$ is bounded below by the reference hypotheses.
The log primitive calculation there also gives
$\int w J_{\rm pr}^2/y\le C P$, since in log coordinates the flux
after removing its multiplier is represented by
$j'+(\eta/2)j$ in this squared norm. Hence the price resolvent
remainder costs $\mathcal P/4+C_\lambda\mathcal Y$.

At weighted restarts $F$ can approach a nonzero mass $F_\infty$.
Put $U_\infty=R F_\infty$. Domination and the unconditional exponential
moment give $\int e^x|U-U_\infty|^2dx\le C e^{-c_3y}$ for $y\ge1$.
On $[N,2N]$ the inequality $|U_\infty|^2\le2|U|^2+2|U-U_\infty|^2$
therefore yields
$$
 N^{-1-\eta}\int e^x U_\infty^2 dx\le C\mathcal E+C e^{-c_4N}.
$$
Since $\int_N^\infty y w\,dy=N^{-\eta}/\eta$, splitting off the
same limit on the full tail gives
$\mathcal Y\le C N\mathcal E+C e^{-c_5N}$.
This also gives integrability before the cutoff passage by taking
$N=2$. At infinity the boundary terms vanish by the weight and
bounded weighted price norms. Thus the logarithmic closure works
at every restart, proving equality of continuous path laws by
cylinder induction.

PriceFeedback records scalar estimates, not the analytic PDE proof.
The extra reference shape test, scale regularity, exponential moment
and small correlation remain outside the general existence hypotheses.

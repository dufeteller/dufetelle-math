# Automatic finite-window Fisher bound for weak conditional densities

Use the assumptions of [weak entropy testing](WEAK_CONDITIONAL_ENTROPY_CHAIN.md)
on each positive strip, the bounded elliptic joint point model
and the global scalar score bound of [explicit tilt](EXPLICIT_CONDITIONAL_TILT.md).
Local bounds for $B_l,C$ and local square integrability of $n_l$
are needed only to justify the entropy test. Their magnitudes do
not occur in the estimate. No initial comparison profile, scalar
score increment or density increment test is used.

In base units $u=s/t$, $l=(X-x)/\sqrt t$, $z=(Y-y_0)/\sqrt t$,
let $R=\sqrt{1+(x-x_0)^2/t}$, $0<d\le1/4$, $\sqrt d\le w\le1$,
$I=\int|\nabla\log f|^2 f\,dz$ interpreted via square roots.
Then
$$
 \int_{1-d}^1\int_{|l|\le4w} I\,dl\,du
 \le K w(1+dR^2)\log(e+R^2+d^{-1}). \tag{1}
$$
The constant is independent of the terminal date and center.
This is weaker than the desired shrinking Fisher rate. It implies
a polynomial growth bound on unit price cells and hence finiteness
of the time-integrated exponentially weighted energies used for
[multiscale absorption](MULTISCALE_FLUX_ABSORPTION.md).

## 1. An entropy flux without a scalar time derivative

Use $\gamma(z)=c(1+z^2)^{-2}$, $L=\log(f/\gamma)$, $H=\int fL$,
$g=V/n$, $T=gf$, $A=aq$, $S=A_l+kA$, $k=\sqrt t$.
Set $H_g=\int T L$ and $J=s_{\rm fac}\sqrt{ag} f$ with
$s_{\rm fac}$ the factor diffusion. Test the joint equation by
$\phi L$ for a compact nonnegative price weight allowed to vary
in time. The temporal pairing is exactly
$2\partial_u\int q\phi H-2\int q\phi_u H$ since $\int f_u=0$.
More precisely this is the weak chain rule with test $q\phi$
combined with the scalar equation, with the constant test removed
using conditional normalization.

After one price integration by parts the price terms are
$$
 -\iint \phi A T_l X-\iint \phi S T X
 -\int\phi_l\left(A\int L T_l+S H_g\right)dl,
 \qquad X=f_l/f .
$$
The exact identity $\int L T_l=(H_g)_l-\int TX$ turns the last
term into
$$
 \int A(\phi_{ll}-k\phi_l)H_g\,dl+
 \iint A\phi_l TX .
$$
In particular no derivative of $S$ is estimated. The identity holds
by the same spatial chain rule as for entropy, since $g$ is bounded
with $|g_l|\le K(1+\sqrt I)$ after (1) of the weak testing note;
one may truncate the logarithm and pass by local integrability
of $fL^2$ and Fisher. Also $|H_g|\le K(1+H)$ since the negative
part of $fL$ integrates to at most $1/e$.

The mixed term is $-2\rho\iint\phi(qJ)_l(L_z)$.
Its piece with $J_l$ combines with the first price term and
the factor diffusion exactly as in the centered coercivity of
[rectangle entropy](CONDITIONAL_RECTANGLE_ENTROPY.md).
Here the factor score of $\gamma$ is bounded. Terms containing
$S$ or $q_l$ cost at most $K q\phi R(1+\sqrt I)$ after factor
integration since $|B|\le KR$ on $|l|\le8w$.
Use $|\int TX|\le K\sqrt I$ and Young. We obtain
$$
 \partial_u\int q\phi H+c\int q\phi I
 \le K\int q\{R^2\phi+|\phi_l|^2/\phi+
 (|\phi_u|+|\phi_{ll}|+|\phi_l|)(1+H)\}. \tag{2}
$$
All price integrals are in $l$. The same proof works first on
intervals ending strictly before the horizon and then by exhaustion.

## 2. Self-contained bound on the entropy cost

Use $Q$ from [normalized marginal entropy](NORMALIZED_MARGINAL_ENTROPY.md),
the spatial smoothing of $q$ at radius $1/R$. It satisfies
$Q\asymp q$, $|Q_l|\le KR Q$, $|Q_{ll}|+|Q_u|\le KR^2 Q$
by the scalar weak equation and the score bound. Set
$\phi=\theta/Q$, $\theta=\eta^2\beta^4$ with cutoffs between
zero and one. Take $\eta=0$ at and before $1-2d$, $\eta=1$
on $[1-d,1]$, $|\eta'|\le K/d$. Take $\beta=1$ on $[-4w,4w]$,
supported on $[-8w,8w]$, with derivatives bounded by $K/w,K/w^2$.
Put $P=R^2+d^{-1}$. Integrating (2) and dropping the nonnegative
terminal entropy gives on the outer box
$$
 c'\iint\theta I\le K P\iint\sqrt\theta(1+H).
$$
No entropy trace is required at $1-2d$.

At almost every price and time the factor Sobolev inequality gives
$\sup_z f\le\sqrt I$. Thus
$$
 H\le K+\log(1+I)+2\int f\log(1+z^2)dz .
$$
For any $\epsilon>0$,
$P\sqrt\theta\log(1+I)\le
\epsilon\theta I+K_\epsilon P\log(e+P)$.
Indeed split the logarithm at scale $P/\sqrt\theta$ and use
boundedness of $\sqrt\theta|\log\theta|$. The remaining factor
term has outer box average at most $K\log(e+R^2+d^{-1})$.
To see this, the global price score and bounded scaled price
second moment about the starting price give $q\ge c e^{-KR^2}$
on the box by integrating the score from a price with density
bounded below near the starting price. The bounded factor SDE
from a point gives $\iint q f e^{c z^2}\,dz\,dl\le K$ uniformly
in these dates. Hence the average of $\int f e^{c z^2}dz$
is at most $K e^{KR^2}/w$. Jensen twice gives an average
second moment at most $K(1+R^2+|\log w|)$ and then the claimed
logarithmic bound. Absorb the small Fisher term; the outer
box has area $32wd$, proving (1).

## 3. Scope of the gain

At fixed base date take $d=1/4,w=1$ and translate the price
center by integer multiples of $\sqrt t$. The scaled derivatives
and conditional normalization are unchanged and $R$ grows at most
linearly in the index. Summing (1) against exponentially decaying
cell suprema proves integrated weighted raw Fisher finiteness on
$[3/4,1]$. For the positive exponential weights in the multiscale
note, convolution Cauchy–Schwarz transfers this to the smoothed
energies uniformly in the finer scales. Thus their geometric
series is finite here without imposing a separate global energy
hypothesis.

In contrast, for $d=\tau/R^2$, $w=\tau^\alpha$ the time average
in (1) is at most
$$
 K R^2\tau^{\alpha-1}\log(e+R^2/\tau).
$$
The shrinking-rectangle proof requires $K\tau^{-\delta}$
uniform in $R$, with $2\delta<\alpha<1/2$. Both the power in
$\tau$ and the price-wing dependence still fall short. Neither
full nonlinear uniqueness under the existence hypotheses nor
Lean certification is claimed.

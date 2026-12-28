# A second boundary energy for square-root factors

This is an analytical comparison from a point price for the calibrated
equation. It gives the inward threshold one for a narrower coefficient
class than [the previous mixed estimate](LOG_CORRELATION.md), with
an additional assumption on the competing conditional mean.

The [split price estimate](SPLIT_PRICE.md) removes the extra competing-mean bound and weakens the moment assumptions.

## Statement

Take (H), $X_0=x_0$, the same initial factor law, and $V=Y$ up to
common positive time-price scaling. Use autonomous factor coefficients
$$
 d(t,y)=g(t)y,\qquad 2b(t,y)=g(t)\nu(t)-2\theta(t)y
$$
with bounded measurable functions, $g$ uniformly positive,
$\nu\ge\nu_*>1$, and correlation $\rho(t,x)$ measurable with
$|\rho|\le\kappa<1$. Assume the unconditional inverse moment of
order $p_0>1$ and exponential upper moment from the
[price feedback note](PRICE_FEEDBACK.md). Keep the positive scale
$B$ bounded below with polynomial price ratios and bounded logarithmic
derivatives and the second solution's normalized moments and strict
signed test from [moving correlation](MOVING_CORRELATION.md).
Assume in addition $M_1=E_1[Y\mid X=x]\ge c B(t,x)$ almost everywhere
under the price law. Then all joint marginals and the continuous
path laws agree. In particular there is no condition $\nu>1+\kappa^2$.
The conclusion is conditional on existence of such sections, not a
derivation of the section assumptions for Heston-LSV.

## Euler transform

Write $D=y\partial_y$, $r=\log y$ and choose a large positive $p$.
Define
$$
 A_p f(r)=\int_{-\infty}^r e^{-p(r-z)} f(z)\,dz,\qquad
 T=I-p A_p=D(D+p)^{-1}.
$$
For any $s>0$ the operator $A_p$ on $L^2(y^{-2s}dr)$ has norm at
most $1/(p+s)$ by exponential conjugation. On this space
$T^{-1}=I+p A_0$ is bounded with norm at most $1+p/s$ by convolution.
This is also true at each price after multiplication by any scalar
depending on time and price.

As in previous notes let $F$ be the cumulative signed difference per
unit price and $J$ its cumulative price variance flux. Put
$R_\lambda=(\partial_x+\lambda)^{-1}$, $U=R_\lambda F$,
$G=TU$, $H=TF$. At fixed denominator $M$, $J=(a/M)yD A_1 F$,
where $A_1$ here acts in log level. The exact identities are
$$
 TJ=(a/M)y(I-A_{p+1})H,\qquad
 T[y^{-1} D(D-\nu)U]=
 y^{-1}[D(D-\nu)-p A_{p-1}(D-\nu)]G .
$$
Indeed $A_p y=y A_{p+1}$ and $A_p y^{-1}=y^{-1}A_{p-1}$.
The numerator of the latter identity is
$(D-1)(D+p)(D-\nu)=[D(D+p-1)-p](D-\nu)$.
The original cumulative factor operator is
$g y^{-1}D(D-\nu)+2\theta D$ in the equation for $2U_t$.
The primary mixed measure is
$\rho\sqrt{ag/M}\,DF$ in physical coordinates, so its transformed
version is exactly $\rho\sqrt{ag/M}\,DH$. This commutation uses
factor-independent correlation and $g$.

## Transformed estimates

Fix $k=1+\epsilon$ with $2k<1+\nu_*$, $2k<1+p_0$ and
$k<1+\alpha$ for the reference inverse order $\alpha>0$.
Choose it close enough to one for all these inequalities.
Use $w_2=C(t,x)^2 y^{-2k}$ with $C$ specified below, and set
$Z_2=C y^{-k}G$. Integrate against $e^x w_2 G$ in physical
coordinates. In the following price and factor costs integrate
in $e^x dx\,dr$ and the energy integrates $Z_2^2$ in $e^x dx\,dy$.
Write
$$
 X_2^2=\int e^x(a/M) C^2 y^{2-2k} H^2\,dx\,dr,\qquad
 Y_2^2=\int e^x g[(Z_2)_r^2+(k-1)(\nu-k)Z_2^2]\,dx\,dr .
$$
The primary price reserve is at least $(1-1/(p+k))X_2^2$ by
the $A_{p+1}$ estimate with $s=k-1$. The factor reserve prior to
the lower-order drift is at least $Y_2^2$. Indeed
$D(D-\nu)$ supplies derivative energy and $k(\nu-k)$, while
$-pA_{p-1}(D-\nu)=-p+p(p-1+\nu)A_{p-1}$
leaves the total potential at least
$$
 (\nu-k)\left(k-\frac{p}{p+k-1}\right)\ge(\nu-k)(k-1).
$$
The $2\theta D$ term costs only a constant times energy by integration
by parts. This calculation uses $p>1$.

Let $\mathcal D_x=I-\lambda R_\lambda$ and take its adjoint in
$e^x dx$. Put $Z_* = C^{-1}\mathcal D_x^\dagger(C Z_2)$.
Integrating the primary mixed term in $r$ gives the pairing of
$C y^{1-k}H$ with
$\rho\sqrt{ag/M}[-(Z_*)_r+(k-1)Z_*]$.
This is the key change of shift. The operator on $Z_2$ commutes
with $\partial_r$ and contracts in $L^2(e^x dx)$ when $\lambda$
is sufficiently large since $\partial_x\log C$ is bounded. Indeed
its dual condition is contraction of $\mathcal D_x$ in $e^x C^2 dx$,
by expanding the squared norm of $u_x+\lambda u$. For $C=1$,
$\lambda=1$ already gives equality. The integrated cross term between
$(Z_*)_r$ and $Z_*$ vanishes and
$(k-1)^2\le(k-1)(\nu-k)$. Thus the twice mixed term costs at most
$2\kappa X_2 Y_2$. Choose $p$ so $1-1/(p+k)>\kappa$.
A fixed positive fraction of both reserves remains.

## Linear comparison

At weighted restarts use $C=1$, $\lambda=1$. The exponential price
weight cancels every zeroth order price term. There are no nonlinear
corrections in this step. The preceding calculation therefore proves
linear uniqueness by Gronwall and injectivity of $T$, provided the
localization is justified as below. In fact for this step one does
not need a lower bound on $M$. The absolute pairing
$\int e^x y^{-2k}|H TJ|$ is finite in space-time because both
cumulatives and their transforms are bounded by a constant times
the price density, and the weighted price integral of $|H|$ near zero
is $O(y^{p'})$ for $2k-1<p'<p_0$ by Holder and the inverse moment.
The price density with an exponential price weight has sup bound
$C t^{-1/2}$ as in [critical comparison](CRITICAL_WEIGHT.md).
At each section the weighted square of $H$ defining $X_2$ is finite
before price integration by the conditional inverse moment and $k>1$.
Thus the primary coercivity inequality and absolute integrability
give integrated finiteness of $X_2^2$.

## Coupling to the nonlinear comparison

Use the original energy of the logarithmic correlation note with
lower power $k_1$ strictly between one and $k$, sufficiently close
to one for the signed calculation. Its weight is
$w_1=\max((B/y)^{2k_1},1)$ and $Z_1=\sqrt{w_1}U$.
Use the same large $\lambda$ for both energies and set $C=B^{k_1}$,
$M=M_1$. Denote the original price pairing by $\mathcal P$ and
the two energies by $\mathcal E_i$. All costs here are at a fixed
time. The positive lower bound on $B$ is used repeatedly.

First we record precisely what is needed from the original estimate.
Write $D_1=\int e^x g|(Z_1)_r|^2 dx\,dr$ and
$L_1=\int e^x Z_1^2 dx\,dr$. The principal mixed estimate, without
using any inward gap beyond one, is bounded by
$$
 2\sqrt{\mathcal P}\big[(\kappa+\xi)\sqrt{D_1}+C_\xi\sqrt{L_1}\big]
$$
for arbitrarily small $\xi>0$. Indeed use the exact square and
Cauchy-Schwarz, retain only the derivative part of the adjoint
test as principal and bound the log slope by its sup norm. The
commutator with the bounded slope costs $C\sqrt{L_1}$. All finite
measure corrections satisfy the integrated log trace estimate
$\sup |T_0|^2\le2\|T_0\|_2\|\partial_r T_0\|_2$ at each price
for the original adjoint test $T_0$. Their masses are uniformly
bounded. Young's inequality thus makes the derivative cost arbitrarily
small at cost $C_\xi L_1$ after absorption. The remaining term in
$j$ and the coefficient derivative cost the same lower-order norm
(the latter vanishes here). These estimates are uniform for all
sufficiently large $\lambda$. The original factor potential below
the interface is nonnegative since $k_1<\nu_*$. Consequently the
base inequality is
$$
 \mathcal E_1'+c_1(\mathcal P+D_1)
 \le C_1 L_1+C_\lambda N(1+\log N)\mathcal E_1+
 C_\lambda(1+t^{-1/2})e^{-c_3N}.
$$
Here the moving weight costs an arbitrarily small fraction of the
price reserve and a multiple of the energy. For the price resolvent
error use the truncated estimate of the price feedback note for
every integer $N\ge2$.

For the second energy the actual cumulative flux has the extra term
$a q(S/m)G_2(y/B)$, where $m=M_1/B$, $n=M_2/B$, $S=n-m$
and $G_2$ is the reference tilted CDF. Its transformed value $J_c$
satisfies
$$
 \int e^x w_2 J_c^2/y\,dx\,dy \le C_2\mathcal P .
$$
Indeed $\int v^{-2k}G_2(v)^2\,dv/v$ is uniformly finite by
$k<1+\alpha$, and $T$ is bounded in that norm. The resulting section
bound is $C a^2 q^2(S/m)^2 B^{2k_1-2k}$, controlled by
$P\ge c a q^2 B S^2/m$ and $M_1\ge c B$.
In the pairing with $H$ the companion norm is
$\int w_2 y H^2$, which brings in a factor $M_1/a$. More precisely
retain that factor **inside** the estimate on $J_c$: multiplication
by $M_1/a$ still costs at most $C P$ by the same calculation.
This gives a cost $C X_2\sqrt{\mathcal P}$.

The second mixed measure is
$\rho\sqrt{ag}(M_1^{-1/2}-M_2^{-1/2})y\mu_2$ where $\mu_2$
has mass $q$. Its transformed pairing costs
$C\sqrt{\mathcal P}Y_2$. To check this, at fixed price the total
variation of that measure weighted by $C(t,x)y^{-k}$ is at most
$$
 C' q B^{k_1+1/2-k}|S|/\sqrt m
$$
by the square-root ratio identity and the reference inverse moment.
The same bound holds after $T$, since on physical measures $A_p$
has kernel $1_{y>u}y^{-p}u^{p-1}$ and weighted column integral
$u^{-k}/(p+k-1)$. Pair with the log sup norm of $Z_*$ and use its
integrated $H^1$ bound. This proves the claimed cost.

For the second price resolvent error use
$\int e^x w_2 (TJ)^2/y\le C(X_2^2+\mathcal P)$ in physical
coordinates by the linear flux identity and $M_1\ge c b_*$.
Both $R_\lambda$ and the price weight derivative terms can instead
be paired with the reciprocal weight $y/B$ on $Z_2^2$ and $B/y$
on $(TJ)^2w_2$. Indeed the stronger bound with $B/y$ holds since
$B/M_1$ is bounded, and the relevant price convolution norms are
bounded by the polynomial scale ratio. Also
$(y/B)w_2\le C(w_1+w_2)$ by splitting at $y=B$.
This gives an arbitrarily small reserve loss and
$C_\lambda(\mathcal E_1+\mathcal E_2)$.
Altogether
$$
 \mathcal E_2'+c_2(X_2^2+Y_2^2)\le
 C_2\mathcal P+C_\lambda(\mathcal E_1+\mathcal E_2).
$$

Now
$$
 L_1\le C h^{2(k-k_1)}Y_2^2+C_h\mathcal E_1
 \qquad(0<h<\inf B).
$$
On $y<h$ apply the bounded inverse of $T$ in $y^{-2k}dr$ at each
price (the operator is causal from smaller levels). On $y\ge h$ use
$dr\le dy/h$. Choose a small fixed multiple of the second inequality
to absorb its $\mathcal P$ cost into the first. Then choose $h$ small
to absorb $C_1 L_1$. The resulting combined energy vanishes by the
[logarithmic closure](PRICE_FEEDBACK.md). This proves joint marginal
uniqueness. The linear comparison above gives path laws by induction.

## Justifying the transformed tests

The Euler identities hold distributionally, first for compact smooth
functions and then by localization. At the left end the kernels
decay like $e^{-p(r-z)}$ with $p>1$, even after shifting by one.
For precision one may cut off at $z=-N$, move all derivatives to
the adjoint exponential kernels applied to compact tests and let
$N$ tend to infinity. The cutoff errors vanish by exponential decay
against bounded cumulatives and their tested time and price integrals.
For measures the weighted column bound above gives the same passage.

On compact strips local Sobolev testing follows as in the direct
comparison. For $G$ use $(TU)_r=U_r-p TU$, so local first derivatives
are square integrable. The stronger lower weight is admissible before
dissipation is proved: the convolution bound for $U$ in the price
feedback note gives $\int e^x C^2 |U|^2 dx=O(y^{2p'})$ near zero
for $k<p'<p_0$, and applying $T$ preserves that rate by Minkowski.
At infinity this integral is bounded, also for weighted restarts.
Hence both the log and physical norms of $Z_2$ are time integrable.
The same absolute price pairing argument as in the linear case works
with the polynomial scale weight. Price coercivity of the primary
term at each section and the $J_c$ bound give integrated finiteness of
$X_2^2$ by Young. In the nonlinear case the original price pairing
is already integrable by the preceding proof.

Test first with squared cutoffs on log and price strips. The bounded
resolvent potential on $Z_2$ pairs in global log $L^2$ without needing
its derivative. For the primary mixed term integrate by parts once
in log level, using finite $X_2^2$ against the cutoff test derivative.
The measure correction uses the same one-dimensional trace bound
on that test. Adjoint price convolution is bounded with the scale
weight as above and commutes with log differentiation. Cutoff derivative
errors in log are bounded by the log norm of $Z_2$ on the transition
regions, and the drift term at infinity uses the physical norm.
This first gives integrated finite gradient by absorption with a
finite multiple of the full price cost. For the price cutoff derivative
in the linear case on fixed log strips one uses $|TJ|\le Cq$,
so no inverse denominator bound is needed. Remove cutoffs in the
energy identity by convergence in the integrated first-order test
norm as in the price feedback proof. The initial local trace is zero
by the equal starting laws and the adjoint kernels. This gives the
absolutely continuous energy identities used above.

EulerBoundary formalizes scalar identities and inequalities only.
The transformed equations and energy argument are paper proofs.
The nonlinear reference test and conditional moment bounds remain
additional hypotheses beyond HLC.

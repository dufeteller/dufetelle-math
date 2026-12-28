# A logarithmic Euler energy at the boundary

[The localized Euler argument](CUTOFF_EULER.md) removes the extra tail condition.

## Statement

In [the split theorem](SPLIT_PRICE.md) replace the reference
conditional inverse moment by the following uniform tail condition.
Write $\mu$ for the reference conditional probability of $r=\log Y$
at a time-price section, and $Q(s)=\mu((-\infty,-s])$. Assume
$$
 \lim_{N\to\infty}\operatorname{ess\,sup}_{t,x}
 \int_N^\infty Q(s)^2\,ds=0. \tag{1}
$$
The essential supremum uses the price law times time. Retain the
signed test, scale, affine coefficients with $\nu_*>1$, correlation
gap, point price, target (H) and unconditional moments of that theorem.
Then the two continuous path laws coincide. The proof actually only
uses (2) below in place of (1). Neither is asserted under HLC.

For instance a uniform conditional bound on
$E[(\log^-Y)^b\mid X]$ for any $b>1/2$ implies (1) by Markov.
This includes the [physical inverse criterion](PHYSICAL_INVERSE.md).
To distinguish the conditions at the section level, take $B=1$,
mass $1/(2N)$ at $e^{-N}$ and the rest at one, $N\ge1$.
The signed integral is $1/(4N)$, (1) holds uniformly, but no
positive inverse order is uniformly bounded. This is a family of
sections, not a pair of LSV solutions.

## A translated weight

Use the notation and Euler identities of [the second energy](EULER_BOUNDARY.md).
Fix $p>1$ large with $1-1/(p+1)>\kappa$. For small fixed $\beta>0$ put
$$
 L(r)=\beta^{-1}\log(1+\exp(-\beta(r+N))),\qquad h=-L'.
$$
Then $0<h<1$, $h\le\beta L$, $0\le L''\le\beta h$ and
$h(r+s)\ge e^{-\beta s}h(r)$ for $s\ge0$. Every past convolution
$A_c$ for $c>0$ contracts up to $1/c$ on $L^2(L\,dr)$ by translation.

The only small section constant needed is
$$
 \omega_N^2=\operatorname{ess\,sup}_{t,x}
 \int L(r)(A_1\mu(r))^2dr \longrightarrow0. \tag{2}
$$
Here $A_c\mu(r)=\int_{u\le r}e^{-c(r-u)}d\mu(u)$.
For two input points $u,v$ the kernel after integration in $r$
is bounded by $L(\max(u,v))e^{-|u-v|}/2$. On $\max(u,v)\ge-N/2$
this is uniformly exponentially small. On the complement use
$L(z)\le(-N-z)_++\log(2)/\beta$. The integrated positive part
equals $\int_N^\infty Q(s)^2ds$ by Tonelli, and $Q(N/2)^2$
also tends uniformly to zero by monotonicity and (1).
This proves (2). It applies to $A_p\mu$ too since $p>1$.

## Factor reserve at the endpoint

Use the critical first energy from the physical inverse note.
Its proof up to and including the first differential inequality
only uses the signed test and the unconditional moments. Thus
$$
 E_1'+c_1(\mathcal P+D_1)\le C_1 L_1+C E_1.
$$
For the second energy take $U=R_\lambda F$, $H=TF$, $G=TU$,
$Z=B G/y$. Write $\int_x$ for integration with $e^x dx$.
Set
$$
 E_2=\int_x\int L Z^2dy,\quad
 X^2=\int_x\int L(a/M_1)B^2 H^2 dr,\quad
 D_2=\int_x\int g L Z_r^2dr,\quad
 J_2=\int_x\int g h Z^2dr.
$$
After conjugation by $y$ the factor operator acting on $Z$ in the
log pairing, apart from $g$, is
$$
 Z''+(2-\nu)Z'-(p+\nu-1)Z+p(p+\nu-1)A_p Z.
$$
For real $Z$, apply $2ab\le a^2+b^2$ inside the convolution.
The loss relative to the constant weight cancellation is at least
$$
 \frac{p+\nu-1}{2}\int Z(r)^2
 \int_0^\infty p e^{-ps}[L(r)-L(r+s)]\,ds\,dr
 \ \ge\ \frac{p+\nu-1}{2(p+\beta)}\int h Z^2dr .
$$
The last inequality follows by integrating $h(r+u)$ first.
The local drift contributes $(2-\nu)\int hZ^2/2$ and the second
derivative contributes at most $-\int L Z_r^2+\beta\int hZ^2/2$.
Hence the reserve is at least $D_2+c J_2$ with $c>0$ uniform
for small $\beta$, since at zero the potential coefficient is
$(\nu-1)(1+1/p)/2$. The linear factor drift in physical coordinates
and the time derivative of $B$ cost $C E_2$ by $h\le\beta L$.

## Price and correlation

The principal price cost is at least $(1-1/(p+1))X^2$ by the
identity $TJ_{\rm lin}=(a/M_1)y(I-A_{p+1})H$.
For the reference tilted CDF $G_2$, $B G_2(y/B)/y=A_1\mu/n$.
Conjugating $T$ by $y$ gives $I-p A_{p+1}$. Thus the price
correction paired with $H$ costs at most $C\omega_N X\sqrt{\mathcal P}$
by Cauchy-Schwarz, since
$(M_1/a)(aq S/m)^2\le C P$ sectionwise.

Put $Z_*=B^{-1}\mathcal D_x^\dagger(BZ)$ as in the Euler note.
The principal mixed term has absolute value at most
$$
 2\kappa X(\sqrt{D_2}+\sqrt{\beta J_2}).
$$
Indeed integration by parts now differentiates $L Z_*$ and
$h^2/L\le\beta h$. Price contraction holds at each physical level
also for the log derivative. For the reference mixed correction
the untransformed log measure is proportional to $\mu$, and
$T\mu=\partial_r A_p\mu$ distributionally. This identity uses
$y\,dP_2/dy=dP_2/dr$ in density notation and extends by duality.
Pairing against $L Z_*$ therefore costs at most
$$
 C\omega_N\sqrt{\mathcal P}(\sqrt{D_2}+\sqrt{\beta J_2}),
$$
using $Bq|M_1^{-1/2}-M_2^{-1/2}|\le C\sqrt P$.
Choose $\beta$ small after $p$ so that all principal terms retain
fixed positive fractions of $X^2,D_2,J_2$. Young's inequality
then charges the two corrections at most $C\omega_N^2\mathcal P$.

For the price remainder the endpoint bounds on both sides of the
cut give $\int_x\int B^2 y^{-2}(TJ)^2dy\le C\mathcal P$ by
convolution (the conjugated shift is $1/2$ in $dr$).
The price resolvent preserves this bound up to a constant by the
scale ratios. The companion squared norm is $\int_x\int L^2 Z^2dy$.
For any $\xi>0$, $y L^2\le\xi h+C_\xi y$ uniformly for $N\ge0$
by the exponential decay of $e^r(1+|r|)^2$ to the left and
$L^2/h$ bounded on $r+N\ge0$. Also $\int_x\int Z^2dy\le C E_1$.
Thus for arbitrary $\eta>0$ the price remainders cost
$\eta\mathcal P$ plus a small fixed fraction of $J_2$ and
$C_\eta E_1$. This covers the derivative of the price weight too.

## Closure

We obtain with $c_2>0$ independent of $N,\eta$
$$
 E_2'+c_2(X^2+D_2+J_2)\le
 (C\omega_N^2+\eta)\mathcal P+C_\eta(E_1+E_2).
$$
On $r<-N$ one has $h\ge1/2$. The inverse $T^{-1}=I+p A_0$
on $G$ uses only earlier levels and after conjugation by $y$
has kernel $I+p A_1$. Hence $L_1\le C_0 J_2+C_N E_1$ for
$e^{-N}<\inf B$, by the reverse price identity of the split proof.
Here $C_0$ is independent of $N$. Add a fixed large multiple of
the second inequality to the first to absorb $C_1 C_0 J_2$.
Then choose $\eta$ small and $N$ large to absorb the pressure loss.

For localization, all new factors $L,L^2$ grow at most polynomially
in $|r|$ below zero and are bounded above zero. The unconditional
moment margins in the Euler proof therefore still give integrable
log mass and absolute price pairing, using $1<p'<p_0$ and absorbing
log powers in the remaining margin. Sectionwise $H$ has finite
weighted square by the conditional moments a.e. and zero total
mass of the nonlinear difference at infinity. The principal price
estimate and the correction bound first give integrated finite $X^2$
by absorption. The mixed correction is already a derivative of a
weighted square integrable function with its coefficient included.
Testing on squared log cutoffs therefore gives finite integrated
$D_2$ as in the Euler proof, with cutoff errors controlled by
$\int L Z^2dr$ and $h\le\beta L$. The convolution potential is
bounded in that same norm. Removing cutoffs and using the common
local initial trace gives the two energy inequalities starting at
zero. Gronwall identifies the joint laws at each date. The linear
weighted restarts of the Euler proof still use a fixed exponent
strictly above one and give the path law.

This argument is analytical. The Lean lemmas cover scalar signs
and absorption only.

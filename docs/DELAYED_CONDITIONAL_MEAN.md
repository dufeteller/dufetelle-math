# A delayed mean removes Gaussian price growth from the variance switch

Use [nonconcentrating strip Fisher](NONCONCENTRATING_FISHER_VARIANCE.md)
with the smooth bounded multiplier of [the variance switch](CONDITIONAL_VARIANCE_SWITCH.md).
Remove the dispersion assumption. The target $a(t,x)$ can be any
bounded measurable uniformly positive target for which the common
price law has the stated intrinsic local doubling and positive interval
masses. In particular the [bounded time variation](BV_TIME_PRICE_DOUBLING.md)
and [terminal annulus](TERMINAL_ANNULUS_DOUBLING.md) classes apply.
No sign of the second derivative of the price density is assumed.

## 1. A wide bump with uniform upper cost and small negative cost

Write $R=\sqrt{1+(x-x_0)^2/t}$ and $d=\sqrt t/R$.
Let $L\ge 4$ be fixed for now, and use the moving price bump
$\chi(l)=(1-((l-x)/(Ld))^2)_+^4$.
All wide-bump arguments below are on $R\ge R_L$, with $R_L$
large enough that throughout the bump the local doubling radius
is comparable to $d$ and $Ld\le1$. Write $Q=\int\chi\,dq_t$.
There are constants independent of $L$ such that
$$
 \int |\chi^{(j)}|dq_t/Q\le C d^{-j}\quad(j=1,2).
$$
Indeed at boundary distance at least $d$ the inequality holds
pointwise relative to $\chi$. Within distance $d$ the derivative
is at most $C L^{-4}d^{-j}$ and the mass of this layer is at
most a fixed multiple of the mass at distances between $d$ and
$2d$ at the same end. This follows by a bounded chain of overlapping
intervals of radius a fixed small multiple of $d$ using doubling.
There $\chi\ge c L^{-4}$. The same argument bounds the normalized
integrals of $|\partial_t\chi|,|\partial_x\chi|$ by $C_L/t,C_L/d$
respectively, since $|d_t|/d\le C/t$, $|d_x|\le C$.

Define
$$
 H=\frac1{2Q}\int a(t,l)(\chi''-\chi')dq_t .
$$
One has $-C/(L^2 d^2)\le H\le C/d^2$ uniformly in $L$.
For the lower bound put $u=(l-x)/(Ld)$ and $f=(1-u^2)^4$.
The ratio $(f''-Ld f')/f$ has a uniform lower bound for
$|u|<1$, $Ld\le1$, since its positive second-order pole dominates
the first-order pole at either edge. No derivative of $a$ occurs.

## 2. The same scalar drives mean growth and profile variation

Write $m=E[\chi V]/Q$, $B=\mathrm{Var}_{\pi(t,x)}V$ and
$n=\pi(t,x)(V)$. On the wide bump the conditional density differs
from the center in $L^1$ by $O_L(R^{-1/2})$ by the spatial trace,
and the variation of $V$ in price is at most $C Ld$.
The normalized weak equation therefore gives
$$
 m_t=H B/n+O_L(R^{-1/2}d^{-2}),\qquad
 \sqrt t |m_x|\le C_L\sqrt R. \tag{1}
$$
For the first formula the bracket of the pure price derivatives
is $\pi_{t,l}(V^2)/n(t,l)-m$. Replacing it by $B/n$ costs the
stated error by Section 1. Single bump derivatives, generator
derivatives of $V$ and the moving bump term are of lower order.
For the second formula differentiate only the price test and
subtract the mean. These facts use the same bounded derivative
hypotheses on $V$ as the Gaussian switch.

Fix a base date $t$ and price $x$. Put $S=N+R$,
$h=M/S$, $D=A t/S^2$, with $N^2>2A$. Here $A$ is the fixed long
comparison length and $M$ the spatial smoothing parameter in the
strip Fisher proof. On $[t-D,t]$ keep the factor convolution scale
$h\sqrt t$ fixed and average the resulting conditional factor
density over the **moving wide bump** at each date $s$.
Denote that normalized density by $G_s$, in base factor units.
For $R$ sufficiently large compared with $N,L$, the same quotient
rule gives
$$
 \|\partial_sG_s\|_1
 \le C |H(s,x)|\sqrt{B(s,x)}
       +[C_L R^{-1/2}+C/M]d(t,x)^{-2}. \tag{2}
$$
Indeed in the pure price term replace the signed factor bracket by
the convolution of $(V/n-1)\pi$ at the center. Its norm is at
most $C\sqrt B$. All replacement errors have norm $O_L(R^{-1/2})$.
The mixed term costs $C/(d h\sqrt t)$ and the factor term costs
$C/(h^2t)+C/(h\sqrt t)$, using the uniform upper estimates on the
bump derivatives. The time derivative of the bump costs $C_L/t$.
All $C$ without subscript here are independent of $L$.

Write $\Delta=m(t,x)-m(t-D,x)$. Integrating (1) gives
$$
 \int_{t-D}^t H_+ B\,ds
 \le C\{\Delta_++C A/L^2+C_{L,A}R^{-1/2}\}.
$$
Since $\int |H|\le CA$, Cauchy–Schwarz in (2) shows that the
total variation in factor $L^1$ over this window is bounded by
$$
 C_A(\sqrt{\Delta_+}+L^{-1}+M^{-1})+o_{L,A,M,N}(1)
 \quad(R\to\infty). \tag{3}
$$
At each endpoint the wide average differs in $L^1$ from the
center slice by $o_L(1)$. Undoing the factor smoothing and adding
the full spatial price convolution also costs $o_{L,M,N}(1)$
by the strip trace estimates.

## 3. Switch by the actual increment, not instantaneous variance

Use the long and fast past averages $r_L^{\rm slow},r^{\rm fast}$
from the Gaussian switch, with common polynomial floor, spatial
parameter $M$ and time rates $\lambda_s,\lambda_f$. The subscript
on the slow metric does not change its kernel: **the wide bump
is used only for the signed estimate (3)**. The positive-excess
estimate in the strip Fisher proof still uses the original narrow
bump, hence its domination constant $C_A$ is independent of $L$.
Thus, after the floor, slow rate and long window $A$ are fixed,
one can choose $\tau>0$ small, $M,L$ large and then $R$ sufficiently
large so the slow metric meets the chi-square tolerance whenever
$\Delta\le2\tau$. The fast metric always meets it by the bounded
dispersion proof. For the bounded range of $R$ left over, the
absolute conditional moment bound gives small multiplier dispersion
uniformly as $t\downarrow0$, so the slow metric also works there.

For use everywhere define $m$ by the same normalized wide bump
even at bounded $R$. On a bounded range of $R$ its normalized
derivative costs are $O_{L,R_*}(1/t)$ in time and
$O_{L,R_*}(1/\sqrt t)$ in price: the bump denominator is bounded
below by the deterministic-clock confinement estimate on central
intervals. Therefore (1) and the following estimates can always
include a constant depending on that bounded range.

Let $\theta$ be a smooth cutoff equal to zero on $\Delta\le\tau$
and one on $\Delta\ge2\tau$. Set
$r_*=(1-\theta(\Delta))r_L^{\rm slow}+\theta(\Delta)r^{\rm fast}$.
Convexity gives the required approximation. Its log derivative
from switching costs at most a fixed multiple of $|\partial\Delta|$
by the bounded ratio of the two time kernels. In particular
$t|\Delta_t|\le C R^2+C_{L,N,A}R^{3/2}+C_{L,N,A}$ by (1),
where the leading constant is independent of $L$.
Also $\sqrt t|\Delta_x|\le C_{L,N,A}(1+\sqrt R)$ since
$|D_x|\le C A\sqrt t/S^3$.
It follows for $\phi=-\log r_*$ that
$$
 t(\phi_t+C_0|\nabla\phi|^2)
 \le C_1(\lambda_s+M^{-2})R^2+
 C_*R^2 1_{\Delta\ge\tau}+C_{L,*}(1+R^{3/2}).
$$
Here $C_0$ may be any fixed energy constant. The leading switch
constant $C_*$ depends on the rates, cutoff and fixed bounds but
not $L$.

## 4. Pay for the switch using a delayed average

Define $\bar m=D^{-1}\int_{t-D}^t m(s,x)ds$. The identity
$$
 \bar m_t=\Delta/D+(D_t/D)(m(t-D,x)-\bar m)
$$
has remainder $O(1/t)$ since $|D_t|/D\le C/t$.
Also $\sqrt t|\bar m_x|\le C_{L,*}(1+\sqrt R)$ by differentiating
the integral. The negative part of the increment is bounded by
$C A/L^2+C_{L,*}R^{-1/2}$ in the wings by (1).
Use the weight $w=e^{-P\bar m}/r_*$ with fixed $P>0$.
This scalar factor preserves slice coercivity. Choose
$P\tau/A>C_*+1$ to pay for the high-cost switch. The resulting
upper bound for $t(\partial_t\log w+C_0|\nabla\log w|^2)$ is
$$
 [C_1(\lambda_s+M^{-2})+C P/L^2]R^2+
 C_{L,P,*}(1+R^{3/2}).
$$
All spatial costs of the scalar factor are lower order. In applying
the energy inequality one keeps the signed time term until this
combination is made. Choose the slow rate small and $M$ large
for the [critical threshold](CRITICAL_WEIGHT_RESETS.md), choose
the fast rate and cutoff as above, then $P$, and only then enlarge
$L$ to meet both (3) and the threshold. The threshold is independent
of the fixed polynomial prefactors and bounded scalar multiplier.
The lower power costs an arbitrarily small quadratic coefficient
plus a constant. The exponential initial estimate and critical
closure yield exact equality. On later strips the fast metric alone
suffices, followed by the fixed-mean path restart.

This removes small dispersion and Gaussian price growth simultaneously.
The nonconcentrating spatial Fisher modulus, scalar doubling, smooth
bounded multiplier, autonomous bounded Lipschitz factor and uniform
ellipticity remain assumptions. No Lean check is claimed.

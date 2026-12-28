# Finite initial factor mixtures and a fourth-power integral test

Use the correlated model of
[common mixed projection](COMMON_MIXED_PROJECTION.md), with full
(H), bounded Borel factor drift, unit factor diffusion, bounded
uniformly positive $V$, $|\rho|\le\kappa<1$ and uniform Lipschitz
bounds in the factor for $V,\rho$. For this proof also assume
$\rho$ uniformly Lipschitz in price. Keep the point price start
but allow any common factor law on finitely many distinct sites
$y_1,\ldots,y_N$.

Let $c_i(t,x)$ be moving centers through $(0,x_0,y_i)$ with
bounded first time and first and second price derivatives. Assume
their pairwise distances are bounded above and separated from zero
uniformly. Write $D=\min_i |y-c_i(t,x)|$. Assume initially
$$
 \sup_x\|R\|_{L^2_y}\le C t^{-1/4},\qquad
 \sup_x\|D R\|_{L^2_y}\le C t^{1/4}.
 \tag{1}
$$
Use essential suprema here and below. Suppose the level differences
satisfy
$$
 \sup_{x,i,j}|V(t,x,c_i(t,x))-V(t,x,c_j(t,x))|\le\omega(t),
 \qquad \int_0^{t_*}\omega(t)^4\,dt/t<\infty, \tag{2}
$$
where $\omega$ is nondecreasing. For example any positive power
of $t$, or $|\log t|^{-p}$ with $p>1/4$, works. Keep the positive
strip approximation in common mixed projection using $c_1$.

Then all calibrated weak solutions have equal one-time laws, and
fixed-reference uniqueness in law from this start gives trajectory
uniqueness. There is no competitor density assumption. This does
not allow arbitrary distinct limiting multiplier levels.

## 1. Working away from zero

Write $d=p-r$ for the measure difference and $L,J$ for the price
and mixed flux differences. Define
$$
 Z=\sqrt{1+(y-c_1)^2}\prod_i
       \frac{y-c_i}{\sqrt{1+(y-c_i)^2}} .
$$
Uniform separation and bounded relative distances imply
$|Z|\asymp D$: near one center all other normalized factors are
bounded away from zero, and away from every center the first
prefactor is comparable to $D$. Its first time and first and
second spatial derivatives are bounded by the product rule
(the normalized factors have derivatives decaying at infinity).

On any positive strip $d,Zd$ are space-time square integrable.
Here are details since no integrability at zero is used. Convolve
in the factor alone as in
[two negative energies](TWO_NEGATIVE_ENERGIES.md). At a positive
left endpoint the convolved difference has uniformly bounded
negative energy by the Fourier estimate below. The reference
terms $H,H_c$ in [moving centers](CORRELATED_MOVING_CENTER.md)
are square integrable by the strip assumption. Its principal
contraction, the same drift interpolation and the vanishing
factor commutators thus give $d\in L^2$ on the strip. For $Zd$
use smooth truncations $Z\chi(Z/M)$ in the product rule of moving
centers with $M\ge1$. The initial energies are uniformly bounded
by the same Fourier estimate since the multipliers are dominated
by $|Z|$. The terms $ZH,ZH_c$ are square integrable by strip
approximation and $|Z|\le C(1+|y-c_1|)$. The truncation
derivatives are uniformly bounded. Fatou and the equation give
the assertion and continuous negative Sobolev traces on positive
strips. Weighted weak continuity follows by the uniform second
moments. Thus the energy identities below may start at any
strictly positive date.

## 2. A direct negative Sobolev trace

Use $E(f)=\langle f,(1-K\partial_{xx}-\partial_{yy})^{-1}f\rangle$
for fixed $K>0$. For a signed measure $f$ whose absolute price
marginal has density bounded by $g\in L^2$, its partial factor
Fourier transform is a price density bounded by $g$ uniformly
in factor frequency. Plancherel in price shows that the part
of $E$ at $|(\xi,\eta)|>B$ is at most $C_K\|g\|_2^2/B$
for $B\ge1$. Indeed the multiplier there is at most
$C_K/(B^2+\eta^2)$ and one integrates in $\eta$.
This also bounds the full energy with $B=1$ by using
$C_K/(1+\eta^2)$ everywhere.

For $d$ take $g=2q$ and $\|g\|_2^2\le Ct^{-1/2}$.
For $Zd$ or its truncations take $g=q(P+R)(|Z|)$ and use
conditional Cauchy-Schwarz, $\|q\|_\infty\le C/\sqrt t$
and $\int q(P+R)(Z^2)\le Ct$ to get $\|g\|_2^2\le C\sqrt t$.
The moment bound follows by using the center of the actual
starting label and bounded characteristics. The total variation
of $Zd$ is at most $C\sqrt t$. Taking $B=t^{-1/2}$ and using
this variation bound on the lower frequencies gives
$$
 E(Zd(t))\le Ct(1+|\log t|). \tag{3}
$$

To see $E(d(t))\to0$, couple each solution on its own space
to the same auxiliary law. Represent the drivers by independent
Brownian motions $W,W'$ using the strict gap. The auxiliary
price has variance $a$ and drift $-a/2$ driven by $W$. The
auxiliary factor starts at the same label and has zero drift
and loadings $\rho(t,x_0,Y_0),\sqrt{1-\rho(t,x_0,Y_0)^2}$
on $W,W'$. The auxiliary law is common by the scalar Lipschitz
property and independence of the drivers from the initial label.
Condition (2) and the displacement bound imply
$E|V-m|^2\le C(t+\omega(t)^2)$ by subtracting the first center
level at the current price before conditional projection.
Itô isometry and Grönwall for the price, then isometry and the
spatial Lipschitz bounds for the factor loadings, give a total
mean squared coupling error at time $t$ at most
$Ct(t+\omega(t)^2)$. Thus
$|\widehat d(\zeta)|\le C|\zeta|\sqrt t(\sqrt t+\omega(t))$.
Below frequency $B=M/\sqrt t$ the energy is bounded by
$CM^2(t+\omega(t)^2)$ and above by $C/M$. First send $t$ to
zero for fixed $M$, then $M$ to infinity. This proves the trace.

## 3. Choosing an integrable energy scale

Put $u=\log(1/t)$ for small times and
$F(u)=\omega(e^{-u})^4+u^{-2}$ for $u\ge u_0>1$.
Extend constantly to the left. Set
$$
 H(u)=\int_0^\infty \tfrac12 e^{-v/2}F(u-v)\,dv,\qquad
 b(t)=\epsilon\sqrt{t/H(u)} .
$$
The decreasing function $H$ dominates $F$, is integrable on
$[u_0,\infty)$ by Fubini, and satisfies
$-H/2\le H'=(F-H)/2\le0$ almost everywhere. In particular
$uH(u)\to0$. The width $b$ increases with time,
$b\le\epsilon\sqrt t\,u$ and $\int_0^{t_*}b^{-2}dt<\infty$
after shortening the interval. From (3),
$E(Zd)/b^2\le C(1+u)H(u)/\epsilon^2\to0$.
Here $b$ denotes a width, not the factor drift.

## 4. Closing the two energies

Use $v=(d,Zd/b)$ and the corresponding flux pairs. In each
price section $l=\int Vd\,dy$ satisfies
$$
 |l|\le C(b+\omega\sqrt b)\|v\|_{L^2_y}.
$$
Indeed subtract the first center level and bound the numerator
by $C\min(D,1)+\omega$. Partition by nearest center. On each
piece integrate the square divided by $1+Z^2/b^2$, extending
the distance integral to the line. The two contributions are
$O(b^2)$ and $O(\omega^2 b)$ respectively.

By (1) the norm of the rank-one errors in both flux pairs relative
to $\|v\|$ is at most
$$
 C(b+\omega\sqrt b)(t^{-1/4}+t^{1/4}/b)
 \le C\big[\epsilon t^{1/4}u+\sqrt\epsilon+
               t^{1/4}+\epsilon^{-1/2}\sqrt{H(u)}\big].
$$
Here $\omega\le H^{1/4}$. First choose $\epsilon$ small for
the strict mixed resolvent gap, then shorten the interval.
The principal contraction of moving centers applies.
The product rule for $Z$ gives lower order costs bounded by
$C b^{-1}\|v\|\sqrt{\mathcal E}$ for small $b$, where
$\mathcal E=E(d)+E(Zd)/b^2$. The derivative of $1/b$ has
favorable sign. As a result
$$
 \mathcal E'\le C(1+b^{-2})\mathcal E .
$$
Apply Grönwall from positive dates and use the two traces.
This gives equality initially. The positive-strip common
projection then gives equality throughout, with the same
fixed-law qualification for trajectories.

This is an analytical argument without Lean verification. It
strengthens the reference concentration rate relative to the
single-center proof. It does not derive (1), (2) or the strip
approximation from (H), (L), (C).

[A variable spatial resolvent](VARIABLE_FACTOR_RESOLVENT.md) treats factor variance depending on price and factor under additional regularity.

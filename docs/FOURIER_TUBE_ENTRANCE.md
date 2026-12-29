# Score-free local uniqueness in a shrinking conditional tube

This independent argument treats the joint point start on the real
plane. It uses the dynamics to suppress high frequencies. It does
not use entropy, density lower bounds or derivatives of conditional
means.

Let $dY=s(t)dB$ with deterministic bounded uniformly positive $s$,
$d[W,B]=\rho(t)dt$, $\sup|\rho|<1$, and
$dX=-v_i dt/2+\sqrt{v_i}dW$ with
$v_i=a(t,x)V(t,x,y)/n_i(t,x)$, $n_i=\pi_i(V)$ and $\pi_i$ the
conditional factor density. Let $a,V$ be bounded above and below
by positive constants, uniformly spatially Lipschitz and measurable
in time. Assume a common price density $q\le Ct^{-1/2}$ and, for
some fixed Lipschitz function $m$ with $m(x_0)=y_0$, assume
$$
 \sup_x\int (1+|y-m(x)|^2/t)^2\pi_i(t,x,y)^2dy\le C t^{-1/2}
 \tag{1}
$$
for both laws near zero (essential supremum). Then their joint laws
agree for all sufficiently small times. Under the same assumptions
on a full interval the fixed-mean path restart below applies on the
interval of agreement. Condition (1) is a substantial uniform
localization assumption, especially in the price wings.

## 1. A dynamical entrance estimate

Let $d=p_1-p_2$ and $P(x,y)=\int_x^\infty d(l,y)dl$.
The factor marginals agree, hence one can also use the negative
left tail. By (1), $\|d\|_2^2\le C/t$.
Write $\xi,\eta$ for price and factor frequencies. Freeze the price
variance at $a(t,x_0)$ and mixed coefficient at
$\rho s\sqrt{a(t,x_0)}$. For each law the expected absolute
coefficient errors are $O(\sqrt t)$: for the quotient use
$E|V-n_i|\le2E|V(t,X,Y)-V(t,X,y_0)|$, and use bounded-coefficient
second moments for both coordinates. The same holds for the drift.
Itô testing by Fourier characters and solving the scalar linear ODE
for the difference from zero therefore gives
$$
 |\widehat P|\le C\sqrt t(1+|\xi|+|\eta|)
 \min(t,(\xi^2+\eta^2)^{-1}).
$$
Indeed every forcing term contains $\xi$, which cancels on dividing
by $|\xi|$; the frozen covariance has a uniform ellipticity gap.
The tail is integrable by the two representations and finite first
price moments. For $t\le1$ the bound is at most
$Ct/(1+\sqrt t|\eta|)$. Integrating its square over
$|\xi|\le t^{-1}$ costs $O(\sqrt t)$. The remaining cost is at
most $Ct^2\|d\|_2^2=O(t)$ by Plancherel. Thus $\|P\|_2^2=O(\sqrt t)$.

For later use let $w=(1+(y-m(x))^2/t^{1/2})^2$.
In fact $\int wP^2\to0$. To see this, even the narrower weight
$\widetilde w=(1+(y-m(x))^2/t)^2$ gives $\int\widetilde w P^2=O(1)$.
At each $x$ choose the outward tail from $x_0$. Minkowski and (1)
bound $\|\sqrt{\widetilde w}P(x,\cdot)\|_2$ by
$$
 Ct^{-1/4}\int_{\text{outward from }x}
 q(l)(1+|l-x_0|^2/t)\,dl
 \le Ct^{-1/4}e^{-c|x-x_0|^2/t}
$$
by the bounded price SDE and Lipschitz center. Integrate its square.
Now $w\le C(1+t\widetilde w)$, proving the assertion.

## 2. A small operator without a small contrast

Write $Z=v_1 p_1-v_2 p_2$ and
$C_0=\rho s(\sqrt{v_1}p_1-\sqrt{v_2}p_2)$.
At each price, $d$ has zero factor mass. Therefore
$$
 |q(n_1-n_2)|\le
 \left(\int |V(t,x,y)-V(t,x,m(x))|^2/w\,dy\right)^{1/2}
 \|d(x,\cdot)\|_{L^2(w)}
 \le C t^{3/8}\|d(x,\cdot)\|_{L^2(w)} .
$$
The last integral scales as the cube of the width $t^{1/4}$.
By (1), $\|\pi_2\|_{L^2(w)}\le Ct^{-1/4}$. Splitting the two
fluxes at the first mean thus gives in the full weighted norm
$$
 \|Z-v_1d\|_w+\|C_0-\rho s\sqrt{v_1}d\|_w
 \le Ct^{1/8}\|d\|_w .
$$

## 3. Energy on positive strips

The exact price-tail equation is
$$
 P_t=-(Z_x+Z)/2-\partial_y C_0+s^2P_{yy}/2 .
$$
The unweighted version of the chain rule, or the weighted version
by conjugation, follows on each strip from $P_x=-d$ and the flux
bounds. More explicitly first convolve in $y$ at radius at most one.
Translations have bounded weighted norm on each strip. The smoothed
equation has a price $H^{-1}$ time derivative after conjugation by
$\sqrt w$, so the Hilbert space chain rule applies. Young applied
to the mixed term gives a uniform bound on the smoothed $P_y$
in strip space-time $L^2(w)$ from the known norms of $P,d,Z,C_0$,
using at most half the factor dissipation. Weak compactness gives
$P_y$ in that space; strong convergence of mollifications then
gives the integrated identity. Weight derivatives below are weak
spatial derivatives, and $|w_t|/w$ is bounded on each strip.

For $E=\int wP^2$ one obtains
$$
 E'=\int w_tP^2-\int w(dZ-2P_y C_0+s^2P_y^2)
 +\int (w_x-w)PZ+2\int w_y P C_0-s^2\int w_y P P_y .
$$
The leading quadratic form in $\sqrt{v_1}d,sP_y$ is uniformly
positive by the correlation gap. The flux errors cost at most
$Ct^{1/8}(\|d\|_w^2+\|P_y\|_w^2)$, absorbed for sufficiently
small time. Since $w_t\le0$ and
$(|w_x|+|w_y|)/w\le Ct^{-1/4}$, Young gives
$$
 E'+c(\|d\|_w^2+\|P_y\|_w^2)\le C(1+t^{-1/2})E .
$$
The entrance estimate and Grönwall give equality, first almost
everywhere and then at every date by weak continuity.

## 4. Path laws on the interval of agreement

Fix the common mean version. At any positive date $u$ weight by a
past cylinder indicator with matching weighted state laws at $u$.
The factor is autonomous Brownian with deterministic volatility,
so its weighted marginal continues to agree by independent future
increments. The weighted densities are dominated by $p_i$.
The same strip argument applies with zero flux errors and zero
initial tail difference (the weak trace determines the strip
continuous representative). Induction gives all positive-time
cylinder laws and hence continuous path laws. This does not prove
continuation of nonlinear equality beyond the small-time interval.
Neither (1) nor the other extra restrictions are deduced from
(H), (L), (C). No Lean verification is claimed.

# Initial comparison for the full price target (H)

[The level-set comparison](INITIAL_LEVEL_SET.md) removes injectivity and explains the necessary restriction on initial laws.

## Statement

In [the initial wings theorem](INITIAL_WINGS.md) drop the assumption
$a(t,x)=a_0(t)\sigma(x)^2$ near time zero. Keep the full bounded,
uniformly positive target measurable in time and uniformly Lipschitz
in log price. The other assumptions of that comparison are unchanged,
including the common point **factor** start, injectivity at active
initial sections, bounded factor and multiplier hypotheses, uniform
conditional tails, inverse-moment VMO and localization in price and
before the terminal date. The analytical conclusion is equality
of continuous path laws. This does not establish uniqueness under
(H), (L), (C) alone.

The new issue is the scalar price density $q$ of
$dX=-a(t,X)dt/2+\sqrt{a(t,X)}dW$ from the price atom. We prove
the compactness and one-sided decay needed in the wings. No exact
Gaussian asymptotic or time derivative of $a$ is needed.

## Scalar transition estimates

Translate and reflect so the atom is at zero and the wing is positive.
Write $A$ for the translated or reflected variance and $b=\pm A/2$
for the drift. All bounds below depend only on (H), a finite time
horizon and a fixed upper bound on the distance to the initial price.
Write $g_v$ for the centered normal density of variance $v$.
The transition density satisfies, with $h=t-s$,
$$
 |p(s,x;t,y)-g_{\int_s^t A(u,y)du}(y-x)|
 \le C\sqrt h\,g_{C_0 h}(y-x).
$$
Here and below constants multiplying Gaussian densities can increase.
For detail, write $Z$ for the displayed frozen kernel and
$K=[(A(s,x)-A(s,y))\partial_{xx}/2+b(s,x)\partial_x]Z$.
Then $|K|\le C h^{-1/2}g_{C_0h}$ by the spatial Lipschitz bound.
Itô testing up to $t-\epsilon$ against $Z$ integrated against a
smooth compact terminal test gives the measure identity
$p=Z+p*K$ with forward time-space convolution. Time derivatives
are taken a.e., justified by time approximation on truncated intervals.
The terminal approximate identity follows by replacing $A(u,y)$ by
$A(u,x)$ in the variance at cost $O(\sqrt\epsilon)$ in integrated
absolute error by the Gaussian variance derivative. The remaining
integral is absolutely convergent by the kernel bound. Iteration
gives $Z+\sum_{j\ge1} Z*K^{*j}$: the terms are bounded by
$C(C'\sqrt h)^j g_{C_0h}/\Gamma(1+j/2)$ by Gaussian convolution
and the beta integral. The remainder with the unknown transition
probability instead of $Z$ vanishes against bounded tests by the
same time integral and unit mass. This proves the estimate and
gives spatially continuous versions by dominated convergence away
from the time endpoints and the integrable kernel bounds there.

In particular there is a uniform Gaussian upper bound, and for
each fixed $D$ a lower bound $c_D/\sqrt h$ on $|y-x|\le D\sqrt h$
for sufficiently small $h$. Chaining the latter with
$n=\lceil 1+r^2/t\rceil$ equal steps and intermediate intervals
of radius $\sqrt{t/n}/4$ around the straight path to $r$ yields
$$
 T_t(r):=\Pr(X_t\ge r)\ge c\exp[-C(1+r^2/t)]\quad(r>0)
$$
by integrating the last step from $r$ to $r+\sqrt{t/n}/4$.
All these estimates are uniform under spatial mollification of $A$.

## An integrated tail derivative estimate

Take $0<d\le D_0$, $d/\sqrt t\to\infty$ and set $\ell=t/d$.
We claim that on $[d/2,2d]$, for all sufficiently small $t$ in
this regime and $r\le r'$,
$$
 \tfrac12 e^{-C(r'-r)/\ell}T_t(r)
 \le T_t(r')\le 2 e^{-c(r'-r)/\ell}T_t(r).                 \tag{1}
$$
First smooth $A$ in space only. Perturb the drift by $\epsilon A$.
The derivative $Y_t$ of the terminal value with respect to $\epsilon$
at zero is
$$
 Y_t=\int_0^t A(s,X_s)J_t/J_s\,ds,\qquad
 J=\mathcal E\left(\int (\sqrt A)_x\,dW\right)
          \exp\left(\int b_x\,ds\right).
$$
The linear variational equation follows by difference quotients
and the bounded first derivatives, with convergence in mean square
by the stochastic integral isometry and Gronwall for each fixed
mollification. The exponential formula solves that equation.
Differentiating a smooth bounded test of the terminal value also
by Girsanov gives
$$
 E[\phi'(X_t)Y_t]=E[\phi(X_t)Z_t],\qquad
 Z_t=\int_0^t\sqrt A\,dW=X_t-\int_0^t b\,ds .
$$
The exponential density has bounded quadratic variation parameter
so its derivative converges in $L^2$. Take
$\phi(x)=\int_{-\infty}^x k(r)dr$ for smooth compact $k$.
Thus as measures
$$
 E[Y_t1_{\{X_t\in dr\}}]=E[Z_t1_{\{X_t\ge r\}}]\,dr .
$$
On this interval the right density lies between $c d T_t(r)$
and $C d T_t(r)$. The lower bound uses $r\ge d/2$ and bounded
drift. For the upper bound split at $K d$: the Gaussian upper
bound gives $C(d+\sqrt t)e^{-cK^2d^2/t}$ for the far contribution,
absorbed by the tail lower bound by choosing $K$ large.

For fixed large $L$, except on an event of probability at most
$C e^{-cL^2/t}$, $\sup_{s\le t}|\log J_s|\le L$ by the exponential
martingale inequality and the bounded log drift. On the good event
$c_L t\le Y_t\le C_L t$ and $E Y_t^2\le C t^2$ by the same tail
estimate. Therefore as measures on this interval
$$
 c_L\ell^{-1}T_t\,dr-\xi\le -dT_t
 \le C_L\ell^{-1}T_t\,dr+\xi,\qquad
 \xi([d/2,2d])\le C_L e^{-c' L^2/t}
$$
for a positive error measure, using Cauchy-Schwarz on the exceptional
event. Choose $L$ so this total mass divided by $T_t(2d)$ is below
$\log 2$ for all sufficiently small times, using $d\le D_0$.
Divide by $T_t$ and integrate the log derivative to obtain (1).
The constants are independent of the mollification. Uniform spatial
approximation, strong SDE stability under (H) and atomless terminal
laws pass (1) to the original target. The argument estimates the
integrated derivative only, avoiding conditioning a flow derivative
on a rare endpoint.

## Comparing neighboring times and densities

For each fixed $K>0$, $|u-t|\le K\ell^2$ implies
$T_u(d)\asymp_K T_t(d)$, since $\ell^2/t=t/d^2\to0$.
Here are details. Order the two times as $s<s+h$.
At the earlier time (1) applies with $s/d$ comparable to $\ell$.
From any starting point at or above $d$, the near-diagonal lower
bound gives a fixed positive probability of ending above $d$.
For the reverse inequality split starting values below $d$ into
strips $[d-(j+1)\ell,d-j\ell]$ down to $d/2$.
Their masses are at most $C e^{C(j+1)}T_s(d)$ by (1), and the
probability of crossing from each is at most $C_K e^{-c_K j^2}$
by the Gaussian upper bound. Truncate the last strip at $d/2$.
Below $d/2$ the crossing cost is at most $C_K e^{-c_K(d/\ell)^2}$,
negligible relative to $T_s(d)\ge c e^{-C d/\ell}$.
This proves the assertion.

Using a last step of length $\ell^2$ proves
$$
 q(u,d)\asymp_K T_t(d)/\ell,\qquad
 q(u,d+\ell z)\le C_K e^{-c z}T_t(d)/\ell
 \quad(0\le z\le d/(2\ell)).                               \tag{2}
$$
For clarity, at any $r\in[d,3d/2]$ use the same strip argument
centered at $r$ with the last-step density upper bound in place
of the crossing probability. This gives
$q(u,r)\le C T_{u-\ell^2}(r)/\ell$, then use (1) at that earlier
time and the time comparison at $d$. For a lower bound at $d$
the starting interval $[d,d+J\ell]$ has mass at least half the
tail at $d$ for fixed sufficiently large $J$ by (1). Apply the
near-diagonal estimate with this fixed $J$. The same two bounds
give local two-sided comparability for $r=d+\ell z$ with $|z|$
bounded, by stopping the lower strips at $d/2$ and using (1).
All time comparisons used here concern fixed multiples of $\ell^2$.

## Compactness of price tangents

Set $x=d+\ell z$ and
$s=\ell^{-2}\int_t^u A(v,d)/2\,dv$. Divide the density by $q(t,d)$.
On each fixed compact box the ratios are bounded above and away
from zero by (2). They are precompact locally uniformly along
sequences in this regime. Indeed start a fixed rescaled time unit
before the bottom of the box and use the transition formula above.
On bounded starting and terminal $z$ ranges the rescaled transition
kernel is the Gaussian of variance twice the rescaled time difference
up to a uniform $o(1)$ error by the spatial Lipschitz bound and
$\ell\to0$. Contributions of starting levels outside $|z|\le J$
are uniformly small as $J\to\infty$: after normalization the strip
bounds give the summable tail $C_K e^{C|j|-c_K j^2}$ and below
$d/2$ the same negligible far error as above. The bounded-range
Gaussian integrals are equicontinuous in scaled time and price
because of the fixed positive lag and bounded normalized starting
mass on compact sets. This proves subsequential uniform convergence
on compact sets, followed by diagonal extraction. Every limit
$Q$ is positive, solves $Q_s=Q_{zz}$ by the weak equation, and
$Q(s,z)\to0$ as $z\to+\infty$ by (2). Negative wings use reflection.

On scales $r=o(\ell)$ the density ratio consequently tends locally
uniformly to one. In the central regime $d=O(\sqrt t)$ the same
conclusion for $r=o(\sqrt t)$ follows directly from the first
transition estimate at the initial atom, since the frozen variance
changes by $O(r^2+t r)$ locally. Central boxes of radius comparable
to $\sqrt t$ use the near-diagonal lower bound as before.

## Application

The clocks above have bounded distortion by (H). The joint rescaled
equation has the target ratio $A(u,d+\ell z)/A(u,d)$ in its leading
term, converging uniformly to one on compact boxes. Hence the
[conditional compactness argument](INVERSE_MOMENT_COMPACTNESS.md)
applies with the common positive price prefactor $Q$.
As in the initial wings proof, inverse moment VMO gives a constant
$n$ and $(Q(1/M-n))_{zz}=0$. Decay on just one side suffices to
annihilate this affine function. No explicit exponential formula
for $Q$ is required. The natural scale $\ell$ is asymptotic to
$t/(\sqrt t+d)$ in the wings. The larger-box covering, localization
of profiles of small contrast, and the parabolic metric argument
are unchanged. This first identifies each joint marginal, then
the common-denominator restarts identify path laws. This extension
removes only the extra restriction on the price target.

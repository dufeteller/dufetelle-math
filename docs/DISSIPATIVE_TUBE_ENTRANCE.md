# Entrance by dissipation for autonomous state-dependent factors

This replaces the Fourier step of [shrinking tubes](FOURIER_TUBE_ENTRANCE.md).
Suppose two continuous weak laws start at the same deterministic point and
$$
 dX=-v_i\,dt/2+\sqrt{v_i}\,dW,\quad
 v_i=a(t,X)V(t,X,Y)/n_i(t,X),\quad
 dY=b(t,Y)dt+s(t,Y)dB,\quad d[W,B]=\rho(t)dt .
$$
Here $n_i$ is the conditional mean of $V$ given price. Assume:

* $a,V,s$ are measurable and bounded above and below by positive
constants, $|\rho|\le r<1$. No spatial or temporal derivative of
$a$ is used. $V$ is uniformly Hölder of exponent $0<\alpha\le1$
in the factor only.
* $b,s$ are bounded uniformly Lipschitz in the factor. The factor
equation is autonomous in the sense of independence of price.
* A common price density $q$ exists and belongs to space-time $L^2$
on closed positive strips. For a fixed Lipschitz $m$ through the
initial point the conditional densities satisfy, for both candidates,
$$
 \int (1+(y-m(x))^2/t)^2\pi_i(t,x,y)^2dy\le C t^{-1/2}
$$
almost everywhere near zero.

Then there is a positive time up to which the nonlinear path laws agree.
The assumption on conditional densities remains uniform even in price
wings. No entropy or initial strong trace is assumed.

## 1. A bounded tail suffices

Write $d=p_1-p_2$, $p_i=q\pi_i$, and $P=\int_x^\infty d(t,l,y)dl$.
By uniqueness of the autonomous factor marginal the negative left tail
is equal to $P$. Choose $1/(2+4\alpha)<\beta<1/2$ and write
$$
 w=(1+(y-m(x))^2/t^{2\beta})^2,\qquad E=\int wP^2 .
$$
For $t\le1$ this is no larger a weight than the conditional weight.
The outward-tail estimate in the Fourier note applies unchanged:
$$
 \|\sqrt w P(t,x,\cdot)\|_2\le
 Ct^{-1/4}\exp(-c|x-x_0|^2/t).
 \tag{1}
$$
Indeed use Minkowski on the outward half-line, moving the center
from $m(l)$ to $m(x)$ at cost $C(1+|l-x_0|^2/t)$, and integrate
against the sub-Gaussian price tail from the bounded SDE. Thus
$E$ is bounded near zero, with no assertion yet about its limit.

## 2. Smallness and the factor commutator

Use $Z=v_1p_1-v_2p_2$, $C_0=\rho s(\sqrt{v_1}p_1-\sqrt{v_2}p_2)$
and $A=s^2$. The weak tail equation is
$$
 P_t=-(Z_x+Z)/2-\partial_y C_0+
 \partial_{yy}(AP)/2-\partial_y(bP).
$$
It follows directly by testing with price primitives. Since $\int d\,dy=0$,
subtract $V(t,x,m(x))$ in the conditional difference. The squared
dual weight cost is at most
$C\int |y-m(x)|^{2\alpha}/w\,dy=C_\alpha t^{\beta(1+2\alpha)}$.
Multiplication by the weighted conditional density norm gives
$$
 \|Z-v_1d\|_w+\|C_0-\rho s\sqrt{v_1}d\|_w
 \le C t^{\beta(1/2+\alpha)-1/4}\|d\|_w .
$$
The exponent is strictly positive. On each positive strip the norms
of the fluxes and $d$ are square integrable in time by the hypothesis
on $q$.

To justify the weighted energy identity first convolve in $y$ with
a smooth compact probability kernel $J_\epsilon$ of radius $\epsilon$.
The extra commutator
$\partial_y J_\epsilon(AP)-A\partial_y J_\epsilon P$
has norm at most a strip constant times $\|P\|_w$ since the kernel
is bounded in absolute value after differencing by
$\mathrm{Lip}(A)|z||J_\epsilon'(z)|$ and bounded translations in
$y$ act boundedly on the strip weight. Testing the mollified equation
by twice the weighted mollified tail is justified by the Hilbert
space chain rule after conjugation by $\sqrt w$; the time derivative
is in strip $L^2 H^{-1}$ and the function in $L^2 H^1$.
Absorb mixed, drift and commutator terms by Young against half the
elliptic factor term using the known strip flux norms. This yields
a uniform strip bound for $\partial_y J_\epsilon P$. Weak compactness
gives $P_y$ in weighted $L^2$, so $\partial_y(AP)=AP_y+A_yP$
there and all mollified fluxes converge strongly. The resulting
identity, with $B_0=b-A_y/2$, is
$$
 E'=\int w_tP^2-\int w(dZ-2P_y C_0+A P_y^2)
 +\int(w_x-w)PZ+2\int w_y P C_0
 -\int w_y P A P_y+2\int(wP_y+w_yP)B_0P .
$$
In particular the mixed sign corresponds to a right price tail.
Since $w_t\le0$, $|\nabla w|\le Ct^{-\beta}w$, and $B_0$ is bounded,
the correlation gap and small flux errors give for sufficiently small
times
$$
 E'+cD\le C(1+t^{-2\beta})E,\qquad
 D=\|d\|_w^2+\|P_y\|_w^2 .
$$

## 3. Recover the missing trace from the same inequality

Bounded $E$ and $2\beta<1$ imply $\int_0^{t_*}D<\infty$ by strip
integration. Select regular dates $t_n\downarrow0$ with $t_nD(t_n)\to0$.
For $U=\sqrt w P$ we have
$$
 t\|\partial_x U\|_2^2\le 2tD+Ct^{1-2\beta}E .
$$
At each such date rescale price only, setting
$F_t(z,y)=t^{1/4}U(t,x_0+\sqrt t z,y)$. Its squared norm is $E$,
its squared price derivative norm is $t\|\partial_x U\|_2^2$, and
$\|F_t(z,\cdot)\|_2\le C e^{-cz^2}$ by (1).
For any $R>1$ compare values on $[-R,R]$ to the value at $R$
by the fundamental theorem for Hilbert-valued Sobolev functions.
The squared norm on this interval is at most
$C R e^{-2cR^2}+C R^2\|\partial_z F_t\|_2^2$.
The complement is uniformly small by (1). Send $n$ to infinity,
then $R$ to infinity. Thus $E(t_n)\to0$. Grönwall from these
dates yields equality of joint laws by differentiation and continuity.

## 4. Trajectories

After identifying the common mean version, weight both laws by a
matching past cylinder event at a positive date. The future weighted
factor marginals coincide by the autonomous Lipschitz SDE with the
same weighted initial law. Domination by the original densities gives
all strip estimates. For the frozen equation the flux errors vanish
identically, without requiring equal weighted price marginals.
The strip energy with zero initial difference stays zero. Its initial
trace is determined by the weak cylinder-weighted state law using
bounded price primitives and strip continuity of the weighted tail.
Induction gives equality on continuous path space up to $t_*$.

The proof does not show nonlinear continuation beyond this time or
derive the conditional bound under (H), (L), (C). In particular common
price marginals are assumed explicitly even for a measurable target.
No Lean verification is claimed.

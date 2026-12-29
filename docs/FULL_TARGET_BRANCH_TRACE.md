# Fast branch cancellation for the full target (H)

In [fast branch oscillations](FAST_BRANCH_TRACE.md) restore the full
target (H), measurable in time and uniformly Lipschitz in price.
Keep the joint point start, chart and local mean assumptions,
bounded factor volatility and at most linear factor drift growth.
Allow the local-in-price growth $V\le C_J\exp(C_J y^2)$.
Assume a locally Lipschitz profile $V_0(x,y)$ with the same growth
and, locally uniformly in both spatial variables,
$$
 R(t,x,y)=a(t,x)(V(t,x,y)-V_0(x,y)),\qquad
 \sup_{x,y\text{ in the box}}\left|\int_0^t R(u,x,y)\,du\right|
 =o(t^2). \tag{1}
$$
This does not require finite rank in the spatial variables.
For example one may perturb $V_0$ by
$B(x,y)\sin(t^{-\beta})/a(t,x)$ for $\beta>1$, subject to the
positivity and spatial assumptions.

Then for every common tangent extraction with chart $Z$, both
means converge to $Z'^2$ strongly in every finite $L^p$ on
$[\delta,1]\times J$ in variables $(s,x)$ at dates $Ts$.
Here $0<\delta<1$ and $J$ is any compact price interval.
In particular the difference tends to zero without extraction.
We prove the cancellation step without any chart assumption.

## 1. An unweighted logarithmic estimate

Write $I=[\delta T,T]$, $q$ for the scalar price density and
$U$ for a fixed bounded open interval containing $J$ with room
to spare. On this slab
$$
 \int_I\int_U |(\log q)_x|^2\,dx\,dt\le C_U/T. \tag{2}
$$
Indeed use the scalar equation
$2q_t=\partial_x(aq_x+(a_x+a)q)$.
The local energy regularity needed here also follows directly
by spatial convolution. For a smooth compact mollifier of radius
$\lambda$, write $q_\lambda=q*k_\lambda$. The convolved flux
is $a\partial_x q_\lambda+e_\lambda$ where
$$
 |e_\lambda|\le C(q*k_\lambda)+
 C q*(|\cdot|\,|k_\lambda'|).
$$
This follows by commuting $a$ through $\partial_x k_\lambda$
in $(aq)*\partial_x k_\lambda$. The scalar Gaussian upper bound
makes the error uniformly bounded on each fixed positive slab.
Testing with $\chi^2 q_\lambda$ and absorbing cross terms yields
a local spatial $L^2$ derivative in the limit. The equation then
gives a local time derivative in $L^2_t H^{-1}_x$.

For a compact smooth cutoff $\chi=1$ on $U$, put $l=\log q$.
The Gaussian bounds give $|l|\le C/T$ on the cutoff support on
$I$ and a positive lower bound for each fixed slab. Testing with
$\chi^2/q$ yields
$$
 2\frac{d}{dt}\int\chi^2 l
 =\int(\chi^2 l_x-2\chi\chi')(a l_x+a_x+a)
 \ge c\int\chi^2 l_x^2-C_\chi .
$$
For instance apply the identity first to the spatially convolved
equation with its convolved flux and pass in the integrated identity
using strong local spatial Sobolev convergence and the slab lower
bound. Integrating gives (2). All constants in (2) are independent
of the slab size.

## 2. A ratio with bounded time derivative

Use the positive probability kernel
$K_h(z)=c h^{-1}\exp(-\sqrt{1+(z/h)^2})$.
Its first two derivatives are bounded by $C h^{-j}K_h$ for
$j=1,2$. Let $P(t,x,dy)$ be a conditional section and let
$\psi$ be smooth with compact factor support. Put
$$
 f(t,x)=P(t,x)[\psi],\quad Q_h=K_h*q,\quad
 f_h=\frac{K_h*(q f)}{Q_h}.
$$
Then $|f_h|\le\|\psi\|_\infty$ and at fixed price
$$
 |\partial_t f_h|\le C_\psi h^{-2},\qquad 0<h<1. \tag{3}
$$
In the weak equation test against $K_h(x-X)\psi(Y)$.
The conditional expectation of the price variance is exactly $a$.
For the mixed term, bounded factor volatility and conditional
Cauchy-Schwarz bound the expected absolute covariance by
$C\sqrt a$. The remaining factor coefficients are bounded on
the support of the derivatives of $\psi$ on compact price sets.
If the drift grows linearly also in price, use
$\int K_h(x-z)(1+|z|)q(t,z)\,dz\le C_J Q_h(t,x)$
for $x\in J$, $h=o(T)$, by the slab lower bound on $Q_h$
and exponential kernel decay outside $U$.
Thus both numerator and denominator are absolutely continuous
with derivatives bounded by $C h^{-2}Q_h$ in the regime used
below. Price cutoffs can be removed by the same bounds, and the
quotient rule proves (3) on $J$ for these scales.

## 3. Approximation against a varying test

For any uniformly bounded $w(t,x)$ uniformly Lipschitz in price
on $U$, and any fixed smooth cutoff $\phi$ supported inside $J$,
$$
 \frac1T\int_I\left|\int \phi w(f_h-f)\,dx\right|dt\to0
 \quad\text{if } h/T\to0. \tag{4}
$$
No spatial regularity of $f$ is required. Compare $f_h$ first
with $K_h*f$. At almost every $(t,x)$ let $M$ be the centered
spatial Hardy-Littlewood maximal function of $1_U|l_x|$.
By (2) and the $L^2$ maximal inequality the measure of
$\{M>L/T\}$ divided by $T$ is at most $C/L^2$.
Elsewhere for $x\in J,z\in U$,
$$
 |l(t,z)-l(t,x)|\le 2L|x-z|/T .
$$
Consequently the integral against $K_h(x-z)\,dz$ of
$|q(t,z)/q(t,x)-1|$ on $U$ is $O(Lh/T)$ for fixed $L$
and small $T$, by exponential decay. Outside $U$ it is bounded
by $C(1+h^{-1}e^{C/T})e^{-\operatorname{dist}(J,U^c)/h}$
using unit mass and the Gaussian lower bound. Thus $Q_h/q$ is
uniformly close to one on the good set and $f_h-K_h*f$ tends
uniformly to zero there. On the exceptional set both expressions
are bounded. Send $T$ to zero and then $L$ to infinity.
Finally move the ordinary convolution onto $\phi w$ by symmetry.
Its $L^1$ approximation error is $O(h)$ uniformly in time,
which proves (4).

## 4. Cancellation and the trace

On a fixed factor compact approximate a smooth truncation of
$R$ uniformly by sums $R(t,x,y_j)\psi_j(y)$ using a smooth
partition of unity and the uniform spatial Lipschitz bounds.
For each fixed finite approximation let $e_T$ be the maximum
over the representatives, $x\in J$ and $t\in I$ of the absolute
primitive in (1) divided by $T^2$ (use a supremum).
Choose $h=T(e_T+T)^{1/4}$. Formula (4) replaces $P[\psi_j]$
by its ratio approximation against $w=R(t,x,y_j)$. At each
price integrate by parts in time using (3). The normalized
error is bounded by
$$
 C_{\psi_j}\big(T e_T+T^2 e_T/h^2\big)=o(1).
$$
Refine the approximation after taking the limit. The integrated
conditional Gaussian tail argument in the linked note removes
the factor cutoff even for the stated growth, by summing over
unit shells. Approximation of interval indicators is legitimate
first for truncated tests. We obtain
$$
 \frac1T\int_I\int_J P(t,x)[R(t,x,\cdot)]\,dx\,dt\to0.
$$

By (1) the effective horizontal covariance is $\bar a V_0$.
The effective dispersion estimate in
[ordered multiplier comparison](ORDERED_MULTIPLIER_TRACE.md)
and the same tails give strong integrated convergence of $P[V_0]$
to $d=Z'^2$. Thus the integral of $a(Ts,x)(m(Ts,x)-d(x))$
over $[\delta,1]\times J$ tends to zero. The chart primitive
convergence also tests $\sqrt m-Z'$ against $a(Ts,x)Z'(x)$
uniformly in essential horizon: the possible tests form a
relatively compact subset of $L^1(J)$ by spatial equicontinuity
of $a$ and boundedness of $Z'$. Use a finite net and the uniform
local mean bound. Subtraction gives vanishing integral of
$a(Ts,x)(\sqrt m-Z')^2$. Ellipticity and the local bounds finish
the proof.

This is an analytical trace theorem. Condition (1), the chart
and mean assumptions and the joint point start remain extra.
There is no assertion of positive-time uniqueness or Lean verification.

[Local time averages](OPTIMAL_BRANCH_WINDOWS.md) restrict the test to optimal terminal factors.

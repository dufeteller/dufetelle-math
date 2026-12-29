# Critical oscillations force a zero amplitude on the selected branches

Use the hypotheses of [common tangent charts](COMMON_TANGENT_CHART.md)
for a single law, with bounded factor volatility and drift of at most
linear growth. In this note take $a=a(t)$ bounded and separated from
zero, $A(t)=\int_0^t a(v)\,dv$, and
$$
 V(t,x,y)=V_0(x,y)+\sin(1/A(t))B(x,y).
$$
Take bounded locally Lipschitz profiles, $V$ uniformly positive, and
$B$ smooth with bounded first and second spatial derivatives.
Then the chart assumption implies, for every compact price interval
$J$ and $0<\delta<1$,
$$
 \int_\delta^1\int_J P(Ts,x)[B(x,\cdot)^2]\,dx\,ds\to0. \tag{1}
$$
This is stronger than cancellation of the signed mean. In particular
if all optimal endpoints have amplitude bounded away from zero on a
positive-measure portion of a tangent box, the charts cannot exist.

Change the clock to $u=A(t)$. The price target is now one, the factor
drift and volatility are divided by $a$ and $\sqrt a$ respectively,
and the transformed chart is absolutely continuous in time with
$u|Z_u|=o(1)$ locally uniformly in price. To avoid any need for time
smoothness of the transformed chart, the tangent argument can be run
in the original clock: $a(t)\sin(1/A(t))$ has primitive $O(t^2)$
by substitution. On a common extraction the effective horizontal
covariance is therefore $\bar a V_0$. With $d(x)=Z'(x)^2$, section 1
of [effective dispersion](ORDERED_MULTIPLIER_TRACE.md) and the tail
bound give
$$
 P[V_0-d] \to 0,\qquad P[|V_0-d|]\to0
$$
in integrated absolute value on every fixed positive fractional slab.
We use this in clock time $u$ on $[U/2,U]$ with $U=A(T)$, which is
legitimate by the two clock bounds. The chart also gives
$\sqrt m\to\sqrt d$ weakly in price uniformly in essential time there,
by testing spatial primitives and approximating integrable tests.
Here and below the limiting chart is distinguished from the original
time-dependent charts by omission of the time argument.

## 1. A phase derivative from the weak equation

Set $\theta=1/u$, $b=P[B]$, $w=P[B^2]-b^2$.
For any smooth compact price test $\phi$, with dependence on $\theta$
understood, one has
$$
 \frac{d}{d\theta}\int \phi b\,dx
 =-\int\phi\,\frac{(x-x_0)^2}{2m}
       \{\operatorname{Cov}_P(B,V_0)+\sin\theta\,w\}\,dx
   +O_\phi(1/\theta). \tag{2}
$$
Indeed use $g/q$ with $g=\phi B$ in the joint weak equation in clock
time, where $q$ is Gaussian with mean $x_0-u/2$ and variance $u$.
Writing $z=x-x_0$ gives
$$
 q(1/q)_u=1/(2u)-z^2/(2u^2)+1/8,\quad
 q(1/q)_x=z/u+1/2,\quad
 q(1/q)_{xx}=1/u+(z/u+1/2)^2.
$$
Only the time derivative and the price second derivative contribute
at order $u^{-2}$. Multiplication by $-u^2$ gives (2) since
$P[BV]/m-b=\operatorname{Cov}_P(B,V)/m$.
Terms with at most one inverse-density spatial derivative are
$O_\phi(u)$ after this multiplication, using bounded coefficients
on the price support except for the linear growth of the drift.
The integrated conditional first factor moment there is bounded
uniformly at small times by the Gaussian tail argument in
[fast branch comparison](FAST_BRANCH_TRACE.md). Factor cutoffs
and passage to the limit justify the test. The identity holds for
the absolutely continuous representative of the tested moment.

## 2. Period averaging and the sign constraint

Average over the complete periods $2\pi k+[0,2\pi]$ contained in
$[1/U,2/U]$, writing $r$ for phase in $[0,2\pi]$.
Denote these arithmetic averages by an overline with subscript $U$.
Discarding at most two partial periods costs $O(U)$ in normalized
integrals of bounded functions. Normalized phase measure and normalized
clock time are uniformly comparable on the slab since
$|du/d\theta|=\theta^{-2}$. Thus the covariance with $V_0$ vanishes
in averaged absolute integral by effective dispersion.

On a further extraction take weak-star limits in $(r,x)$ on the box
$$
 \overline b_U\to b_*,\quad
 \overline{w/m}_U\to W,\quad
 \overline{b^2}_U\to D,\quad
 \overline{(\sqrt m-\sqrt d)^2}_U\to E.
$$
The last three limits are nonnegative. By (2), distributionally on
the phase circle and the interior of $J$,
$$
 \partial_r b_*=-\tfrac12(x-x_0)^2\sin r\, W. \tag{3}
$$
The boundary terms telescope for periodic tests, leaving a bounded
endpoint difference divided by the number of periods. Testing first
with products suffices. For almost every price this gives a periodic
absolutely continuous representative by the one-dimensional weak
derivative criterion (use a countable dense family of phase tests).

The identity
$$
 (\sqrt m-\sqrt d)^2=m-d-2\sqrt d(\sqrt m-\sqrt d)
$$
gives $E=\sin r\,b_*$. Indeed $m=P[V_0]+\sin r\, b$, and the
last linear term vanishes by the uniform spatial primitive convergence,
first against product tests then by density. Thus $b_*\ge0$ on
$(0,\pi)$ and $b_*\le0$ on $(\pi,2\pi)$. Continuity forces zero at
both junctions. Equation (3) makes $b_*$ nonincreasing on the first
half and nondecreasing on the second. Hence $b_*=0$ everywhere in
phase for almost every price, and $W=0$ almost everywhere since
$x=x_0$ and the phase zeros are null sets.

## 3. Recovering the amplitude and an obstruction

Now $E=0$ implies vanishing averaged squared error of $m-d$ by
boundedness. Since $P[V_0]-d$ vanishes in averaged square as well,
$\sin^2 r\,D=0$, so $D=0$ almost everywhere. The upper bound on
$m$ gives vanishing averaged $w$ from $W=0$. Adding gives (1)
on the clock half-slab, since $P[B^2]=w+b^2$. The conclusion is
independent of the extraction. Finitely many such slabs and the
bounded clock change prove (1) as stated. In particular the means
converge strongly to $d$ on each tangent extraction.

In the two-branch example of [fast branch comparison](FAST_BRANCH_TRACE.md)
replace $\sin(t^{-2})$ by $\sin(1/t)$ and keep $a=1$. The effective
control problem is unchanged. For prices in any closed subinterval
of $(\pi/\sqrt2,3)$ of positive length the only optimal factor
endpoints are $\pm\sqrt{8E_0}/\pi$, where
$E_0=(x^2-\pi^2/2)/2$. Indeed equality in the reflected Dirichlet
Poincaré inequality requires a first eigenfunction and the energy
maximizer is unique. Thus $B^2=\tanh^2 y$ is bounded below at every
such endpoint. [Conditional localization](OPTIMAL_BRANCH_WINDOWS.md)
contradicts (1). No calibrated law with these data can satisfy the
chart hypotheses. This is an obstruction to those extra assumptions,
not a counterexample to uniqueness or existence under (H), (L), (C).
This analytical argument has not been verified in Lean.

[Conditional selection](CHART_FREE_CONDITIONAL_SELECTION.md) obtains a weak phase balance under full (H) without a joint chart.

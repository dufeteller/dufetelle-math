# Conditional factor tails from a price score and bounded characteristics

Use the bounded elliptic framework of the
[reference variance criterion](REFERENCE_VARIANCE_DISCOUNT.md)
with the same strip, mixed trace, matched finite labels and scaled
density power inputs. Retain the full price target (H).
Write $u=|x-x_0|/\sqrt t$, $d(y)=\min_i|y-y_i|$ for the
initial factor labels, and use that note's joint score moment $J$.
Assume, for some $0<\delta<2$,
$$
 J(t,x)\le C(1+u^{4-\delta}).
 \tag{1}
$$
There is a finite $K$ determined by the scalar Gaussian lower
bound and the factor characteristic bounds such that the following
primitive restriction suffices for equality of the one-time and
trajectory laws. For small times assume
$$
 |V(t,x,y)-w(t,x)|\le C e^{-c u^2}
 \quad\text{when } d(y)\le K|x-x_0| ,
 \tag{2}
$$
for some bounded $w$ and $c>0$. No conditional variance hypothesis
is needed. For the smaller score envelope $J\le C(1+u^2)$
one may replace the right hand side of (2) by any bounded
function of $u$ tending to zero at infinity.

## From the dynamics to a conditional tail

In fact under any polynomial bound on $J$ the reference satisfies
$$
 R_{t,x}\{d(Y)>h\sqrt t\}\le C_1\exp(C_2u^2-c_1h^2)
 \qquad(h\ge0).
 \tag{3}
$$
To prove this fix a time at which the score bound holds for
almost every price. Bounded drift and diffusion of the factor
give $\Pr(d(Y_t)>h\sqrt t)\le C e^{-c_0 h^2}$ by the exponential
martingale inequality, since $d(Y_t)\le |Y_t-Y_0|$.
For a fixed factor event $A$ write $p_A(z)=R_{t,z}(A)$.
Differentiation of the section gives
$$
 |\partial_z p_A|\le
 |\operatorname{Cov}_{R_{t,z}}(1_A,\partial_z\log r)|
 \le C\sqrt{p_A J(t,z)/t}.
$$
Here the joint score second moment bound follows by Jensen.
The derivative identity follows also by testing the joint density
against the indicator and using the quotient rule on compact
price intervals. Thus $\sqrt{p_A}$ is Lipschitz in the scaled
price coordinate on the unit interval about $x$, with constant
$L=C(1+u)^k\ge1$ for some fixed $k$. Apply the derivative bound
first to $\sqrt{p_A+\epsilon}$ and let $\epsilon$ decrease to zero.

For $p=p_A(x)>0$ we have $p_A\ge p/4$ on the price interval
of radius $\sqrt{tp}/(2L)$ about $x$. The scalar Gaussian lower
bound used in [local regularity](LOCAL_REFERENCE.md) gives
$q(t,z)\ge c t^{-1/2}\exp(-C_q(1+u)^2)$ throughout this interval.
Consequently
$$
 \Pr(Y_t\in A)\ge c p^{3/2} L^{-1}\exp(-C_q(1+u)^2).
$$
Take $A=\{d>h\sqrt t\}$ and combine the bounds to obtain (3).
The polynomial prefactor can be absorbed using
$(1+u)^k\le C_k e^{u^2}$, so the exponential rates can be
chosen independently of the score envelope constants.
Rational thresholds and monotone limits give the simultaneous
statement for almost every price. This permits $h=Ku$.

## Variance and comparison

Choose $K$ with $c_1 K^2>C_2$. By (3) the conditional mass
outside the region in (2) is at most $C e^{-c' u^2}$.
The conditional variance is at most $R[(V-w)^2]$, so boundedness
and (2) give $v=\operatorname{Var}_R(V)/D^2\le C e^{-c''u^2}$
for the fixed positive oscillation bound $D$. Hence
$J/(1+\log(1/v))\le C(1+u^{2-\delta})$.
Every fixed exponential parameter in the reference variance
criterion is admissible by the Gaussian price tail, including
the polynomial prefactor $J$. For the quadratic version the same
argument gives $v=o(1)$ uniformly in the wings and the quotient
is $o(u^2)$, which also suffices.

For instance with a single initial label one may take
$V=v_0+\epsilon\tanh((|y-y_0|-K|x-x_0|)_+)$ with $v_0,\epsilon>0$
in the spatially Lipschitz setting. For a smooth variant replace
the last function by a smooth bounded bump supported in a ball
strictly inside $|y-y_0|>K|x-x_0|$. These examples verify only
the multiplier restriction. The score hypothesis (1) and the
regularity of solutions have not been deduced from primitive
coefficients. The restriction (2) generally fails for a nonconstant
autonomous $V(y)$ and cannot cover the six general applications.
This analytical argument has not been verified by Lean.

[Joint density height](JOINT_DENSITY_HEIGHT.md) gives a separate criterion allowing autonomous nonconstant multipliers.

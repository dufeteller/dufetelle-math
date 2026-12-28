# Relative entropy with a signed splitting of the mixed derivative

This is a comparison in a regular class with a conditional score bound.
It uses no fixed quadratic flux metric, no small contrast condition, and
no smallness threshold on correlation beyond the strict ellipticity gap.
It does require regularity, control of scores and a trace at initial time.
These are additional inputs beyond (H), (L), (C).

[EntropySplit.lean](../LSV/Calibration/Comparison/EntropySplit.lean)
checks the signed split of the score products, gap estimate, absorption
and integrated section estimate with explicit inputs. The derivation from
the forward equations, the sufficient score bounds, the example and the
path argument below are analytical.

## Setup

Consider positive densities $p_i=q P_i$ with the common calibrated price
marginal $q$ and conditional probability densities $P_i$ on a common
factor interval. Use the target (H) and write

$$
M_i=\int V P_i,\quad s_i=\sqrt{aV/M_i},\quad h=\eta,\quad
c_i=\rho s_i h,\quad z=\sqrt{M_1/M_2},\quad s=s_1 .
$$

Thus $s_2=zs$ and $z$ is constant in the factor variable.
Let $u,v$ be the price and factor derivatives of $\log(p_1/p_2)$,
$\theta=\partial_x\log(M_1/M_2)$, and define the reference scores

$$
Z=\frac{(\partial_x+1)(s_2^2p_2)}{s_2^2p_2},\quad
X=\frac{\partial_x(c_2p_2)}{s_2 h p_2},\quad
Y=\frac{\partial_y(c_2p_2)}{s_2 h p_2}.
$$

There is no division by $\rho$. Write $\langle\cdot\rangle_i$ for
integration against $P_i$ at a fixed time and price. Put
$e=\langle\log(P_1/P_2)\rangle_1$ and $\mathcal H=\int q e\,dx$.

Work on positive time strips with classical forward equations, permitted
differentiation under the integrals, finite entropy and absolute
integrability of the products below. Assume that the spatial integrations
by parts have vanishing boundary terms, including $c_2 p_2$ at factor
ends. It suffices to have the same chain and integration rules weakly.
Assume $\mathcal H$ locally absolutely continuous and
$\liminf_{t\downarrow0}\mathcal H(t)=0$. Equality of point initial prices
alone does not imply this trace. A common positive initial time interval
of linear uniqueness is another way to start the comparison.

## The cancellation

In twice the forward equation use
$2\partial_{xy}(c_i p_i)=4\partial_y\partial_x(c_i p_i)
-2\partial_x\partial_y(c_i p_i)$. Test the two equations with the
derivatives of relative entropy, $\log(p_1/p_2)+1$ and $-p_1/p_2$.
The common factor drift cancels and the common factor variance produces
$h^2 v^2$. The full integrand of $-2\mathcal H'$ against $p_1$ is

$$
s^2u[u-\theta+(1-z^2)Z]+h^2v^2+
4shv[\rho(u-\theta/2)+(1-z)X]-2shu[\rho v+(1-z)Y].
$$

Indeed the log price-variance ratio has derivative $-\theta$ and
the volatility ratio contributes $-\theta/2$. The price drift is
included by the $+1$ in $Z$. Define

$$
g=s(u-\theta),\quad k=hv,\quad
L=(1-z^2)sZ-2(1-z)hY,\quad N=4(1-z)sX .
$$

The integrand is exactly

$$
g^2+k^2+2\rho gk+gL+kN+\theta s(g+L).
$$

The mixed principal part now uses the same corrected gradient as the
price term. In particular with $\gamma=1-|\rho|$ and
$D=\langle\gamma(g^2+k^2)\rangle_1$ the first five terms contribute at
least $D/2-\langle(L^2+N^2)/(2\gamma)\rangle_1$.

## The averaged remainder

Let $U=\langle u\rangle_1$, $W=\langle u-\theta\rangle_1$,
$R=\langle s(g+L)\rangle_1$. Then $\theta=U-W$. Suppose nonnegative
section bounds satisfy

$$
U^2\le S e,\quad W^2\le C D,\quad R^2\le B e,\qquad
\left\langle\frac{L^2+N^2}{2\gamma}\right\rangle_1\le J e .
$$

The product $(U-W)R$ is bounded below by
$-D/4-[CB+(S+B)/2]e$. Thus if
$J+CB+(S+B)/2\le K(t)$ almost everywhere for some integrable $K$,

$$
2\mathcal H'+\tfrac14\int q D\,dx\le K(t)\mathcal H .
$$

Gronwall starting along the trace sequence gives equality at all dates
by weak continuity. For equality of path laws one additionally needs
uniqueness for the linear martingale problem with the common fixed
denominator. This is automatic in the smooth example below. An almost
everywhere change of the common version does not affect either solution
because both have the same price occupation measure.

## Sufficient conditions without derivatives of the competing density

Define $\Delta f=\langle f\rangle_1-\langle f\rangle_2$.
Normalization gives $U=-\Delta(\partial_x\log P_2)$.
Furthermore

$$
R=-\Delta\left(s_2^2 Z + 2(1-z)s h Y\right).
$$

To see this, $\langle s g\rangle_1$ is the difference of the mean
logarithmic derivatives of the two price fluxes, integrated with
$s^2P_1$. The first derivative integrates to
$(\partial_x+1)(aq)/q$ since $\int s^2 p_1=aq$.
The other contribution combined with $(1-z^2)s^2 Z$ gives
$-\langle s_2^2Z\rangle_1$. Finally $\langle s h Y\rangle_2=0$
by the factor boundary condition and $s=s_2/z$.

Set $T(f)=2\sum_i\langle(f-\langle f\rangle_2)^2\rangle_i$.
The Hellinger inequality and Cauchy-Schwarz give
$|\Delta f|^2\le T(f)e$ by factoring the difference of densities into
the sum and difference of their square roots. Thus one can take

$$
\begin{aligned}
S&=T(\partial_x\log P_2),&
C&=\langle 1/(\gamma s^2)\rangle_1,\\
B&=T(s_2^2 Z+2(1-z)s h Y),&
J&=\frac{T(V)}{M_2^2}
\left\langle\frac{(sZ-2hY/(1+z))^2+(4sX/(1+z))^2}{2\gamma}\right\rangle_1 .
\end{aligned}
$$

Here $1-z^2=-\Delta V/M_2$. These bounds still require estimates under
both laws. In particular an integrated Fisher bound alone does not give
the required time-integrable essential supremum in price.

## A nonempty class with arbitrary finite contrast

Take both initial coordinates zero, target one, $h=1$, and let $q$ be
the normal density with mean $-t/2$ and variance $t$, $n$ the centered
normal density with variance $t$. Choose smooth compactly supported
$\phi(t,x)$ and $f(y)$, with time support strictly inside $(0,T)$, so

$$
V=1+\phi(t,x) f'(y)/n(t,y)>0 .
$$

Use the zero perturbation outside the time support. The perturbation is
smooth with compact space-time support. Its negative minimum can be
scaled arbitrarily close to $-1$ while retaining positivity, allowing
arbitrarily large finite contrast. Choose a smooth compactly supported
correlation $\rho$ inside the same positive time strip with
$\sup|\rho|<1$, put $c=\rho\sqrt V$, and choose

$$
b=\frac{(\partial_{xx}+\partial_x)(q\phi)\, f}{2 q n}
  +\frac{\partial_x(c q n)}{q n}.
$$

The drift is smooth and compactly supported. The product $p_2=qn$
has $M_2=1$ because $\int f'=0$. In the forward equation the additional
price term is $(\partial_{xx}+\partial_x)(q\phi)f'/2$, and the drift
cancels it and the mixed term exactly. This density is realized by the
linear SDE with fixed denominator one. Its spatial coefficients are
smooth with bounded derivatives and uniformly elliptic covariance, so
linear forward uniqueness follows by backward testing. In particular it
gives a calibrated solution. The coefficient bounds fit (H), (L), (C)
with potential and rate function $1+y^2$.

For any calibrated competitor in the stated entropy class, both laws
coincide before the perturbations by ordinary Brownian uniqueness.
Here $S=0$. All denominator and inverse-gap bounds are uniform.
Outside a compact price and time region, $V=1$, $\rho=0$, $Z$ is
independent of factor and $B=J=0$ by centering. On that compact region
all reference scores are bounded uniformly in the factor, since the
perturbations have compact factor support and the Gaussian price score
is bounded there. Thus $K$ is bounded. The entropy comparison identifies
the one-time laws and the fixed smooth linear SDE then identifies path
laws. The example verifies consistency of the comparison assumptions,
not regularity of all weak solutions.

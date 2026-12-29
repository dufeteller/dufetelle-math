# Constructing the global continuation weight from spatial comparisons

Keep the [one-sided entrance](ONE_SIDED_TUBE_ENTRANCE.md) assumptions.
On each closed positive strip let the reference joint density $p$
be positive and have the following spatial property. Write
$z=(x,y)$, $R_z=(1+|z|^2)^{1/2}$. For $0<h\le1$ assume
$$
 |\log p(t,z')-\log p(t,z)|\le \omega(h)
 \quad\text{when }|z'-z|\le h/R_z,\qquad
 \omega(h)\longrightarrow0 .
 \tag{1}
$$
Use a finite nondecreasing modulus depending on the strip, for
almost all times. For example a spatial log-gradient bound
$C(1+|z|)$ suffices. No time modulus or spatial derivatives of
the target are imposed. Then the nonlinear joint path laws agree
through $T$. This is an alternative sufficient condition, not a
consequence asserted from (H), (L), (C).

## 1. Spatial tails on a strip

All constants below can depend on the strip. Bounded SDE coefficients
give a uniform Gaussian probability tail. On a ball of radius $1/R_z$,
(1) bounds the density ratio. Averaging gives
$p(t,z)\le C R_z^2 e^{-c|z|^2}\le C'e^{-c'|z|^2}$.
Conversely a fixed central ball contains mass at least $1/2$, hence
a point with density bounded below. Join it to $z$ by a line with
$O(1+|z|^2)$ steps of length at most the reciprocal of the largest
$R$ on the segment. This gives $p(t,z)\ge c e^{-C|z|^2}$.
In particular $q(t,x)\ge c e^{-C x^2}$. For $R=(1+x^2)^{1/2}$
and sufficiently large $K$, the conditional density $\pi=p/q$
is bounded by $C e^{-c y^2}$ on $|y|>KR$. On $|y|\le KR$,
integrating in a factor interval of length $c_K/R$ and using
(1) gives $\pi\le C_K R$.

## 2. Spatial smoothing alone provides the time derivative

Let $J$ be a nonnegative smooth compact probability kernel in the
unit disk. For fixed small $\delta>0$ define
$$
 h(x)=\delta/R,\quad
 p^\delta(t,z)=\int h^{-2}J((z-z')/h)p(t,z')dz',\quad
 q^\delta(t,x)=\int p^\delta(t,x,y)dy .
$$
Set $P^*(t,z)=\sup_{|z'-z|\le h} p(t,z')$. Kernel differentiation
and the weak forward equation imply
$$
 |\nabla p^\delta|\le C h^{-1} P^*,\qquad
 |\partial_t p^\delta|\le C h^{-2}P^* .
$$
Indeed the spatial derivative of the kernel includes $h'$ which
is bounded. For the time derivative the generator acts on the
test variable $z'$ with $h$ fixed, and all drift and covariance
entries are bounded. These are weak derivatives with locally
Lipschitz representatives after smoothing. In particular no
derivative of the frozen mean or the coefficients is needed.

On $|y|\le KR$ the ratio $p^\delta/p$ lies between
$\exp(\pm\omega(C_K\delta))$ for sufficiently small $\delta$,
and $P^*\le C p$. On the complement $P^*/q\le C e^{-c y^2}$
uniformly for $\delta\le1$, increasing the minimum admissible $K$
if needed. Consequently $q^\delta/q$ can be made uniformly as
close to one as desired by taking $K$ large and then $\delta$
small. Integrating the derivative estimates yields
$|\partial_x q^\delta|\le C_\delta R q^\delta$ and
$|\partial_t q^\delta|\le C_\delta R^2 q^\delta$.

## 3. A floor and the approximation error

Take the probability density $g(y)=c(1+y^2)^{-2}$, and put
$r=(1-\eta)p^\delta/q^\delta+\eta g$, $w=1/r$.
For any prescribed $\epsilon>0$ one can arrange
$\int(\pi-r)^2/r\le\epsilon^2$ uniformly. Indeed this integral is
$\int\pi^2/r-1$. On the cone the integral of $\pi^2/r$ is at most
$(1+o(1))/(1-\eta)$ by the ratio bounds. Off the cone the integral
is at most $C\eta^{-1}\int_{|y|>K} e^{-2cy^2}/g(y)\,dy$.
Choose $\eta$ small, then $K$ large, then $\delta$ small.
On the cone the derivative estimates divide by the smoothed
density. Outside it the floor dominates the Gaussian upper
bounds for $P^*/q$. Thus
$$
 |\nabla\log w|\le C R,\quad
 |\partial_t\log w|\le C R^2,\quad
 c/R\le w\le C(1+y^2)^2 .
$$
The constants need only be finite after the choices above.

## 4. Localizing the symmetrizer proof

The global lower bound and global translation bound on the weight
in [approximate symmetrization](APPROXIMATE_CONDITIONAL_SYMMETRIZER.md)
are unnecessary here. On each bounded price region $w$ has a
positive lower bound and translations by at most one in either
variable change it by a bounded factor by the log derivative estimate
on the enlarged region. Also $\int\pi^2\le C R$ by Section 1 and
$q$ has the Gaussian upper bound from integrating the joint estimate.
Thus unweighted strip density recovery applies globally, and weighted
recovery applies on each compact price region with its own constants.
The reference weighted cost $\int w\pi^2\le1+\epsilon^2$ is uniform.

After removing the smoothing in the energy identity at fixed price
cutoff, the coercivity constants use only $\int r=1$, the approximation
error, the multiplier modulus and the fixed coefficient bounds.
They do not depend on the localized translation constants. The
remaining terms use only the displayed log derivative bounds.
The polynomial upper bound gives the same Gaussian energy tails by
the factor marginal estimate. Therefore the price cutoff limit,
Osgood continuation from the entrance interval and fixed-mean
cylinder restart of the linked proof apply without change.

This does not remove the small-time tube condition. It replaces
the post-entrance weight assumption by a spatial property of one
actual joint law. No Lean verification is claimed.

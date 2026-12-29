# Future averaging removes the lower threshold on K

Use [conditional propagation](CONDITIONAL_PROPAGATION_WEIGHT.md).
Its path uniqueness conclusion holds for **every fixed $K>0$**.
The key is to approximate the conditional density using later dates
before taking its reciprocal. The weight is deterministic and used
only in a forward equation identity, so no adapted stochastic test
is involved.

## 1. Gaussian diagnostic

For $dX=-a\,dt/2+\sqrt a\,dW$, $dY=s\,dB$ with constant parameters,
joint point start and correlation $\rho$, the conditional density
is Gaussian of variance $\sigma^2 t=s^2(1-\rho^2)t$ and mean
$y_0+b(x-x_0)+dt$ where $b=\rho s/\sqrt a$ and $d=ba/2$.
Write $u=y-y_0-b(x-x_0)-dt$. For $\phi=-\log\pi$,
$$
 \phi_t+K|\nabla\phi|^2
 =1/(2t)-du/(\sigma^2t)
 +[K(1+b^2)-\sigma^2/2]u^2/(\sigma^4t^2).
$$
The propagation inequality is equivalent for smooth profiles to
this expression being bounded above by $C/t$: differentiate along
lines for necessity, integrate along the straight segment and use
Young for sufficiency. Hence on finite horizons every
$0<K<\sigma^2/(2(1+b^2))$ works and larger values fail.
At equality one needs $d=0$. This explains why requiring large
$K$ is problematic even in the constant model.

## 2. A weaker local hypothesis

It suffices that for every $\tau>0$ there exist $d_0,h_0>0$
such that whenever $0<t<s<T$, $s/t\le1+d_0$ and
$|z'-z|\le h_0\sqrt{s-t}$,
$$
 \pi(t,z)\le(1+\tau)\pi(s,z'). \tag{A}
$$
Indeed the previous comparison gives this by choosing both
parameters small, regardless of the size of positive $K$.
For the argument below a single sufficiently small $\tau$ suffices.
The required version is normalized at each price and time.

Fix any $T'<T$. Choose $0<\delta<1$ with $2\delta\le d_0$
and $(1+2\delta)T'<T$. The first section of the propagation note
works with $s=(1+\delta)t$ and windows of radius
$c\sqrt t$, $c=h_0\sqrt\delta/3$, giving
$$
 \sup_y\pi(t,x,y)\le C_\delta/\sqrt t,\qquad
 \int (1+Y^2)^2\pi(t,x,y)^2dy\le C_\delta t^{-1/2}R^4
$$
near zero. On positive strips use the same windows: for the scalar
lower probability with a small window, use the exact log-price
time change $X_s=x_0+B_{[M]_s}-[M]_s/2$, where $M$ is the
martingale part. On the deterministic clock interval
$[\lambda s,\Lambda s]$, require $B_u-u/2$ within $c\sqrt t$
of $x-x_0$. At the left endpoint the Gaussian cost is bounded
below by $c' e^{-C' X^2}$ in the rescaled price coordinate.
The further confinement probability is uniformly positive by
Brownian scaling and the bounded rescaled drift on finite horizons
(e.g. integrate the constant-drift likelihood on the confinement
event). This yields the same moment bounds up to $T'$.

## 3. Regularize in the forward cone

Let $J$ be a smooth positive probability kernel on the plane
proportional to $(1+|z|^2)^{-3}$ and $J_l(z)=l^{-2}J(z/l)$.
Choose $l=\lambda_0\sqrt t$ with $\lambda_0>0$ so small that
$J_l$ has mass at least $1-\tau$ in the ball of radius
$h_0\sqrt{\delta t}$. Set
$$
 r_0(t,z)=\frac1{\delta t}\int_{(1+\delta)t}^{(1+2\delta)t}
             (J_l*\pi(s,\cdot))(z)\,ds .
$$
This is normalized in the factor by Tonelli. From (A),
$r_0\ge (1-\tau)\pi/(1+\tau)$.
Add the floor $r=(1-\tau)r_0+\tau g(y)$ with
$g$ proportional to $(1+y^2)^{-2}$. Therefore
$$
 \int(\pi-r)^2/r\le (1+\tau)/(1-\tau)^2-1 .
$$
Choose $\tau$ first to meet the fixed approximation tolerance in
[conditional symmetrization](APPROXIMATE_CONDITIONAL_SYMMETRIZER.md).
There is no subsequent smallness requirement on $\delta,\lambda_0$
other than the choices just made.

Spatial derivatives of $\log r$ are bounded by $C/\sqrt t$
using $|\nabla J_l|\le C J_l/l$. Also
$|\partial_t J_l|\le C J_l/t$ for this scale.
The time derivative of the moving average has a negative lower
endpoint contribution. For $s_0=(1+\delta)t$ and every
$s_0<s\le(1+2\delta)t$, (A) at identical spatial arguments
gives $J_l*\pi(s_0)\le(1+\tau)J_l*\pi(s)$. Thus the lower
endpoint term is bounded below by $-C_\delta r_0/t$.
The upper endpoint contribution is nonnegative. Consequently
$$
 (\partial_t\log(1/r))_+\le C_\delta/t .
$$
Differentiation holds almost everywhere by the moving integral
rule. On closed strips convolution is bounded by $C/l$ by factor
normalization, so the weight is locally Lipschitz, bounded below
there, and bounded above by $1/(\tau g)$. Spatial translations
on strips have bounded weight ratios. If needed, the absolute
time derivative of $1/r$ has polynomial growth in $y$ on strips
by the floor and the endpoint bounds. This suffices for the energy
chain rule by polynomial-weight local density recovery and tail
bounds. Only the positive log derivative enters the upper estimate.

## 4. Exact closure

The first energy of [two-weight entrance](TWO_WEIGHT_EXACT_ENTRANCE.md)
now gives the exponential initial trace using the polynomial moment
above. For the second energy the derivative costs just proved give
$E'\le C_{\delta,\lambda_0,\tau} E/t$ by the cutoff and absorption
argument of conditional symmetrization. The trace dominates every
fixed polynomial Grönwall loss. This gives equality throughout
$(0,T']$ and the same fixed-mean restart identifies trajectories.
Let $T'\uparrow T$ and use continuity.

This removes the numerical threshold on $K$, not the need to
establish a forward comparison for the actual conditional law.
(A) is stronger than an ordinary Harnack bound with a fixed large
multiplicative constant. Neither (A) nor the full generality of
(H), (L), (C) is established here. No Lean verification is claimed.

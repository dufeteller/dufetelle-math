# Short spatial averaging and the four-sevenths tail threshold

Keep the autonomous bounded elliptic hypotheses of
[path cost entropy](PATH_COST_ENTROPY.md). Its scalar exponent
requirement can be weakened to an available power tail bound with
$\alpha\ge 4/7$. This note does not assert availability for all
contrasts. There is no imposed bound on the entropy growth exponent.

## 1. Work on a single shell

Use outward coordinates on a shell of radius $L$ on $[s,2s]$,
with the usual enlargement and compact modification. Write
$$
 H=s/L,\quad D=s/L^\alpha,\quad e=s^{-\kappa}D,\quad
 W=c_d\min(D,H/\sqrt e).
$$
Here $W$ is a length, not the entropy weight. The constants in this
section are uniform on polynomial windows. Fix a good peak of height
$d$ at $(t,l)$ and write $q_0=q_t(l)$,
$B^2=C(t,l)/q_0$ for linear excess $C$. Put $t'=t+H^2$.
We claim that an interval $I$ of length comparable to $W$ with
left endpoint $l$ satisfies
$$
 \int_t^{t'}\int_I kv\,dz\,du\ge c'_d W H^2/D^2. \tag{1}
$$
In fact one can use $I=[l,l+W]$ and retain this lower bound on
a fixed inner subinterval $l+[W/8,W/4]$.

Recall the short estimates of [displaced thresholds](DISPLACED_THRESHOLD.md)
and [peak persistence](VARIANCE_PEAK_PERSISTENCE.md). On this
time interval $q_u(l+z)\le C_1q_0$ for all $0\le z\le D$:
at the initial date use ordered transitions outwards, then
Gaussian convolution with the good-date ratio bound inwards.
Also $k\le C_2/H^2$ throughout the enlarged shell,
$C(u,l)\le C_3 B^2q_0$, and
$\int_t^{t'}q_u(l)v(u,l)\,du\ge c_d'' H^2q_0$.
These short estimates use no relation between $e$ and $H^2/D^2$.

The mean errors from [truncated motion](TRUNCATED_PEAK_MOTION.md)
are $|N-n|\le C_4e$, $|N_t-kv/n|\le C_4ek$.
If $H^2/B^2\ge K_de$ with a sufficiently large fixed $K_d$,
they transfer the change of $n$ at $l$ to every point of $I$
and back to $\int kv$, since $s^{-\kappa}W\le e$. This gives
(1) on the inner interval. We now handle $H^2/B^2<K_de$.

## 2. A nearly affine integrated flux

Put $n_0=n(t,l)$ and
$$
 Z(z)=C(t',z)(N(t',z)-n_0)-C(t,z)(N(t,z)-n_0).
$$
For $u\in[t,t']$, $|n(u,l)-n_0|\le C_d e$ by the preceding
mean errors and $k(u,l)\le C_5/B^2$ (excess increases and density
is bounded above). Thus $|n(u,z)-n_0|\le C_d'e$ throughout $I$.
Differentiating the two linear excess integrals twice in strike gives
$$
 Z''(z)=q_{t'}(z)(n(t',z)-n_0)-q_t(z)(n(t,z)-n_0),
 \qquad |Z''|\le C_d'' q_0 e .
$$
On the other hand the product generator identity gives
$$
 Z(z)=\int_t^{t'} \frac{a(u,x_z)q_u(z)}{2n(u,z)}v(u,z)\,du
             + O_d(e H^2 q_0).
$$
Indeed the leading additional term is $aq(n-n_0)/2$ and the
generator errors are bounded by a constant times the tail plus
excess, at most $C D q_u(z)$ by scalar suffix control. In particular
$Z(l)\ge c_d''' H^2q_0$ for small times and $Z(l+W)\ge-O_d(e H^2q_0)$.
The difference from the chord is bounded by $C_d''q_0 eW^2/8$.
Choose $c_d$ sufficiently small after $K_d$ so this is at most
one quarter of the left endpoint lower bound. Consequently
$\int_t^{t'}q_u(z)v(u,z)\,du\ge c_d^* H^2q_0$ on the inner
interval. Since $C(u,z)\le C(u,l)\le C_3 B^2q_0$ this yields
(1), even pointwise in that interval after omitting the length
factor. No temporal derivative of the conditional mean was taken.

## 3. Sampling a moving price

In [path cost entropy](PATH_COST_ENTROPY.md) only finitely many
comparable shells $L\asymp R_*=\sqrt{sY}$ occur, with constants
depending on the fixed window parameters. Take the minimum of the
above lengths over these shells, reducing it further by a fixed
factor if necessary. Denote it by $W_*$, comparable to each $W$.
The chord argument also holds with $W_*$ throughout.

A path of total variation $O(L)$ can spend only a vanishing fraction
of the slab within $W_*/100$ of a good peak. Indeed pack such dates
on each shell with separation $H^2$ and choose a peak at each
selected date. Track the path value at selected dates by a staircase
reset when its distance from the last sampled position exceeds
$W_*/50$. Add a fixed outward shift $3W_*/16$ to the staircase.
Then on each selected forward interval the position belongs to the
inner interval of that peak, up to endpoints. Use the signed
outward coordinate of the path for each ray. The sum of jump lengths
is $O(L)$ and their number is $O(1+L/W_*)$. The good-date jump
bounds and telescoping of [BV paths](VARIANCE_BV_PATHS.md) give
$$
 \int kv\le C_d s^{-\kappa}L(1+D/W_*).
$$
The disjoint forward intervals each cost at least $c_d^* H^2/D^2$,
so maximal packing bounds the fraction by
$$
 C_d s^{1-\kappa}L^{1-2\alpha}(1+D/W_*)
 \le C'_d\left(s^{1-\kappa}L^{1-2\alpha}
       +s^{3(1-\kappa)/2}L^{2-7\alpha/2}\right).
$$
This vanishes for $\alpha\ge4/7$ uniformly in the relevant shells.

## 4. Paying for a narrower smoothing radius

First consider any sequence of slabs with $R_*\to\infty$ and
choose the available exponent in $[4/7,1)$, decreasing it if needed.
Then $W_*/(s/R_*)\to\infty$, since both $D/H$ and $1/\sqrt e$
diverge. In the value construction of path cost entropy take a
Lipschitz majorant equal to one within $W_*/400$ of the active
set and supported within $W_*/100$. The preceding occupation
estimate gives $0\le u\le o(Y)$ as before. Smooth the value
in price at radius $W_*/400$ using a probability kernel $\rho$
obtained by scaling the normalized square of a compact smooth bump.
Thus $\int |\rho'|^2/\rho\le C/W_*^2$ with zero convention.
For $\phi=\rho*u$ the convolved value inequality retains the
full term $C_1 \rho*|u_x|^2$. By Cauchy-Schwarz,
$$
 |\phi_{xx}|\le (C/W_*)\sqrt{\rho*|u_x|^2},
 \qquad |\phi_x|^2\le\rho*|u_x|^2 .
$$
Taking $C_1$ sufficiently large pays for both derivatives in
the weighted entropy inequality up to $C'/W_*^2$. Its integrated
cost divided by $Y$ is $O((s/R_*)^2/W_*^2)=o(1)$.
All weight derivatives needed for the score truncation still
have polynomial bounds since the shell window is polynomial.
This proves the same slab estimate as in path cost entropy.

On sequences with $R_*$ bounded use instead the original radius
$c_d s^\kappa$ of path cost entropy, reduced if needed near the
central boundary. The motion estimate of peak occupation applies
on bounded shells for any available positive exponent, because
$s^{1-\kappa}L^{2-3\alpha}\to0$ there. Its original smoothing
cost is negligible. Every sequence of slabs has a subsequence
of one of these two types. With the same fixed small production
parameters the inequality $y(s)\le(3/2)y(2s)$ must therefore hold
eventually, or a violating sequence would contradict one of the
two arguments. Dyadic iteration and the retained strip argument
give equality at each date and then on path space.

This calculation is analytical and has not been verified in Lean.
It does not remove the auxiliary reference and ellipticity assumptions
or prove the required scalar power for every target in (H).

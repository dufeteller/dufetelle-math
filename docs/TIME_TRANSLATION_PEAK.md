# Backward persistence without ordering of multiplier levels

Keep [backward persistence](BACKWARD_PEAK.md), including full (H),
a joint point, bounded elliptic joint setting, bounded drift,
bounded uniformly positive spatially Lipschitz multiplier, the
spatial bounds on primitive coefficients, reference mean bound
$\operatorname{Lip}_x n\le Ct^{-\kappa}$ with $0\le\kappa<1/2$,
and the global score, comparison, trace and strip inputs.
Replace multiplier autonomy and second derivatives by the following
time translation condition in the spatial supremum norm:
$$
 \int_{s/2}^{3s}\|V(u+r)-V(u)\|_\infty\,du
 \le C s^{1-\kappa}\sqrt{|r|},\qquad |r|\le s^2 . \tag{T}
$$
There is no ordering or fixed profile. The variance conclusion
holds for $2M(1-\alpha)<1-2\kappa$, hence the same conditional
uniqueness result as in backward persistence. This is an alternative
to [ordered profiles](ORDERED_BACKWARD_PEAK.md), which permits
arbitrary measurable time changes within its order class.

Condition (T) includes a time Hölder half modulus with constant
$Cs^{-\kappa}$ on enlarged slabs. It also permits jumps, since
total variation $O(s^{-\kappa})$ on $[s/3,4s]$ gives a translation
integral at most $C s^{-\kappa}|r|$. For instance
$2+\beta(t)\tanh y$ with $\beta(t)=(-1)^{\lfloor\log_2 t\rfloor}/2$
for positive times meets (T) and reverses the order repeatedly.
This checks only the multiplier condition for the example.

## 1. An error independent of the threshold

Use $H=s/L$, $D=s/L^\alpha$ on a shell of radius $L\ge1$
and its fixed enlargement. Use $L=1$ with adjusted constants on
compact rays separated from the start. Let $G$ smooth $V$ in
space at radius $H$ and in time at radius $H^2$. Define
$e(u)=\|G(u)-V(u)\|_\infty$, $j(u)=\|\partial_u G(u)\|_\infty$.
By (T), spatial Lipschitz continuity and cancellation of the
differentiated time kernel,
$$
 \int e\le C s^{1-\kappa}H,\qquad
 \int j\le C s^{1-\kappa}/H
$$
on the displayed slab. The spatial gradient is bounded and the
Hessian is $O(1/H)$.

Write $\Lambda(u)$ for the nonnegative logarithmic scalar score
moment of [conditional translations](CONDITIONAL_TRANSLATIONS.md),
with bounded slab averages. At almost every date throughout the
enlarged shell,
$$
 k=aq/(2C)\le C_1(H^{-2}+\Lambda(u)/s).
$$
Indeed on segments of length $z\le H$ starting at the threshold,
the scalar Gaussian lower bound and segment Jensen there give
an absolute log increment bounded by
$C_2(z/\sqrt s)\sqrt{\Lambda(u)+C_3 L^2/s+
\log_+(C_3\sqrt s/z)}$. This is bounded on distances up to
$(H^{-2}+\Lambda(u)/s)^{-1/2}$. Integrate the linear excess on
that outward interval. Thus for
$$
 A(u)=e(u)/H^2+j(u)+\Lambda(u)/s+1/H
$$
we have $ke+j+1/H\le C_4 A$ (use bounded $e$) and
$\int A\le C_5 s^{-\kappa}L$. Extend $A$ by zero outside the slab.

## 2. Excess balance and good starting dates

Let $N$ be the excess mean of the smooth moving test $G$.
With $U,g$ as in the [second excess budget](SECOND_EXCESS_BUDGET.md)
the product rule gives
$$
 |N-n|\le e+C_6s^{-\kappa}U,\qquad
 |N_t-kv/n|\le C_7(A+ks^{-\kappa}U+g).
$$
Indeed $R[GV]/n$ differs from $n+v/n$ by at most $e$, and the
generator on $G$ costs $O(j+1/H)$ in addition to the bounded
gradient terms. Integrating as in that budget gives
$\iint kv\le C_8 s^{-\kappa}L^2$, since the shell length is $O(L)$.

Put $\theta_0=H^2/D^2$. Require at the peak date $t$
$$
 \mathcal M A(t)\le \epsilon_s/D^2 ,
$$
where $\mathcal M$ is the uncentered interval maximal operator.
The exceptional slab fraction is at most
$C\epsilon_s^{-1}s^{1-\kappa}L^{1-2\alpha}$ by weak type $(1,1)$.
Also require $e\le\epsilon_s\theta_0$ at $t,t+H^2$ and the shifted
left endpoints $t-4\epsilon_d R^2H^2$ of backward persistence
for all dyadic length classes $R\lesssim D/H$. Markov gives the
same bound per shift since $H/\theta_0=D^2/H$.
All these fractions summed over shells and shifts tend to zero
for $\epsilon_s$ a sufficiently small positive power of $s$,
by the window restriction. Retain the scalar good dates and
shifted scalar bounds there as well.

On $[t,t+H^2]$ the integrated $A$ cost is at most
$\epsilon_s\theta_0$. On any of the enlarged backward intervals
$J_R$ it is $O(\epsilon_s)$. Therefore the change of $n$ differs
from $\int kv/n$ by $o(\theta_0)$ on the first interval and
$o(1)$ on the latter, uniformly on the enlarged shell. Indeed
$U=O(s)$, $g\le Csk$, and $\int k$ is respectively $O(1)$ and
$O(1+R^2)$ by scalar convolution as in backward persistence.
Use $s^{1-\kappa}=o(\theta_0)$ and the endpoint bounds above.

## 3. Freezing the multiplier only inside the variance estimates

For every interval $J$ containing $t$ of length between $H^2$
and $C_{10}D^2$ inside the slab,
$$
 \fint_J\|V(u)-V(t)\|_\infty\,du
 \le \fint_J e+e(t)+\int_J j=O(\epsilon_s).
$$
Hence conditional variances computed at date $u$ with multiplier
frozen at $t$ differ from the actual ones by $O(\epsilon_s)$
in time average uniformly in price. This uses bounded multipliers.

At a peak use the starting section compactness and Gaussian lower
bound of [ordered profiles](ORDERED_BACKWARD_PEAK.md) with the
fixed test $V(t)$, uniformly Lipschitz in space. At the original
threshold this gives frozen variance bounded below on the last
half of $[t,t+H^2]$. It gives the same integrated lower bound
up to a fixed factor for the actual variance since $k\le C/B^2$
there and the frozen lower bound holds with $q\ge c q_0$.
Here $B^2=C(t,l)/q_0$ as in displaced transfer.
The short change of $n$ is thus at least $c_d H^2/B^2$.
Transfer it to the displaced interval $I$ as in
[displaced thresholds](DISPLACED_THRESHOLD.md) using section 2.
On $I$ the scalar bound $q\le C q_0$ allows replacing actual
variance by frozen variance in the resulting space-time lower
bound $\int_t^{t+H^2}\int_I qv\ge c_d H^2 B q_0$.
Select $\tau_0$ for the frozen variance. Bounded $B/H$ can
instead be counted directly as in the original proof.

Apply the backward cutoff proof with the fixed test $V(t)$,
mollified spatially at radius $B$ as in ordered profiles.
For its final centering at each earlier $u$, choose $n(u,l)$.
The difference of the frozen conditional mean at $z\in I'$
from this constant is at most
$C s^{-\kappa}B+\|V(u)-V(t)\|_\infty$.
Its squared contribution integrated in time is negligible since
the mass on $I'$ is $O(B q_0)$ and the backward interval of
length $\epsilon_d B^2$ lies inside $[t-\epsilon_d B^2,t+H^2]$
of comparable length for large $B/H$. Use the same time average
to replace frozen variance by actual variance. This yields
$\int_J\int_{I'}qv\ge c_d' B^3 q_0$ on the backward interval.
The bound $C(u,z)\le C_{11}B^2q_0$ there gives a threshold with
$\int_J kv\ge c_d''$. Section 2 transfers this to a fixed change
of $n$ on $J_R$ and then to a width $c_d'''s^\kappa$.
The unchanged budget and counting argument now prove the claim.
The same separation between one-time and trajectory equality
applies. Neither (T) nor the other auxiliary inputs have been
deduced from (H), (L), (C). This argument is not Lean verified.

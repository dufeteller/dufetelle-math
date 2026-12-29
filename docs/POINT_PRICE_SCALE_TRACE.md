# Point-price trace with a singular energy coefficient

Use the positive-strip identity (1) of
[integrated scale pairing](INTEGRATED_SCALE_PAIRING.md).
The initial multiplier need not be deterministic. For any deterministic
centering $b(t)$ define
$$
 d(t)=E_1 U_t-E_2 U_t,\quad
 A_r(t)=\sum_i\|U_t-b(t)\|_{L^r(P_i)},\quad r>1.
$$
At a common price start $x_0$ with common price marginals,
$$
 \sqrt{\mathcal E(t)}
 \le e^{x_0/2}|d(t)|+K_r t^{1/4} A_r(t). \tag{1}
$$
Here the scalar input is a uniform Gaussian tail for
$|X_t-x_0|/\sqrt t$ near zero. No joint Gaussian bound is required.

Indeed write $h_z(x)=1_{x<z}$. The exact decomposition is
$$
 W=d(t)h_{x_0}+
 \sum_{i=1}^2(-1)^{i+1} E_i[(U_t-b(t))(h_{X_t}-h_{x_0})].
$$
The squared weighted distance of the indicators is
$|e^{X_t}-e^{x_0}|$. Minkowski and Hölder with conjugate exponent
$r'$ give (1), since
$\||e^{X_t}-e^{x_0}|^{1/2}\|_{r'}=O(t^{1/4})$
by $|e^z-1|\le |z|e^{|z|}$ and the scalar input.
In particular bounded $A_r$ and $d(t)\to0$ suffice for the trace.

## Absorption at the initial endpoint

Suppose for almost every positive time
$$
 2\langle W,C+TG\rangle_e-\langle w,Z\rangle_e
 \le (\lambda/t+k(t))\mathcal E(t)
$$
with $k\in L^1(0,T)$. If $d=O(t^\delta)$ and
$A_r=O(t^\beta)$, uniqueness of the scale follows whenever
$$
 \lambda<\min(2\delta,1/2+2\beta).
$$
Omit the first restriction when $d=0$. Indeed
$t^{-\lambda}\exp(-\int_0^t k)\mathcal E(t)$ is nonnegative,
nonincreasing on positive strips and tends to zero by (1).
At equality it suffices to have little-oh for each binding rate.
This uses a strip differential bound, stronger in time than the
cumulative assumption in the linked note.

For a common autonomous multiplier law $d=0$. More generally a
common initial mean and uniformly bounded expected absolute drifts
give $d=O(t)$ for true martingale noise. With random initial
multiplier and bounded $r$-moments take $b=0$ to allow
$\lambda<1/2$. With deterministic initial multiplier take $b=U_0$
and $r=2$ when the drift and noise coefficients have uniformly
bounded second moments. Cauchy–Schwarz in time and Itô isometry
give $A_2=O(\sqrt t)$, allowing $\lambda<3/2$.
These bounds concern the multiplier process itself.

No differential pairing estimate is deduced from (H), (L), (C)
here. Vanishing energy identifies conditional means almost everywhere.
Trajectory uniqueness additionally needs a suitable fixed-mean
theorem for the candidate laws. This is an analytical argument.

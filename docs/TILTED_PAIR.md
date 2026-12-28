# Two probability metrics and a logarithmic occupation estimate

## A scale-independent section inequality

Let $P_i$ be the two conditional distributions of the factor at
a fixed price and time. Assume only $V\ge0$ and
$0<m_i=\int V\,dP_i<\infty$. Write $Q_i=(V/m_i)P_i$ for the
variance-weighted probability laws. Use densities with respect to
any common dominating measure and define
$$
 u_i=\sqrt{P_i},\quad v_i=\sqrt{Q_i},\quad
 h_i=\|v_i-u_i\|_2,\qquad
 d^2=\|u_1-u_2\|_2^2+\|v_1-v_2\|_2^2 .
$$
Let $L$ be the sum of the two correction norms from
[the bounded test](BOUNDED_FLUX_TEST.md), with the integral of
absolute density convention. Then
$$
 L\le 5(h_1+h_2)d,\qquad
 L^2\le 50(h_1^2+h_2^2)
 [\mathrm{KL}(P_1\Vert P_2)+\mathrm{KL}(Q_1\Vert Q_2)] . \tag{1}
$$
There is no multiplier bound, weighted norm or lower overlap
constant. The second entropy is additional. The tilted distance is not controlled by the original entropy
alone without a tail condition.

Indeed put $b_i=v_i-u_i$, $s_i=v_i+u_i$. Pointwise
$$
 (b_1+b_2)(s_1-s_2)=
 (Q_1-P_1)-(Q_2-P_2)+2(u_1v_2-u_2v_1).
$$
The determinant has constant sign, since it is
$u_1u_2\sqrt V(1/\sqrt{m_2}-1/\sqrt{m_1})$.
The signed correction integrates to zero. Consequently twice
the integral of the absolute determinant is bounded by the
$L^1$ norm of the left side. By the triangle inequality the
price correction difference has norm at most
$2\sqrt2(h_1+h_2)d$. For the mixed correction use
$2(u_iv_i-P_i)=Q_i-P_i-b_i^2$ and
$\|b_1^2-b_2^2\|_1\le\sqrt2(h_1+h_2)d$.
The resulting constant is $7\sqrt2/2<5$. The entropy bound follows
from the Hellinger inequality. All these statements are invariant
under multiplying $V$ by the same positive function of time and
price in both laws.

### Why the second distance matters

On two points take $V=(1,1/\epsilon)$ and let the probabilities
of the second point be $\epsilon$ and $2\epsilon$ with
$0<\epsilon<1/4$. The original relative entropy tends to zero,
whereas the tilted probabilities tend to $1/2$ and $2/3$.
The price correction difference therefore has norm tending to
$1/3$. Thus a uniform bound vanishing with original entropy alone
is false for arbitrary sections. This example does not produce
two calibrated solutions or refute nonlinear uniqueness.

## Returning to the original entropy with the power assumption

Let $H=\|u_1-u_2\|_2$, $\beta>1$, $m=\max(m_1,m_2)$ and
$T=\sum_i\int(V/m_i)^\beta dP_i$. Normalizing the two vectors
$\sqrt V u_i$ costs at most twice their difference divided by
the **larger** norm: insert the vector of smaller norm divided
by the larger norm and apply the reverse triangle inequality.
Thus
$
 \|v_1-v_2\|_2^2\le4\int (V/m)(u_1-u_2)^2
 \le 4 T^{1/\beta} H^{2(1-1/\beta)} .
$
The second step is Hölder for the measure $(u_1-u_2)^2$,
bounded by $P_1+P_2$. With the ratio-power hypothesis of
the V5 framework, $T\le 2B_\beta\sum_i P_i(R)$ whenever
the conditional potential moments are finite. Indeed Jensen
in a second independent factor draw bounds $(V/m_i)^\beta$
by the average of the ratio power. The gap in the denominator
of the assumed bound is at most one. Integrate in both draws.

Consequently, for the common price law $q$ and
$E=\int H^2dq$, another Hölder inequality yields
$
 \int d^2dq\le E+4(\int T\,dq)^{1/\beta} E^{1-1/\beta}.
$
Here $E$ is bounded by the original joint relative entropy.
The same inequality holds for any common integration measure
where the right side is finite. Integrability of the potential
under price measure does not automatically imply it under
threshold occupation. Also the power $1-1/\beta$ is sublinear.

## Accumulating the within-law distances

Use the harmonic excess $C$, threshold process, reverse date
$v=t-r$, weight $k=aq/(2C)$ and stopping at $l>0$ or $t_0>0$
from [threshold occupation](THRESHOLD_OCCUPATION.md). Keep the
scalar price assumptions there and the calibrated price
characteristics. For this part let $V>0$ along each law and
suppose $Y=\log V$ has an Itô decomposition with drift $b_Y$
and vector noise coefficient $\nu_Y$. Write $X$ for the outward
log price displacement, $\nu_X$ for its noise and
$W=1+\exp(X_+)$. Assume for each law
$$
 M_t=\sup_{0\le v\le t}E[W_v|Y_v|]+
 \int_0^t E[W_v(|b_Y|+|\nu_Y|^2+|\nu_X||\nu_Y|)]\,dv<\infty .
$$
Assume also the harmonic excess moment identities and local
stopped Itô regularity for the smooth bounded truncations below.
For instance locally bounded time envelopes of the weighted
expectations in the integral on positive strips suffice with
locally bounded scalar density: the threshold second derivative
is locally bounded and the equation gives locally bounded weak
time derivative. This is a separate sufficient condition, not
deduced here from (H), (L), (C).

For each law one obtains with an absolute constant $K$
$$
 E^*\int_0^\sigma k\,[\mathrm{KL}(P_i\Vert Q_i)+
 \mathrm{KL}(Q_i\Vert P_i)](v,Z_r)\,dr
 \le K M_t/C(t,z). \tag{2}
$$
In particular the bound is independent of the earlier date
$t_0$. Unlike the bounded-test exponential estimate, this is a
first moment and can be large in the wings.

To prove it set $f_j(y)=j\tanh(y/j)$ for integers $j\ge1$.
These contractions are increasing and bounded with
$|f_j(y)|\le |y|$, $|f_j''|\le2$. Put
$B_j=E[\phi(X-z) f_j(Y)]$ and
$\Gamma_j=Q_i(f_j(Y))-P_i(f_j(Y))$.
The latter is nonnegative by monotonicity and the covariance
formula. The same kink calculation as for the bounded test gives
$$
 (\partial_v-\mathcal L)B_j=aq\Gamma_j/2+J_j.
$$
On thresholds above $l$, $|B_j|$ is bounded by $M_t$ and
$|J_j|$ by a constant times the integrand in $M_t$, uniformly
in $j$. This follows from the chain rule, since both $\phi$
and its first derivative at $X-z$ are bounded by $W$ there.

Apply the unweighted reverse threshold diffusion to $B_j$,
stopping first also at a finite upper threshold. Integrating
the drift and using the two endpoint bounds gives
$E^0\int aq\Gamma_j/2\,dr\le K M_t$. Remove the upper stop
by nonnegativity. The density of the weighted law up to each
stopped date is $C(v,Z_r)/C(t,z)$. Tonelli therefore yields
$E^*\int k\Gamma_j\,dr\le K M_t/C(t,z)$.
Finally
$$
 \Gamma_j=\int (V/m_i-1)
 [f_j(\log V)-f_j(\log m_i)]\,dP_i .
$$
The integrand is nonnegative and converges to the corresponding
logarithmic expression. Its integral in the limit is exactly
the sum of the two relative entropies since $dQ_i/dP_i=V/m_i$.
Fatou in section and occupation proves (2), allowing infinite
values before integration.

## Two-law consequence and limitation

From (1), (2) and $h_i^2\le\mathrm{KL}(P_i\Vert Q_i)$,
$$
 E^*\int_0^\sigma k L\,dr
 \le 5\sqrt{2K(M_{1,t}+M_{2,t})/C(t,z)}
       \left(E^*\int_0^\sigma k d^2\,dr\right)^{1/2}.
$$
The same weighted threshold measure is used for both laws.
For an exponential OU multiplier with deterministic initial
factor and constant coefficients the moment requirement follows
from Gaussian factor moments, bounded log noise, Gaussian price
tails and $E[W|\nu_X|^2]=E[Wa]$ by calibration. This checks the
moment requirement, not uniqueness.

Closing the estimate still requires controlling the tilted
law difference together with the original difference. The
section obstruction above rules out a particular uniform
shortcut, not a dynamical argument. This note is analytical
and has not been certified in Lean.

[Lyapunov-weighted entropy](LYAPUNOV_PAIR.md) absorbs the factor-side power cost into the dissipation and isolates the conditional mean cost.

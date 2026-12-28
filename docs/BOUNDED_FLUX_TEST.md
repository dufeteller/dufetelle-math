# Bounded test functions for unbounded calibration multipliers

## Result and cost of the new metric

Use two calibrated laws with the same price marginal, any target
(H), and a common nonnegative multiplier $V$. At almost every
price and time let $P_i$ be the conditional factor laws and assume
only $0<m_i=P_i(V)<\infty$ for the following section calculation.
Set $U=V/(1+V)$ and
$$
 \Gamma_i=P_i[(V/m_i-1)U],\quad
 w_i=(1+V)(1+m_i)/m_i,\quad
 H_w^2=\int\max(w_1,w_2)(\sqrt{P_1}-\sqrt{P_2})^2 .
$$
Use densities relative to any common dominating measure. In the
last integral and below square roots are of densities. For
$b=1,1/2$ write $F_{i,b}$ for the signed measure with density
$(V/m_i)^b-1$ relative to $P_i$. With total variation norm denoting
the integral of absolute density, put
$L=\sum_b\|F_{1,b}-F_{2,b}\|_{\rm TV}$. Then
$$
 0\le\Gamma_i=P_i\!\left[\frac{(V/m_i-1)^2}{w_i}\right]\le1,
 \qquad L\le 6H_w(\sqrt{\Gamma_1}+\sqrt{\Gamma_2}). \tag{1}
$$
Under the single-law assumptions below, the common weighted
threshold diffusion of [threshold occupation](THRESHOLD_OCCUPATION.md)
satisfies
$$
 E^*\exp\left(\lambda\int_0^\sigma
       k\,\frac{L^2}{H_w^2}(t-r,Z_r)\,dr\right)
 \le K\exp(c(z-l)). \tag{2}
$$
Here $k=aq/(2C)$, with the harmonic excess $C$ and stopping
conventions of that note. Take the ratio zero when $H_w=0$.
This extends the occupation estimate for the flux corrections
to certain unbounded models by changing the input metric.
It does not prove a bound for unweighted Hellinger distance or
for the relative variance itself.

## Section calculation

Subtract $m_i/(1+m_i)$ from $U$ in the definition of $\Gamma_i$.
The resulting product is exactly the square divided by $w_i$.
The upper bound follows from $0\le U\le1$ and $P_i(V/m_i)=1$.
All the quantities in (1) are finite. In particular
$H_w^2\le (1+1/\min m_i)(2+m_1+m_2)$.

Write $u_i=\sqrt{P_i}$, $\xi=\int u_1u_2$ and label the means
so $m_1\le m_2$. With $f_i=(V/m_i)^b-1$ one has
$$
 P_1 f_1-P_2 f_2 =
 (u_1-u_2)(u_1f_1+u_2f_2)+u_1u_2(f_1-f_2).
$$
The first term costs at most $H_w(\sqrt{\Gamma_1}+\sqrt{\Gamma_2})$
by weighted Cauchy-Schwarz, since $|s^b-1|\le |s-1|$.
For the second use the [overlap identity](PAIR_FLUX_OCCUPATION.md)
and weighted Cauchy-Schwarz on the centered factors to get
$$
 \xi(1-m_1/m_2)
 \le H_w[(m_1/m_2)\sqrt{\Gamma_1}+\sqrt{\Gamma_2}].
$$
Also $\int u_1u_2 V/m_1\le \xi+H_w\sqrt{\Gamma_1}$
by subtracting one and centering under $P_1$. This upper bound
holds for the square root as well by the arithmetic-geometric
mean inequality. Multiply it by $1-(m_1/m_2)^b\le1-m_1/m_2$.
The second term thus costs at most
$H_w(2\sqrt{\Gamma_1}+\sqrt{\Gamma_2})$. Summation gives (1).
The constants here are independent of the two conditional means.
The metric itself can become large near zero or at infinity.

## Single-law occupation assumptions and proof

Assume the scalar price law and positive-strip regularity needed
for the harmonic excess calculation, in particular locally bounded
price density and the scalar price equation. Instead of boundedness
and smoothness of $V$ require that the bounded process $U$ admit
an Itô decomposition with drift $b_U$ and vector noise coefficient
$\nu_U$ with $|b_U|+|\nu_U|\le K_0$ up to the horizon. This is
a sufficient extra hypothesis, not a consequence claimed for
general (H), (L), (C). The price characteristics are those of
the calibrated law. For $G$ the conditional covariation rate of
oriented price and $U$, conditional Cauchy-Schwarz gives
$$
 |G|\le K_0\sqrt{a}\,P_i(\sqrt{V/m_i})\le K_0\sqrt a .
$$
In particular the instantaneous price volatility itself need
not be bounded. In the harmonic excess argument use
$B_U=E[\phi(X-z)U]$ and $N=1+B_U/C$, so $1\le N\le2$.
The threshold operator is $\mathcal L=a(\partial_{zz}+e\partial_z)/2$.
The kink term in $\partial_t B_U$ uses $P_i(UV/m_i)$ while
$\mathcal L B_U$ uses $P_i(U)$. Hence
$$
 (\partial_t-\mathcal L) B_U=aq\Gamma_i/2+J_U,
 \qquad |J_U|/C\le K_1(1+p),\qquad p=-C_z/C .
$$
To justify the kink calculation smooth the payoff and truncate
at infinity first. Terms involving $V/m_i$ are integrable
against any nonnegative price-only weight with finite price
expectation by calibration. This also handles squared stochastic
integrands with the price noise. The $U$ integrands are bounded
apart from the payoff factors. Gaussian price tails therefore
justify cutoff removal and the kink identity holds in distributions.
Locally on positive strips the spatial second derivatives are
bounded by the price density and exponential moments, and the
equation then gives locally bounded weak time derivatives.
The same stopped Itô computation as in threshold occupation applies.

In reverse time the drift of $N$ is $-k\Gamma_i-J_U/C$.
The exponential supermartingale argument of that note with
lower and upper bounds one and two yields an exponential moment
of $\int k\Gamma_i$ for each law. The threshold measure depends
only on the common price marginal. Now $L^2/H_w^2\le
72(\Gamma_1+\Gamma_2)$ and Cauchy-Schwarz proves (2).

## Examples of the bounded test assumption

* For $V=Y$ with nonnegative CIR factor of drift $\kappa(\theta-Y)$
  and noise $\eta\sqrt Y$, the drift of $U$ is
  $\kappa(\theta-Y)/(1+Y)^2-\eta^2Y/(1+Y)^3$
  and the noise coefficient is $\eta\sqrt Y/(1+Y)^2$.
  Both are bounded even at zero.
* For $V=\exp(\beta Y)$ with OU factor of drift
  $\kappa(\theta-Y)$ and constant noise $\eta$, the derivatives
  of $U$ are $\beta U(1-U)$ and
  $\beta^2 U(1-U)(1-2U)$. The product of the first derivative
  with the linear drift stays bounded by exponential decay for
  $\beta\ne0$, and vanishes for $\beta=0$.
* For a general autonomous factor multiplier $V=g(Y)$ it
  suffices that $f=g/(1+g)$ have an Itô formula with bounded
  $b f'+\eta^2 f''/2$ and $\eta f'$ along the law.
  This allows price-dependent factor coefficients satisfying
  those bounds. The abstract calculation also allows $V(t,x,y)$
  when the stated drift and noise bounds on its transform hold.

These checks concern the bounded test assumption only. They do
not verify a full comparison theorem for these families.

## Remaining gap

With the zero convention, (2) bounds the accumulated correction
relative to $\int k H_w^2$ by the same pathwise Cauchy-Schwarz
argument as for bounded multipliers. It gives no control of that
input energy by the original unweighted entropy. In particular
one must still control the weight in the two-law problem and
close the evolution of the law difference. This is an analytical
estimate, not a Lean certificate or a proof of nonlinear uniqueness.

[Two probability metrics](TILTED_PAIR.md) give an alternative via determinant cancellation, the V5 powers and logarithmic occupation.

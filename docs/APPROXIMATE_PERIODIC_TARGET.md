# Approximate periodicity in value on moving price intervals

## Conditional theorem

Keep the joint assumptions of
[periodic exterior comparison](PERIODIC_EXTERIOR_TARGET.md),
including ordinary reference factor transport, bounded ellipticity,
ordering, strip, trace and score inputs. Replace exact periodicity
by the following additional assumption on the full target (H).

On each outward ray, for every large $l$, the target on
$[l/2,2l]$ is within $\epsilon_l$ in uniform norm of a spatially
periodic target $a_l$ on the line. The approximants satisfy (H)
with common constants. Periods $P_l\ge1$ and errors satisfy
$$
 P_l+l\epsilon_l=O_\delta(l^\delta)
 \quad\text{for every }\delta>0 .
$$
Periods and approximants may depend on the interval. Use essential
bounds in time. No derivative approximation is required.

Then the same conclusion holds for joint laws at every date and
trajectory laws. For example, outside a bounded interval one may take
$$
 a(t,x)=2+\tfrac14\sin(x-\omega(t))
       +\frac{\beta(t)}{4(1+|x|)}\sin(x^2),
 \qquad |\beta|\le1 ,
$$
for arbitrary measurable time functions. The perturbation has bounded
slope that need not decay. This checks only the target condition.

## 1. Comparing rare tails by conditioning the drift

Consider two scalar diffusions from the same point with common
ellipticity, upper and spatial Lipschitz bounds, and variances within
$\epsilon\le1$ globally. Write $\sigma_i$ for their positive square
roots and $b_i=\pm\sigma_i^2/2$ with the same sign. Let $S_i(r)$
denote the probability of displacement at least $r$ in duration
$u\le1$ from any start date, and $I_i=-\log S_i$. For large $r$
and sufficiently small $\epsilon$,
$$
 I_2(r-1)\le I_1(r)+C(1+\epsilon r^2/u). \tag{1}
$$

In a Brownian realization of the first diffusion $X$, condition the
whole probability space on the terminal event defining $S_1(r)$.
Under this conditional law the original Brownian motion is
$B+\int h\,ds$ with $B$ Brownian, and for $A=\int_0^u h^2ds$,
$$
 E A=2I_1,\qquad E A^2\le C(I_1^2+I_1).
$$
Indeed the conditional density martingale is the conditional event
probability divided by $S_1$. Represent its stochastic logarithm
in the Brownian filtration and stop before zero or unbounded energy.
Under the conditioned law its log is
$\int h\,dB+\tfrac12\int h^2 ds$ and never exceeds $I_1$.
Stopping gives $EA\le2I_1$ by monotone convergence (the continuous
density does not hit zero under the conditioned law). The integral
is now square integrable and the terminal log is $I_1$ almost
surely there. Taking expectations and then squaring
$A=2I_1-2\int h\,dB$ proves both assertions.

Drive $Y$ by $B$ with volatility $\sigma_2(s,Y)$ and drift
$b_1(s,X)+\sigma_1(s,X)h_s$. Thus the difference has zero drift.
The maximal inequality and Gronwall give
$E\sup|X-Y|^2\le C u\epsilon^2$. The control for the second
diffusion is
$$
 k=(b_1(s,X)-b_2(s,Y)+\sigma_1(s,X)h_s)/\sigma_2(s,Y).
$$
Expanding the square, using boundedness and Lipschitz continuity,
$k^2\le h^2+C(\epsilon+|X-Y|)(1+h^2)$
(with differences capped at a fixed constant if needed).
Cauchy-Schwarz and the second energy moment therefore give
$\tfrac12 E\int k^2\le I_1+C\epsilon(1+I_1)$.

For precision, stop the control at energy $n$, continuing the second
diffusion uncontrolled thereafter. Girsanov with integrand $-k$
up to that stop gives the original second law for the stopped-control
process under the changed measure. Relative entropy of the conditioned
space law against this new measure is half the expected stopped
energy. Applying the binary entropy inequality to the event that
the stopped-control process reaches terminal displacement $r-1$
gives $p_n I_2(r-1)\le\tfrac12 E\int k^2+\log 2$.
As $n$ increases the event probability $p_n$ tends to at least
$1-Cu\epsilon^2$ by the difference estimate. Use the Gaussian
lower tail bound $I_1\le C r^2/u$ to obtain (1).
The same argument interchanges the two laws.

## 2. A coarse spatial decrease for the true transition

Start at $l-D$, where $D=c_0 l$ with $c_0$ small fixed. Extend
the true target by interpolating to $a_l$ with a spatial cutoff
equal to one on $[l-AD,l+AD]$ and zero outside $[l/2,2l]$.
Here $A$ is a large fixed constant and $c_0$ is chosen afterwards.
This modified target is globally within $\epsilon_l$ of $a_l$
and has uniform coefficient bounds. Write $I$ for its displacement
cost and $I_*$ for the periodic cost, using the same starting point.

For $r$ comparable to $D$, the unrestricted version of the
[period order argument](PERIODIC_EXTERIOR_TARGET.md) gives
$$
 I_*(r)-I_*(r-P_l)\ge c P_l D/u .
$$
Indeed translation by a period and the two-path determinant
inequality give monotonicity of the cost increment. Summing back
to a nonpositive displacement uses at most $1+r/P_l$ steps and
the Gaussian bounds, with constants independent of the period.
Take $w=K(1+P_l+l\epsilon_l)$ for a large fixed $K$. For
$r=D-1$ and sufficiently large $l$, applying (1) both ways gives
$$
 I(r)-I(r-w)\ge I_*(r-1)-I_*(r-w+1)
                  -C(1+\epsilon_l D^2/u)\ge c' wD/u .
$$
The intervening interval contains at least $(w-2)/P_l-1$ complete
periods. Increasing $K$ absorbs the errors. This holds for every
remaining duration $u$ within the small-time interval.

## 3. From coarse decrease to the original density

For a modified transition of total duration $u$, split off
$\tau=K'wu/D$ at the end. This is less than $u/2$ for large $l$.
At the split, paths already above displacement $r=D-1$ contribute
at most $S_{u-\tau}(r)$ to the terminal tail at $D$.
From $[r-w,r]$ the Gaussian lower probability of reaching $D$ is
at least $c\exp(-C w^2/\tau)$, by integrating over a unit interval.
The coarse decrease at duration $u-\tau$ shows this second
contribution dominates the first for sufficiently large fixed $K'$.
As in periodic exterior comparison, paths below $r$ must hit $r$
in the last interval. The fixed-distance bound of
[linear excess](LINEAR_EXCESS.md) gives a tail at most $C\tau$
times the terminal density from these paths. Thus the whole modified
tail is at most $Cwu/D$ times its density.

Remove the modification as in [local target patches](LOCAL_TARGET_PATCHES.md).
The probability error is at most $C\exp(-c(A-1)^2 D^2/u)$ and the
density error at most $C u^{-1/2}\exp(-c A^2 D^2/u)$, by stopping
at patch exit. Choose $A$ so these exponents beat the Gaussian
lower density cost at distance $D$. The modified coefficient bounds
can be fixed independently of $A$ by taking $Ac_0<1/4$.
Consequently the same estimate holds for the original transition.
Mix over the first hit of $l-D$ to get, for each $\delta>0$,
$$
 Q_t(l)\le C_\delta t l^{-1+\delta}q_t(l)
$$
at large thresholds. On bounded ranges away from zero use linear
excess. Section 3 of local target patches now applies with
$d_L=L^{1-\delta}$ on dyadic shells and $3M\delta<1$ for each
fixed polynomial window exponent $M$. This gives the required
variance condition and hence conditional uniqueness.

The approximation property is not automatic under (H). The scalar
comparison does not remove any of the joint score, regularity or
transport inputs. This analytical proof has not been checked in Lean.

[Terminal control length](SCALAR_SUFFIX_CONTROL.md) gives a power improvement under (H) alone.

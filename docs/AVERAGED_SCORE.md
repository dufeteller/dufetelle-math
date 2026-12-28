# Replacing the uniform conditional score test by a price integral

## Statement

Keep the bounded elliptic joint setting, (H), finite matched levels,
positive-strip hypotheses, mixed trace and scaled competitor
$L^{3/2}$ input of [finite score moments](FINITE_SCORE_TRACE.md).
Delete its uniform conditional score assumption. Keep separately
the consequence $|n_x|\le C/\sqrt t$ for the reference conditional
mean at small times. Use the existing positive-strip comparison
away from zero. Write $q$ for the common price density and $P,R$
for the competitor and reference conditional densities. Put
$$
 K(t,x)^2=1+\int(P+R)|\nabla_{x,y}\log R|^2\,dy,\qquad
 Z=t K^2,\qquad \Lambda(v)=v\log^{1+\delta}(e+v).
$$
For some $\delta,\lambda>0$ assume that
$$
 B(t)=\log\int q(t,x)\exp(\lambda\Lambda(Z(t,x)))\,dx
 \quad\text{has bounded dyadic averages near zero.} \tag{1}
$$
Then the one-time and trajectory laws agree. This imposes no
time-uniform spatial supremum on $Z$. For example, with the
separate mean gradient condition, any bound
$Z\le C(1+|x-x_0|/\sqrt t)^{2-\epsilon}$ for $0<\epsilon<2$
suffices by the Gaussian price tail. The previous uniform
criterion implies both new hypotheses. The test is still on
a pair of solutions and is not proved here from (H), (L), (C).

## 1. Quantitative version of the finite moment argument

On the scaled slab of finite score moments use $r_s,p_s$ for
the two joint densities with $r_s$ the reference, and $d(z)$
for distance to the finite set of scaled initial sites. We claim
for every $m\ge2$ that
$$
 \|\nabla\log r_s\|_{L^m((p_s+r_s)\,dz\,d\theta)}
 \le \exp(C\log^2(e+m)) ,\qquad 1\le\theta\le2 . \tag{2}
$$
Only the scaled reference mean Lipschitz bound is needed for
the uniform Gaussian and local comparison estimates there.
We detail the order dependence since finiteness of all moments
alone would not imply (2).

In the cylinder iteration of that note take $D=1+d(z)$ and
$N=\lceil C_1\log(e+D)\rceil$ so that
$(1-\eta)^N D^2\le1$. The sum of the logarithmic constants
is bounded by a geometric series independently of $N$.
This gives a two-sided comparison with constant independent
of the shell on cylinders of radius
$\exp(-C_2\log^2(e+D))$. For the reverse comparison use the
same iteration at the neighboring center with distance at most
$D+1$, decreasing the radius by increasing $C_2$. This uses
no high-order gradient estimates.

At order $p\ge4$ the interior gradient estimate of finite score
moments may be taken with constant $Cp$ on cylinders of radius
at most $c/p$. Indeed the frozen second derivative operator
and its adjoint have uniform weak type $(1,1)$ by the parabolic
kernel bounds and the $L^2$ estimate given there. Interpolation
between weak $(1,1)$ and strong $(2,2)$ on the adjoint costs
at most $C/(p'-1)\le Cp$ for $p'=p/(p-1)\le4/3$, by splitting
the distribution integral at each level. Duality gives the
claim for the operator. The first derivative kernel on a bounded
time interval has bounded $L^1$ norm. Thus in the nested cutoff
proof only the frozen principal error requires absorption,
with coefficient $C p h$ at radius $h$. Choose this below
$1/8$, so the geometric sum with squared cutoff costs remains
bounded independently of $p$.

In shell $j\le d<j+1$ take
$h=c p^{-1}\exp(-C_3\log^2(e+j))$. At most
$C(1+j)^2 h^{-4}$ cylinders cover the scaled time and space
shell. Dividing the gradient bound by the local lower bound
and summing gives the unweighted space-time estimate
$$
 \|\nabla\log r_s\|_{L^p(\text{shell }j)}
 \le Cp h^{-1}(1+j)^{2/p}.
$$
Apply this with $p=6m$. As in finite score moments, extract
the square root of the shell mass by Cauchy-Schwarz, then
use Hölder with the scaled $L^{3/2}$ density bound. The
contribution to the $m$th power of (2) is at most
$$
 C e^{-c j^2}
 [C m^2\exp(C_4\log^2(e+j))(1+j)^{1/(3m)}]^m .
$$
Absorb half of the Gaussian exponent. The supremum of
$C_4\log^2(e+j)-c j^2/(2m)$ is $O(\log^2(e+m))$:
split at $j=m$ and use eventual decrease of
$\log^2(e+j)/j^2$ on the remainder for large $m$.
Summing gives (2).

## 2. A stronger initial rate

Write $K_0$ for the production coefficient of
[signed comparison](SIGNED_MIXED.md), distinct from $K$.
Matched levels and Gaussian displacement give $L^p$ norms
$O(\sqrt p)$ for the centered multiplier divided by $\sqrt t$
in slab probability measure. Centering at the competitor mean
uses Jensen and the common marginal as before. Conditional
Cauchy-Schwarz and (2) at a fixed multiple of the order give
$$
 \left(\frac1s\int_s^{2s}\int q K_0^{2m}\right)^{1/m}
 \le \exp(C\log^2(e+m)).
$$
The entropy trace sequence uses only the Gaussian lower bound,
mixed trace and scaled density power bound, as in finite score
moments. The signed inequality and $\int q H^2\le E$,
$H^2\le2$ for the conditional Hellinger distance, now give
$$
 E(t)^{1/m}\le t\exp(C\log^2(e+m))
$$
by integrating from that sequence and summing dyadic slabs.
For $L_t=\log(1/t)$ take the integer part of
$\exp(c_0\sqrt{L_t})$ as $m$, with $c_0$ sufficiently small.
Thus whenever $E(t)>0$, $y=1+\log(1/E)$ satisfies
$$
 \log y(t)\ge c_1\sqrt{L_t}
$$
for all small times. This bound does not require exponential
integrability of the joint score.

## 3. Backward comparison with an averaged score

The proof of [the full target form](FULL_TARGET_FORM.md)
and its marginal cancellation step use the conditional score
estimate section by section. Keeping $K$ inside the price
integral, the cost is $C\int q H^2 K^2$ instead of
$C\sup_x K^2 E$. Indeed the normalized score bounds cost
$K(t,x)H$, the mean-ratio derivative costs
$C(\mathcal D+K(t,x)H)$, and the derivative of the square
root of the ratio entropy has the same bound. All applications
of Young are pointwise before spatial integration. The remaining
scalar error, divided by $E$, is at most
$C/t+Cb(t)(1+(ty)^{1/4})$, with $b$ integrable and uniformly
bounded in $L^4$ on the small slabs.

For $0<E<1$ put $d\mu=q H^2 dx/E$, a subprobability.
Add missing mass at a dummy point with $Z=0$. Jensen gives
$$
 \lambda\Lambda\left(\int Z\,d\mu\right)
 \le \log\left(1+2e^{B(t)}/E\right)\le C+y+B(t).
$$
The function $\Lambda$ is convex. Its inverse is bounded by
$C v/\log^{1+\delta}(e+v)$ for $v\ge1$, as seen by substitution.
Splitting according as $B\le y$ or $B>y$ gives
$$
 -y'\le\frac{C}{t}\left(1+B+
 \frac{y}{\log^{1+\delta}(e+y)}\right)
 +Cb(t)(1+(ty)^{1/4}).
$$
If entropy is positive somewhere, positive-strip propagation
makes it positive at earlier dates. The initial bound gives
$y\ge1$ throughout a small interval. Multiply the last inequality
by $(2+\delta)\log^{1+\delta}(e+y)/(e+y)$.
This factor is bounded and its product with $y^{1/4}$ is bounded.
Integration backwards therefore yields
$$
 \log^{2+\delta}(e+y(t))\le C(1+L_t)
$$
by dyadic summation of $B$ and integrability of $b$. This is
incompatible with the lower bound on $\log y$ since $\delta>0$.
The same positive-strip and continuity argument identifies
the original trajectory laws.

The borderline $\delta=0$ does not give a contradiction by
this rate comparison. The scaled mean gradient and averaged
score assumptions remain additional. This note is analytical,
not a Lean verification.

[Local reference regularity](LOCAL_REFERENCE.md) removes the separate mean derivative test under a time-uniform version of the price integral.

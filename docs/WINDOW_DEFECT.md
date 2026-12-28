# A single calibration defect on finite logarithmic windows

## Statement

For the ancient frozen problem of [scalar dilation rigidity](SCALAR_DILATION.md)
assume only $0<a\le V\le b<\infty$ with fixed Borel $V$.
Write $P(\tau,z)$ here for the original kernel at
$(s,x)=(-e^{2\tau},e^\tau z)$ and $H=VP/M$, $M=\int VdP$.
An overbar denotes the normalized average in $\tau$ on an interval
$I$, at fixed $z$. Fix any integrable probability density $w$
positive a.e. on the line, for instance $e^{-|z|}/2$. Define
$$
 D(I)=\int w(z)\left[\int V^{-1}d\bar H-
          \int V^{-1}d\left(\frac{V\bar P}{\int Vd\bar P}\right)\right] dz .
$$
There exist a finite $L>0$ and $\delta>0$ depending only on $a,b,w$
such that every nonconstant ancient solution satisfies
$$
 D([t,t+L])\ge\delta\quad\text{for all sufficiently large }t .
$$
The starting threshold may depend on the solution. In particular
if $D(I_j)\to0$ for **any** sequence of intervals in $[0,\infty)$
of lengths tending to infinity, the full kernel is constant.
There is no similarity assumption on the averages. These conclusions
also hold with an appropriate change of constants for the averaged
squared fluctuations of $M$.

## Exact defect

At fixed $z$, let $m=\overline M$. Subtract the tangent line to the
reciprocal at $m$. The integrand before multiplication by $w$ is
$$
 \overline{1/M}-1/m
 =\overline{(M-m)^2/(m^2 M)} .
$$
Thus the integrated conditional variance lies between $a^3D(I)$
and $b^3D(I)$. No cancellation between spatial points is possible.
Even the full flux error obeys
$$
 \int w\,\|\bar H-V\bar P/m\|_{\rm TV}\,dz
 \le \sqrt{bD(I)}
$$
in the full variation norm. Indeed $V\bar P/m=\overline{(M/m)H}$
and Cauchy-Schwarz uses $\overline M=m$.
For disjoint subintervals $I_k\subset I$, convexity of the reciprocal
gives
$$
 |I|D(I)\ge\sum_k |I_k|D(I_k)
$$
by including the remainder in the partition. All statements use
only ordinary Lebesgue averages and hence do not require values on
a prescribed single time slice.

## Compactness gives a finite window

Use the excess threshold $\epsilon$ of [the one-scale theorem](FROZEN_EXCESS.md)
and the compact family of ancient **level** solutions
$$
 \mathcal K=\{Q:e_Q(R)\ge\epsilon\text{ for every }R\ge1\}.
$$
Every sufficiently large dilation of a nonconstant solution belongs
to this family. Indeed otherwise there are arbitrarily large scales
of excess below the threshold and the excess iteration forces
constancy. Compactness follows from the strong local CDF proof and
closedness of each excess constraint by removing a thin top strip.
The family is invariant under further expansion. If empty there is
nothing to prove.

For each positive integer $n$, $D([0,n])$ is continuous on
$\mathcal K$. The mean is a continuous linear observable of the CDF
up to a constant, so strong convergence gives local $L^2$ convergence
in $(\tau,z)$ on the window by a smooth coordinate change. The two
reciprocals are Lipschitz on $[a,b]$. Truncation of $w$ in amplitude
and space is uniform by boundedness of the integrands.

If every minimum were zero, the nested nonempty closed sets
$\{D([0,n])=0\}$ would have a common point. Nestedness follows
from the partition inequality. At that point $M(\tau,z)=m(z)$
a.e. for $\tau\ge0$ by the variance identity and consistency on
overlapping intervals. In original variables this means
$M(s,x)=m(x/\sqrt{-s})$ for $s<-1$. Consequently on every compact
subset of the open past half-plane, all sufficiently large dilations
of the mean are exactly this same similarity profile a.e.
The scalar dilation theorem forces constancy, contradicting
$e_Q(1)\ge\epsilon$. Hence some finite $L=n$ has strictly positive
minimum $\delta$. Dilation by $e^t$ now proves the claimed bound.

For long intervals contained in the nonnegative ray, remove the
bounded initial portion preceding the starting threshold and at most
one final piece of length $L$. Partition the remainder into full
windows. The partition inequality gives $\liminf_j D(I_j)\ge\delta$
for every nonconstant solution.

## Consequences for limit arguments

If averaged kernels and averaged fluxes converge against the spatial
weight to a calibrated pair, one must still justify passing the
reciprocal of the averaged mean to the limit. In fact weak convergence
of the averaged means suffices in the following precise sense.
Suppose along long intervals $\overline M_j$ converges weakly in
$L^2(w dz)$ to $m_\infty$ and
$\int w\,\overline{1/M}_j dz\to\int w/m_\infty\,dz$.
The supporting line inequality at $m_\infty(z)$ gives
$\liminf\int w/\overline M_j\ge\int w/m_\infty$.
Since $D(I_j)\ge0$, it must vanish. Thus this weak closure condition
also forces rigidity.

Conversely every nonconstant solution would have to violate calibration
of its logarithmically averaged flux even on this single inverse-level
observable by a uniform asymptotic gap. The equation for the inverse
moment, $\partial_s\int V^{-1}dP=\partial_{xx}(1/M)$, is linear in
the flux observable. Averaging this equation alone does not identify
$\overline{1/M}$ with $1/\overline M$. Proving this closure or ruling
out a persistent gap remains open here. The result is restricted to
the frozen equation, not path uniqueness under HLC.

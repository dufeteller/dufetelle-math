# A conservation identity on levels of the price excess

In [integrated shell comparison](INTEGRATED_SHELL_CLOCK.md) retain
all hypotheses except for the required width of a high variance peak.
With the additional ordinary uniform $W_1$ Lipschitz bound in price on the reference factor laws, it suffices to have width
$$
 w_L=c_d L^{3/4}/(1+\log L)^p
$$
on the enlarged shell for $L\ge1$. With just the original Lipschitz bound on the reference mean of $F$, replace $3/4$ by $7/8$. The same conclusions for one-time
laws and trajectory laws follow. In particular the target retains
(H) and the spatial ordering profile $F$ need only be Lipschitz.
This is a sufficient peak condition, not a consequence of calibration.

## 1. Cancellation in the two derivatives of the excess

Fix one outward ray, write $l$ for displacement, $C$ for the scalar
linear excess, $Q=-C_l$, $P=aq/2$ and set
$$
 g=Q/C,\qquad k=P/C,\qquad b=C_t/C .
$$
Here subscripts on $C$ denote derivatives. Since $g=-(\log C)_l$,
$g_t+b_l=0$. On $[s,2s]$ and $[L/4,4L]$, $L\ge1$, the uniform
[linear excess bound](LINEAR_EXCESS.md) gives
$g\ge c/s$ and $b=k+O(g)=k(1+O(s))$.

Mollify $F$ spatially at a scale $h$ specified below to $G$, fixed on the slab.
Write $N$ for the normalized excess mean of $G$ under the reference,
$A=R[G]$ at the threshold and $B$ for the mean of $G$ conditional
on exceeding the threshold. In particular
$$
 N_l=g(N-B),\qquad
 |B-A|\le C_0(1/g+h).
$$
The second bound follows because the reference mean of $F$ is
Lipschitz and the conditional mean overshoot is exactly $C/Q$.
With $V$ evaluated at the threshold put $n=R[V]$ and
$v=\operatorname{Var}_R V$. The product identity for linear excess
gives
$$
 N_t=k(R[GV]/n)-bN+O(g+1/h).
$$
Therefore
$$
 \partial_t(gN)+\partial_l(bN)
 =g N_t+b N_l
 =g k\left(\operatorname{Cov}_R(G,V)/n+A-B\right)
  +O(g^2+g/h).
$$
The normalized excess mean cancels exactly. This is the derivative
along levels of constant $C$ in divergence form. All identities
are local on positive strips. In particular $C$ and the unnormalized
excess integral have locally bounded first weak derivatives from
the payoff identities and bounded coefficients at fixed $h$.
On compact rectangles $C$ has positive minimum. The distributional
product rule above follows by approximating the locally Lipschitz
$N$ in local $W^{1,1}$ against the locally bounded divergence-free
pair $(g,b)$.

By the monotone Lipschitz representation,
$\operatorname{Cov}_R(G,V)\ge c v-C_0 h\sqrt v\ge c'v-C_1h^2$.
Under the stronger $W_1$ assumption $R[G]$ itself
is uniformly Lipschitz since $G$ is, so $|B-A|\le C/g$ with no
mollification error. Consequently in both cases
$$
 c' g k v\le \partial_t(gN)+\partial_l(bN)
  +C_2(k+g^2+g/h+h^j g k),
 \tag{1}
$$
where $j=2$ with the transport bound and $j=1$ otherwise.

## 2. Integrating the flux

Below constants are uniform in the shell. On $[L/4,4L]$ we have
$$
 \int g\,dl\le C L^2/s,\quad
 \int_s^{2s}\int k\,dl\,dt\le C L^3/s,\quad
 g\le C L^2/s .
$$
The first two estimates follow by integrating the derivatives of
$\log C$ and using the Gaussian lower bound for $C$ and boundedness
above. For the third use [upper hazard](SCALAR_UPPER_HAZARD.md):
on this shell and up to one unit farther $q/Q\le C L^2/s$.
Integrating the tail over the next $s/L^2$ gives
$C(t,l)\ge c(s/L^2)Q(t,l)$.

Test (1) with a spatial cutoff $\chi^2$ equal to one on
$[L/2,3L]$, supported in $[L/4,4L]$, with $|\chi'|\le C/L$.
The time endpoints and spatial flux cost at most $CL^2/s$ by
boundedness of $N$ and the estimates above. Also
$\int\chi^2 g^2\le C\int\chi^2 k+C/L$ at each time by
$q/C=g^2-g_l$ and Young's inequality. It follows that
$$
 \int_s^{2s}\int_{L/2}^{3L} g k v\,dl\,dt
 \le C(L^3/s+L^2/h+h^j L^5/s^2).
$$
For $j=2$ take $h=s/L$, giving $C L^3/s$.
For $j=1$ take $h=s/L^{3/2}$, giving $C L^{7/2}/s$.
In particular these two exponents have different spatial hypotheses.

## 3. Lower bound on a peak

For any interval of width $w$ with $w^2/t$ large, the tail
contraction in the linked shell proof gives
$\int_{\rm middle\ half}g\ge c w^2/t$. Use a smooth cutoff
$\psi$ supported on the interval and equal to one on the middle
half with derivative bounded by $C/w$. Since $g$ is positive,
$$
 \int_{\rm interval}g k
 \ge c\int\psi^3(g^3-g g_l)
 \ge c'\int\psi^3g^3-C/w^2
 \ge c'' w^4/t^3.
$$
The middle estimate integrates the derivative of $g^2/2$ and
uses Young's inequality. The last is Hölder on the middle half.

Thus a peak as in the statement consumes at least
$c_d w_L^4/s^3$ of spatial integral of $gkv$ on that date.
In either case division of the corresponding time budget by this
lower bound and by $s$ gives a fraction at most
$C_d s(1+\log L)^{4p}$. Summing up to arbitrary fixed polynomial
price windows, controlling the remaining compact by the earlier
shell proof, and applying [polynomial localization](POLYNOMIAL_PRICE_WINDOWS.md)
gives the assertion.

For instance uniform Lipschitz continuity of the multiplier
distributions in $W_1$ in the coordinate $(1+l)^{1/4}$ gives
the $3/4$ width by the mean value theorem. The factor transport
assumption for that case is separate. Neither width follows
from ordinary Lipschitz continuity alone. The result remains
conditional and analytical, without Lean verification.

[Entropy barrier](ENTROPY_WINDOW_BARRIER.md) treats fixed-width peaks with a quantitative logarithmic production threshold.

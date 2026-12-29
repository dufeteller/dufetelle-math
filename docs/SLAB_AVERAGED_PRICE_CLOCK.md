# Terminal scales in slab average

Use the autonomous hypotheses of [half-power persistence](HALF_POWER_PERSISTENCE.md)
except for its scalar tail assumption. In particular retain (H),
the joint point, bounded ellipticity, strict correlation gap, smooth
bounded autonomous positive multiplier bounded away from zero,
first mean spatial bound $Ct^{-\kappa}$ with $\kappa<1/2$, and
the global score, trace, density and strip comparison inputs.
Use physical time throughout.

For $d_j(t)$ of [the Cesàro price clock](CESARO_PRICE_CLOCK.md)
require only
$$
 \frac1n\sum_{j=0}^{n-1}\fint_s^{2s}d_j(t)\,dt\longrightarrow0
 \quad\text{as }s\downarrow0,\ n\to\infty. \tag{1}
$$
The limit is along arbitrary simultaneous sequences. Then the
one-time and trajectory uniqueness conclusions hold. We do not
claim the corresponding scalar power at every date.

## 1. Only the active shells need a scalar bound

Argue by contradiction as in [path cost entropy](PATH_COST_ENTROPY.md).
On a slab put $L=\sqrt{sY}$ in its notation. The active region is
$aL\le l\le BL$ with fixed positive $a,B$, and $L$ is polynomially
bounded in $1/s$. Bounded $L$ uses the compact part of the existing
argument with the fixed-distance estimate. Consider $L\to\infty$.
There are only a bounded number of comparable shells. Constants
below may depend on their fixed enlargement.

Put $D=s/\sqrt L$ and fix any large constant $K$. Uniformly
for $aL/4\le l\le KL$, the half-power scalar proof uses at most
$n=\lceil\log_2(\sqrt{KL})\rceil+3$ octaves. By (1) and Markov
we may discard a vanishing slab fraction to have
$\sum_{j<n}d_j(t)=o(n)$ uniformly on retained dates. This implies
$\sum_{j<n}\sqrt{d_j(t)}=o(\log L)$ by Cauchy-Schwarz.

The same bound holds simultaneously at all dates $t'$ within
$C_0 D^2$ of each retained date for any fixed $C_0$. In fact the
two averaging intervals at index $j$ have symmetric difference
at most $2|t'-t|$ and comparable lengths, so boundedness gives
$$
 \sum_{j<n}|d_j(t')-d_j(t)|
 \le C |t'-t| 2^n/s=O_K(s/\sqrt L).
$$
This uses no time continuity of the coefficients. The scalar
Cesàro proof with $\alpha=1/2$ now applies uniformly at these
dates and displacements: its only use of the uniform assumption
was that the summed square roots be $o(\log l)$. Thus $Q\le C Dq$
there, with $q,Q$ density and tail.

On the smaller enlarged active region this gives $C_{\rm ex}\le
C D Q$ and $U=J_{\rm ex}/C_{\rm ex}\le C D$ for the linear and
half squared excesses. For precision, choose an intermediate
multiple $K_1 L$ well beyond the active region, then $K L$ well
beyond $K_1 L$. Integrate $Q$ out to $KL$ using $q/Q\ge c/D$.
The Gaussian remainder is negligible compared to $D Q$ up to
$K_1L$ by the scalar lower bound there. Then integrate the linear
excess to $K_1L$, using the Gaussian remainder beyond it and
the lower bound on the smaller region. All choices are fixed
before applying (1).

## 2. Why bad dates do not spoil the budget

In the short transfer and backward cutoff of half-power persistence
the time intervals surrounding a selected peak have length at most
a constant times $D^2$. The preceding scalar estimates therefore
hold throughout those intervals. The additional good-date log
increment tests at the starting and shifted dates discard a
vanishing fraction exactly as there.

The staircase used to count disjoint intervals may spend most of
the slab between selected peaks. We check the estimate across
these gaps explicitly. Write $C_{\rm ex}=C$, $b=C_t/C$,
$g=Q/C$, $k=aq/(2C)$. Even at discarded dates the fixed-distance
estimate gives $b\ge k/2$ for small times, $U\le C_1s$, and
ordered scalar transitions give $g^2\le C_2k$. On the staircase
there is total jump length $O(L)$ and $O(1+L/D)$ resets, all
at selected starting or shifted dates. At the resets the sharper
$U\le C_3D$ and the scalar log increment estimate hold. Therefore
the log excess telescoping of [BV paths](VARIANCE_BV_PATHS.md)
still gives $\int k\le C_4L^2/s$ and $\int g\le C_5L$.

Use $U_t=(J_{\rm ex})_t/C-bU$ on each stationary piece. Endpoint
cost is $O(s)$ and reset cost $O(D(1+L/D))$, so
$\int kU\le C_6 L$. For the excess multiplier mean $N$,
$|N-n|\le C_7s^{-\kappa}U$ at every date. Its reset errors cost
$O(s^{-\kappa}L)$ by the same sharp bound at resets and the
spatial Lipschitz estimate. Integrating
$N_t=k(v/n+n-N)+O(1+g)$ proves $\int kv\le C_8s^{-\kappa}L$.
In particular one must keep $U$ inside the integral across the
gaps rather than bound it by $D$ there.

Both packing classes of half-power persistence consequently have
the original $O(s^{1-\kappa})$ fraction on retained dates. The
discarded fraction is added once, uniformly over controlled paths.
The value-function smoothing and slab contradiction are unchanged.
The fixed-coefficient strip argument upgrades one-time equality
to trajectory equality.

## 3. A class with arbitrary measurable patterns within each octave

A sufficient condition for (1) is
$$
 \lim_{\epsilon\downarrow0}\limsup_{s\downarrow0}
 \sup_{0\le h\le\epsilon s}
 s^{-1}\int_s^{2s}\|a(t-h,\cdot)-a(t,\cdot)\|_\infty\,dt=0.
$$
Indeed $d_j(t)$ is bounded by twice the average distance to the
current profile on the same interval. Enlarge the lag integration
to $2s2^{-j}$ and use Fubini. All sufficiently large indices then
have arbitrarily small slab averages, while finitely many small
indices have bounded cost.

For example let $a(t,x)=A(\{\log_2 t\},x)$ for $t>0$, where
$A$ is periodic in the first argument, measurable there, uniformly
bounded and elliptic, with a uniform spatial Lipschitz bound.
Assume the map to spatial profiles is strongly measurable in
supremum norm, as for switching among finitely many profiles
according to any measurable set of phases. After rescaling by a
dyadic factor the translation test reduces to translation continuity
in Bochner $L^1$ on a fixed compact positive time interval:
choose $2^k s\in[1,2)$, so the rescaled integration domain lies
in $[1,4]$ and the rescaled lag is at most $2\epsilon$.
There is no finite switch-count hypothesis.

For a strict distinction take two different profiles and alternate
them on the intervals of backward distances
$(2^{-j-1},2^{-j}]$ to time 1 for $j\ge1$, extending from
$[1/2,1)$ by dyadic scaling. At terminal dates $2^{-k}$ each
sufficiently short dyadic suffix contains both profiles in fixed
positive proportions. The uniform Cesàro condition fails there,
but (1) holds. This verifies the scalar input only. Arbitrary (H)
does not require a repeated pattern or uniform translation estimates
on shrinking slabs. No Lean verification is claimed.

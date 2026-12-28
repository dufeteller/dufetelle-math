# Trading moments for a moving level cutoff

The [cumulative tail proof](TAIL_CDF.md) can be run with a smaller
upper moment. All laws below are conditional sections of the ancient
frozen equation. The cut between low and high levels is normalized to
one, independently of time and price.

The [signed logarithmic test](SIGNED_TAIL.md) uses cancellation in the normalization term and gives a moving-mean example.

## Statement

Take $\lambda>2$, $q\ge0$, $p>7/4+q/2$ and set
$$
 c=1-2/\lambda,\qquad
 A=(\lambda-3/2)^{-1}+(q+1/2)^{-1}.
$$
Suppose uniformly almost everywhere
$$
 E_P[V^{-(\lambda-1)/2}+V^p]\le K,\qquad
 A\left(c^{-1}\int_0^1 v^{-\lambda-1}G(v)^2\,dv+
 \int_1^\infty v^{q-1}(1-G(v))^2\,dv\right)\le t^2<1
$$
where $G$ is the CDF of the level under the tilted law $VP/M$ and
$0\le t<1$. Then the full ancient kernel is constant.
For $(\lambda,q)=(3,2)$ this keeps exactly the previous tail test
and reduces the required third moment to any order above $11/4$.
For $(3,0)$ it uses any order above $7/4$ with the different tail
threshold $3/8$ and high weight $1/v$. No uniform domination of
conditional densities is assumed. The second inequality remains a
separate hypothesis.

## Weighted estimates

First take $q>0$. Decrease $p$ if needed so that $p<2+q/2$.
Put $\beta=2p-2$, so $q+3/2<\beta<q+2$. Both means and inverse
means are bounded by the assumptions and Jensen. Use the same
differences $d,e$, primitives $J,U$, integrals $l,u$ and mean term
$S=l+u$ as in the previous proof. Take $w=v^{-\lambda}$ below one
and $w=v^q$ above. Set
$$
 X=\int_0^1 v^{1-\lambda}d^2,\quad Z_j=\int_1^\infty v^{1+j}d^2,
 \quad E=cX+Z_q,\qquad Q=E+(l^2+u^2)/2.
$$
The lower primitive satisfies
$2\int_0^1 v^{-\lambda}d(v)J(v)\,dv=l^2+\lambda Y$
with $Y=\int_0^1 v^{-\lambda-1}J^2$.
Cauchy-Schwarz and Young bound the same left side by
$2X/\lambda+\lambda Y/2$, giving the reserve $cX+l^2/2$
after subtraction and $Y\le4X/\lambda^2$.
For $j=q,\beta$ one has
$$
 2\int_1^\infty v^j d(v)U(v)\,dv=u^2+j\int_1^\infty v^{j-1}U^2,
 \qquad \int_1^\infty v^{j-1}U^2\le4Z_j/j^2 .
$$
All endpoint terms vanish by the stated moments. In particular
$U(v)=o(v^{1-p})$ at infinity by dominated convergence on the excess
above $v$, and $J(v)=O(v^{1+(\lambda-1)/2})$ at zero. Finiteness of
$Z_\beta$ and of $\int_1^\infty v^{\beta-1}(1-G)^2$ follows by
the Minkowski estimate in the previous proof with exponents $p,p-1$.
For the primitive integral at the borderline one may first apply
Minkowski to $U$ using
$|U(v)|\le\sum_i E_{P_i}[V1_{V>v}]$.

Since $X\ge\lambda l^2$ and $Z_q\ge q u^2$, we have $S^2\le A Q$.
The signed correction $ST$ has $T^2\le E t^2/A$ by the new tail
test. Thus $M_1\int w d e\ge(1-t)Q$. The flux identities also give
$$
 \int (w/v)e^2\le C E,\quad
 \int_1^\infty v^\beta d e\ge c_1 Z_\beta-C E,\quad
 \int_1^\infty v^{\beta-1} e^2\le C(Z_\beta+E).
$$
Indeed use the primitive bounds, $S^2\le C E$ and absorb the mixed
upper term $C |S|\sqrt{Z_\beta}$.

Apply the two spatial primitive tests in the previous proof with
weights $w$ and $v^\beta 1_{v>1}$. Their time and spatial cutoff
costs are finite since the centered CDF $f$ satisfies
$\int_0^1 v^{-\lambda} f^2+\int_1^\infty v^{1+\beta} f^2\le C$
by Minkowski with orders $(\lambda-1)/2$ and $p$. As before the
integral of $E+Z_\beta$ on $Q_R$ is at most $C h^2 R$ for spatial
increment $h$. Consequently the centered tilted CDF $g$ satisfies
$$
 \iint_{Q_R}\left(\int_0^1 v^{-\lambda-1}|g_z|^2+
 \int_1^\infty v^{\beta-1}|g_z|^2\right)\le CR.
$$

## Truncate only the time test

Fix a time step $\tau>0$. Let $D,B$ be backward difference quotients
of $f,g$ and $J_\tau$ the backward average of $g$. Then
$D=(J_\tau)_{zz}$ and $B=(J_\tau)_s$. Write $E_\tau$ for $E$ with
$d$ replaced by $D$. For $N>1$,
$$
 c_2 E_\tau\le\int_0^N w D B+C_\tau N^{q+2-2p}.
$$
Indeed apply coercivity on the full half-line first, and use
$|D|\le C_\tau v^{-p}$ and $|B|\le C_\tau v^{1-p}$ for the missing
integral. There is no artificial boundary term in the level variable.

Test the averaged equation with $\chi^2 w B1_{v<N}$ as in the previous
proof. For the cross term use $\int(w/v) B^2\le C E_\tau$ and absorb.
With $R^2>\tau$ and the usual cutoff on $Q_{2R}$ this gives
$$
 \iint_{Q_R} E_\tau
 \le C R^{-2}\iint_{Q_{2R}}\int_0^N w(1+v)|(J_\tau)_z|^2
       +C_\tau R^3 N^{q+2-2p}
 \le C R^{-1}N^{q+2-\beta}+C_\tau R^3 N^{q+2-2p}.
$$
The last step uses Jensen, the spatial estimate on $Q_{3R}$ and
$v^{q+1}\le N^{q+2-\beta}v^{\beta-1}$ above one. Take $N=R^2$.
Both terms scale as $R^{7+2q-4p}$, which tends to zero. This forces
time constancy, and the recovery of the factor law is unchanged.

Finally if $q=0$, increase it slightly. The upper integral converges
uniformly to that at zero by $1-G(v)\le C v^{1-p}$ and dominated
convergence applied to $(v^q-1)v^{-1}C^2 v^{2-2p}$.
The strict uniform gap and strict moment inequality persist for some
positive $q$, so the preceding proof applies.

The additional TailCDF lemmas cover scalar estimates and the exponent
balance. The weak PDE argument is analytic. The assumptions are on
frozen limits, with no deduction from HLC or resolution of the initial
price singularity.

# Ancient rigidity for unbounded levels under a reference condition

Consider the [frozen equation](BLOW_UP.md) $P_s=H_{zz}$,
$H=VP/M$, $M=\int V\,dP$ on the whole price line and an ancient
time interval. Here $V$ is a fixed Borel function on the factor line.
The following result needs no pointwise upper bound or positive
pointwise lower bound on $V$. It replaces those by assumptions on
the family of conditional laws. It does not derive these from HLC.

An alternative [cumulative tail criterion](TAIL_CDF.md) works without a common dominating density.

## Statement

Let $R$ be a fixed probability with $0<V<\infty$ almost surely,
$\int(V^2+1/V)\,dR<\infty$, $m=E_R V$ and
$\sigma^2=E_R(V-m)^2$. Assume a jointly measurable density
$p=dP/dR$ and constants $K<\infty$, $\gamma>0$ such that almost
everywhere in time and price
$$
 \|(1+V)p\|_2\le K,\qquad
 \sigma\|p-1\|_2+\gamma\le M+m .
$$
All factor norms and pairings use $R$. Then the entire probability
kernel is constant almost everywhere. In particular these assumptions
allow unbounded levels. For instance for any such $R$ a sufficiently
small uniform $L^2$ neighborhood of one satisfies the second condition,
since $|M-m|\le\sigma\|p-1\|_2$. The first bound is separate.
By Cauchy-Schwarz $1\le M\int p/V\,dR$ when finite, but no such
inverse moment on $P$ is needed. Instead choose $c>0$ so small that
$K\sqrt{R(V<c)}\le1/2$. Then $c/2\le M\le K$.

## A sufficient domination criterion

If $p\le B$ uniformly and $\sigma\sqrt{B-1}\le m$, both conditions
follow with a strict positive margin from the lower bound on $M$,
since $\int(p-1)^2\le B-1$. For example, take $V(y)=y$ and $R$ a
gamma distribution of shape $\nu>1$ and rate $\lambda>0$.
Its mean is $\nu/\lambda$, standard deviation $\sqrt\nu/\lambda$,
and inverse moment $\lambda/(\nu-1)$ by the gamma integral.
The criterion permits $p\le1+\nu$. For a Gaussian reference on the
real line and $V(y)=e^y$ the corresponding cap is
$1+1/(e^{s^2}-1)$ for Gaussian variance $s^2>0$, by completing
the square. These examples describe sufficient bounds on the frozen
conditional densities. Neither bound follows from a marginal law
for the factor alone.

## A signed secant estimate

Write $W=V/(V+\eta)$ for a fixed sufficiently small $\eta>0$.
Compare two sections $p,q$ with means $M_p,M_q$ and tilted density
difference $e=Vp/M_p-Vq/M_q$. Put $d=p-q$ and
$$
 a=(V-m)/\sqrt W,\quad b=\sqrt W q-1/\sqrt W,\quad D=\sqrt W d .
$$
The identities $\langle a,D\rangle=M_p-M_q$ and
$\langle D,b\rangle=\int W\cdot d\cdot q\,dR$ use equal probability mass.
There is a small adjustment to the covariance,
$$
 \langle a,b\rangle=M_q-m-\eta E_R[(V-m)/V].
$$
Accordingly use $m_\eta=m+\eta E_R[(V-m)/V]$ in the scalar gap.
Indeed
$$
 \|a\|^2=\sigma^2+\eta E_R[(V-m)^2/V],\qquad
 \|b\|^2\le\|q-1\|^2+\eta E_R[1/V].
$$
Thus uniformly $\|a\|\|b\|+\gamma/2\le M_q+m_\eta$ for small
$\eta$. Reflection in the line of $D$ gives
$$
 2\langle a,D\rangle\langle D,b\rangle
 \le(\|a\|\|b\|+\langle a,b\rangle)\|D\|^2 .
$$
The exact pairing is
$$
 M_p M_q\langle d,e/(V+\eta)\rangle
 =M_q\|D\|^2-\langle a,D\rangle\langle D,b\rangle
 \ge \gamma\|D\|^2/4 .
$$
Since $M_p e=Vd-(M_p-M_q)Vq/M_q$ and
$|M_p-M_q|\le\|a\|\|D\|$, we also have
$$
 \|\sqrt W e/V\|\le C\|D\|,\qquad
 \|e\|\le C(\|Vd\|+\|D\|),\qquad
 \|Vd\|^2\le 2 M_p\langle Vd,e\rangle+C\|D\|^2.
$$
For the last inequality bound the mixed product by
$C\|Vd\|\|D\|$ and absorb. Equivalently, using the lower and upper
bounds on $M_p$, $\langle Vd,e\rangle\ge c_1\|Vd\|^2-C\|D\|^2$.

## Two spatial tests and a time test

Use the backward cylinders, cutoffs and notation of the
[weak difference argument](LEVEL_METRIC.md), writing $R_0$ for the
radius to distinguish it from the reference law. All equations hold
in factor $L^2$ by the bounds on $p$ and $H$ and testing against
bounded factor functions. Write $h=Vp/M$. For a spatial increment
$\ell>0$ put $U=\int_z^{z+\ell}p(s,x)\,dx$, $d=U_z$,
$e=h(s,z+\ell)-h(s,z)$. Then $U_s=e_z$.
For a nonnegative bounded multiplication weight $w$ the energy test
against $\chi^2 wU$ gives
$$
 \iint\chi^2\langle wd,e\rangle
 \le \iint |\chi\chi_s|\langle wU,U\rangle+
 2\iint|\chi\chi_z|\,|\langle wU,e\rangle|.
$$
Space-time mollification justifies the identity before dropping the
nonnegative top term. First use $w=1/(V+\eta)$.
The last inner product is bounded by
$\|\sqrt W U\|\|\sqrt W e/V\|\le C\ell\|D\|$.
The time cost is bounded by $C\ell^2$ before cutoff differentiation.
Absorption yields $\iint_{Q_{R_0}}\|D\|^2\le C\ell^2 R_0$.

Next use $w=V$ by truncation. All terms converge by domination since
$\|VU\|\le K\ell$, $\|Vd\|\le2K$ and $h$ is uniformly bounded in
factor $L^2$. The last inner product now costs at most
$C\ell(\|Vd\|+\|D\|)$. Apply the second coercivity inequality and
the first spatial estimate on the doubled cylinder. Absorption gives
$$
 \iint_{Q_{R_0}}(\|Vd\|^2+\|e\|^2)\le C\ell^2 R_0,\qquad
 \iint_{Q_{R_0}}\|h_z\|^2\le C R_0 .
$$
The second assertion follows by weak compactness of difference quotients.

Finally let $J$ be the backward time average of $h$ over $\tau>0$,
and $A,B$ the backward time differences divided by $\tau$ of $p,h$.
Then $A=J_{zz}$ and $B=J_s$. Test against $\chi^2 B/(V+\eta)$.
The first pairing controls $\|\sqrt W A\|^2$. The cutoff cross term
uses $\|B/(V+\eta)\|\le\|\sqrt W B/V\|\le C\|\sqrt W A\|$.
The time cutoff involves $\|(V+\eta)^{-1/2}J_z\|^2\le\eta^{-1}\|J_z\|^2$.
For fixed $\tau$, $B_z$ is locally square integrable, justifying
integration by parts exactly as in the bounded argument.
Thus for $R_0^2>\tau$,
$$
 \iint_{Q_{R_0}}\|\sqrt W A\|^2
 \le C R_0^{-2}\iint_{Q_{3R_0}}\|h_z\|^2\le C/R_0 .
$$
Letting the radius grow forces all backward time differences to vanish
since $W>0$ almost surely. Now $h_{zz}=0$ and $h$ is bounded in
factor $L^2$, hence spatially constant. Recover $p$ by normalizing
$h/V$. No estimate uniform in the reference constants is claimed.

## Scope

UnboundedLevel isolates the signed Hilbert product and two algebraic
absorption steps. The measure assumptions, PDE argument and estimates
above are analytical. In particular the existence theory would have
to supply a common reference with a uniform gap on limiting boxes,
and justify rescaling with unbounded coefficients. This gives neither
an initial trace comparison nor a trajectory-law theorem.

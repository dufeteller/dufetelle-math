# Nonmonotone multiplier perturbations at the critical first weight

[Nonlinear factor dynamics](NONLINEAR_FACTOR.md) allow price feedback and level-dependent noise.

## Statement

Keep the assumptions of [the pairwise comparison](SEGMENT_COMPARISON.md)
on the target, initial law, factor, correlation, unconditional moments,
scale and conditional laws of $v=Y/B$. Replace the multiplier, up to
positive time-price scaling, by
$$
 V=B\phi(v),\qquad \phi(v)=v+\int_0^v P(s)ds,\qquad
 \int_0^\infty(1+|\log v|)|P(v)|^2\,dv/v\le\varepsilon^2 .
$$
Here $P=P_{t,x}$ is jointly Borel and uniformly bounded, with no
smallness requirement on its supremum. For sufficiently small uniform
$\varepsilon$ the path laws agree. In particular the inward threshold
remains $\nu_*>1$ for any fixed correlation gap. This is a perturbative
theorem. The shape test is on the factor, not on the reordered multiplier.
For example $P=-2$ on any Borel moving interval of length $\ell$
inside $[1/2,2]$ and zero elsewhere has squared cost at most
$8(1+\log 2)\ell$. The profile decreases on that interval.

Use $z=\log v$, $D=\partial_z$, $A_c$ the past exponential convolution
of [the Euler proof](EULER_BOUNDARY.md), and write $P$ also for
$P(e^z)$. Put $h=\phi(v)/v-1=A_1 P$, $b_*=\sqrt{1+h}-1$.
Then $\|h\|_\infty+\|b_*\|_\infty+\|D b_*\|_2\le C\varepsilon$
by convolution and $Dh=P-h$. In particular the multiplier is positive.
All log estimates below are sectionwise and uniform. Denote the
mixture probability by $\pi$ and keep its weight fixed when changing
the tilt. Subscript $\phi$ on $m,n,b,d,S,G,e_0$ indicates replacement
of the tilt $v$ by $\phi$ throughout the segment proof. Positive
means and effective denominators change by relative $O(\varepsilon)$.

## Price reserve without lower bulk control

Write $Q=d\int W d_0 e_0\,dv$ for the original normalized pairing,
$W=\max(1,v^{-2})$. It controls $S^2,l^2,u^2,\|R_0\|_2^2$
and retains the exact principal square. Below one
$d_0=j'+j$, $j'=R_0$, $|j(z)|\le C\sqrt Q(1+\sqrt{|z|})$.
Above one $R_0=v d_0$. Consequently
$|S_\phi-S|=|\int P d_0\,dv|\le C\varepsilon\sqrt Q$
by Cauchy-Schwarz, with the exponential Jacobian below one.

Set $E=d_\phi e_{0,\phi}-d e_0$. On $z<0$ the exact identity is
$$
 E/v=h R_0-A_1(P R_0)+(S_\phi G_\phi-SG)/v .
$$
Indeed $D d_0=(D+1)R_0$ there. Integrating $vh\,D d_0$
from the left and using $D(vh)=vP$ gives the first two terms.
All identities hold distributionally, including atoms. The first
two terms have $L^2(dz)$ norm at most $C\varepsilon\sqrt Q$.
Their pairing with $j$ costs $C\varepsilon Q$ as well, since
$\|(1+|z|)^{1/2}h\|_2\le C\varepsilon$ by convolution, and
$1+\sqrt{|z|}\le1+\sqrt{|s|}$ for $s\le z<0$ in the past integral.

For the last term let $H=(S_\phi G_\phi-SG)/v$. The relative tilt
estimate on both tails gives
$|H|\le C\varepsilon\sqrt Q\,G/v$. Both $G/v$ and its past
primitive are bounded by $C\pi((0,v])$, whose lower log square
integral is bounded by the signed test. Also $\int_{z<0}G/v\,dz$
is bounded by $1/b$. Thus $\|H\|_2\le C\varepsilon\sqrt Q$ and
$\int j H=l\int H-\int j'(z)\int_{-\infty}^z H$
costs $C\varepsilon Q$ without any uniform log moment.

Above one use
$$
 E=vh d_0+\int_v^\infty P(s)d_0(s)ds
       -S_\phi(1-G_\phi)+S(1-G).
$$
Its log norm is at most $C\varepsilon\sqrt Q$. For the integral
term apply Minkowski to the upper primitive of $P R_0$ with bound
$\int_0^\infty\sqrt z|P R_0|dz$. For the tails use the signed
upper test. Pairing with $R_0$ now gives
$$
 |d_\phi\int W d_0 e_{0,\phi}dv-Q|\le C\varepsilon Q .
$$
The decaying flux bound follows by the same two cases as in the
segment proof. For $d$ bounded below use the displayed norm estimates
with $dv=e^z dz$ below and $dv/v^2=e^{-z}dz$ above. For small $d$
the Tonelli bound changes by a bounded factor since $\phi/v$ and
both mean ratios are comparable to one. The upper CDF bound is unchanged.

## Nonlinear mixed terms and cutoff

Use the notation $D_1^{\rm cost}=D$, $M$, $E_1$, $X$, $D_2$
of [the localized proof](CUTOFF_EULER.md), distinguishing its first
derivative cost from log differentiation. Use $Bd_\phi$ in $X^2$
and $P_0=aq^2 B/d_\phi$. Write $\mathcal Q=\int e^x P_0 Q\,dx$.
The segment identities with the new means still give principal
mixed coefficient at most one after normalization. The reference
mixed measure has coefficient bounded by $C\sqrt Q$ in those units
and is multiplied by $1+b_*$. Its low variation is still uniformly
small, and its upper variation in the first test uses $\int v\,d\pi=b$.

For the first primary mixed term apply the old distributional formula
to $(1+b_*)T_0$. The part differentiating $T_0$ retains the old
bound times $1+C\varepsilon$. The new derivative on $b_*$ costs
$C\varepsilon\sqrt{\mathcal Q}\sqrt{D_1^{\rm cost}+M+E_1}$
by $\|R_*\|_2\le\sqrt Q$ and the global log trace estimate.
The undifferentiated terms still recombine into $(1+b_*)c_k R_0$.
Thus the first estimate survives by the strict gaps and smallness.

For clarity, let $L$ be the squared cutoff supported strictly below
$\log\inf B$ and $T=I-p A_p$. In the second price equation, apart
from the changed denominator, the primary extra flux divided by
$y$ before transformation is proportional to
$q[h R_0-A_1(P R_0)]$. Conjugating $T$ by $y$ gives $I-p A_{p+1}$.
Its weighted log norm after removing the proportionality factor is
at most $C\varepsilon q\sqrt Q$ by the lower estimate. Hence its
price cost is $C\varepsilon X\sqrt{\mathcal Q}$. The reference
price correction is as before since $G_\phi/v\le C A_1\mu$ for
the physical log law $\mu$ of the mixture. The mixed reference after
$T$ uses $\partial_r A_p((1+b_*)\mu)$ and the same vanishing mass.

The extra primary mixed distribution inside $T$, apart from $q$,
is
$$
 b_*D d_0=D(b_*R_0)+(b_*-D b_*)R_0
$$
on the entire past of the cutoff. The differentiated input has
log $L^2$ norm before differentiation at most $C\varepsilon\sqrt Q$.
The other input is a sum in $L^2+L^1$ with the same bound. Extend
these inputs by zero above the cutoff support. Past convolution
does not see the extension in the open testing region. Since $T$
commutes with differentiation and is bounded on both spaces, test
against $L Z_*$ using the $H^1$ log norm, which controls the supremum.
After price integration this norm squared is at most
$C(D_2+M+E_1)$: the cutoff has bounded derivative, price adjoints
contract and $\int e^x Z^2 dx\,dr\le C(M+E_1)$ by conjugation
and the first log bound. This costs
$C\varepsilon\sqrt{\mathcal Q}\sqrt{D_2+M+E_1}$.

Consequently the second inequality gains at most a small derivative
fraction and $C\varepsilon(\mathcal Q+M+E_1)$. Choose the fixed
combination multiplier of the localized proof first using the uniform
gaps at small perturbation, then take $\varepsilon$ small, the price
Young parameter small and the cutoff far left. The absolute pairing
and preliminary gradient arguments are unchanged: the tilted CDFs
are bounded, and the extra derivative input is square integrable
with its price coefficient by the first pressure bound. For the
$L^1$ input use the trace estimate on the localized test before
absorbing its derivative. This gives one-time equality.

## Weighted restarts

Use the linear Euler proof with its fixed $k>1$ and common physical
denominator $M_\phi$. Here $F$ may have nonzero final mass. Put
$s=k-1>0$. In the norm $\|e^{-sr}F\|_2$ the inverse of $T$ is
bounded by $1+p/s$. The additional linear price input divided by
$y$ is $h F-A_1(P F)$ before transformation. The first term is
small in this norm and the second is small by $L^1$ to $L^2$
convolution with exponential rate $1+s$ after conjugation, since
$\|P e^{-sr}F\|_1\le\varepsilon\|e^{-sr}F\|_2$.
The translated log profile has the same unweighted $L^2$ bound.
Applying $I-p A_{p+1}$ preserves the estimate. Thus the price
error costs $C\varepsilon X_2^2$ in the linear notation.

The mixed input is $b_* D F=D(b_*F)-(D b_*)F$.
After conjugation by $e^{-sr}$ the derivative becomes $D+s$,
the first undifferentiated input is small in $L^2$ and the last
in $L^1$ by the same estimates. The conjugated $T$ is bounded
on both spaces and commutes with $D+s$. The log test is the
linear $Z_*$ with $H^1$ norm controlled by $Y_2$ since $k>1$.
This costs $C\varepsilon X_2Y_2$ with no lower bound on $M_\phi$.
The linear reserves absorb both errors. As in the Euler proof,
first obtain finite $X_2$ from the absolute pairing sectionwise
by absorption, then the gradients by localized testing.
Cylinder induction gives equality of continuous path laws.

This is an analytical extension. The scalar identities in Lean do
not certify the integral estimates or the PDE comparison.

# A pairwise criterion with no designated reference solution

[The initial concentration obstruction](ATOM_OBSTRUCTION.md) shows why the criterion cannot follow from HLC alone.

In [the localized Euler theorem](CUTOFF_EULER.md) retain the
coefficient, target, unconditional moment, initial law and scale
assumptions. Replace the signed test on the second solution by the
following condition on the **pair**. Let $P_i$ be their conditional
laws of $v=Y/B$ and $C_i$ their CDFs after weighting by $\max(1,v)$
and normalizing. In $L^2(dv/v)$ set $f_i=C_i-1_{[1,\infty)}$.
Assume for some uniform $\delta>0$ almost everywhere that
$$
 \min_{0\le s\le1}\|s f_1+(1-s)f_2\|^2\le1-\delta .
$$
Then the continuous path laws coincide. To obtain uniqueness of a
whole class this criterion must hold for every pair in the class.
The scale may depend on the pair. There is no assumption on which
solution has smaller mean, or on continuity of the minimizing weight.

The original test on either solution suffices. For strict separation
at the section level take point masses at $e^{-3/2}$ and $e^{3/2}$
in the same units. The two norms squared are both $3/2$, but the
midpoint gives $3/4$ by disjoint supports. These are test sections
only. A pair of identical point masses at $e^{-2}$ also shows why
no unconditional claim at a prescribed scale follows from this test.

## Measurable choice and exact fluxes

The individual norms are finite a.e. by the sectionwise inverse and
second moments. Use the projection of
$-\langle f_2,f_1-f_2\rangle/\|f_1-f_2\|^2$ onto $[0,1]$ when
the denominator is positive and zero otherwise. All terms are
measurable by kernel integration. With $Z_i=E_i\max(1,v)$ put
$t=s Z_2/((1-s)Z_1+s Z_2)$, so that $P_t=tP_1+(1-t)P_2$
has weighted CDF $s C_1+(1-s)C_2$. In this note $t$ is a section
parameter, not time.

Let $m,n$ be the original means, $b=tm+(1-t)n$, $d=mn/b$,
$S=n-m$, and $\Delta=P_1-P_2$. The signed test gives uniform
upper and positive lower bounds on $b$ and uniform vanishing of the
low physical mass of $P_t$ as in the localized theorem. Neither bound
on $b$ is imposed individually on $m,n$. The exact measure identities are
$$
 \frac{P_1}{m}-\frac{P_2}{n}
 =\frac1d\left(\Delta+\frac S b P_t\right),\qquad
 \frac{P_1}{\sqrt m}-\frac{P_2}{\sqrt n}
 =c\Delta+e P_t ,
$$
where
$$
 c=(1-t)/\sqrt m+t/\sqrt n,\qquad
 e=1/\sqrt m-1/\sqrt n .
$$
In particular
$$
 c^2\le1/d,\qquad
 \sqrt d |e|=\frac{|S|}{\sqrt b(\sqrt m+\sqrt n)}
 \le |S|/b.
$$
The first bound is convexity of the square and the second uses
$b\le\max(m,n)$. This is important for preserving the correlation
gap. No derivative acts on the mixing weight in these identities.

## Price reserve and both flux tails

Denote by $e_0$ the difference of the original tilted CDFs and by
$G_t$ the tilted CDF of $P_t$. Then
$d e_0=v d_0-\int_0^v d_0+S G_t$, with $d_0$ the ordinary CDF
difference. Thus the critical trace square is unchanged with $G_t$
and $P_0=a q^2 B/d$. In particular $P/P_0$ controls $S^2,l^2,u^2$
and $\|R_0\|^2$, keeping unit coefficient on $\|R_*\|^2$.
The tilted difference $e_0$ is still bounded by one.

Here are the tail details because $d$ need not be either mean.
Let $b\ge b_0>0$. If $d\ge b_0/2$, the lower identity
$d e_0/v=R_0+S G_t/v$ (in increasing log level) and $G_t/v\le1/b$
bound $d\int_0^1 v^{-2} e_0^2dv$ by $C P/P_0$. Above one,
$d e_0=v d_0+U_0-S(1-G_t)$ gives the same bound on $(1,\infty)$
by the upper primitive estimate of the critical proof.

If $d<b_0/2$, then $\min(m,n)\le d$ and $\max(m,n)\ge b_0$.
Hence $|S|\ge b_0/2$ and $m+n\le3|S|$. By the tilted CDF
Tonelli estimate applied to the two **original** probabilities,
$$
 d\int_0^1 v^{-2}e_0^2dv
 \le d(1/m+1/n)=(m+n)/b\le6S^2/b_0^2.
$$
Above one the corresponding cost is at most $d\le 2 S^2/b_0$.
This proves the full decaying flux bound needed for the split
resolvent and its Euler transform.

## Energy and path laws

In the first mixed identity the principal coefficient relative to
$\sqrt{P_0}$ is now $c\sqrt d\le1$. All reference measures use
$P_t$, with the second correction bounded by $|S|/b$ in those
same units. Consequently both the unit-square derivative estimate
and the small left variation remain valid. In the second energy
use $M=Bd$ in $X^2$. The principal price flux is exactly the
linear one at this denominator and the reference correction is
$aq(S/d)G_t$. The principal mixed term is multiplied by
$c\sqrt d$ and its reference correction obeys the same bound as
before, since $Bq|e|/\sqrt B\le\sqrt{P_0/a}|S|/b$.
The cutoff, the Euler transform and the log derivative act in the
physical factor variable, where these scalar multipliers are constant.
Price derivatives have already been transferred to the primitive
tests, so even a discontinuous selector is admissible. The identity
controlling the lower $R_0$ uses $P_0=a q^2 B^2/M$ exactly as before.
This proves both differential inequalities of the localized theorem,
including their finiteness by the same unconditional moment argument.

After Gronwall the one-time laws are identical. In particular their
true conditional means coincide almost everywhere under price times
time. The fixed-denominator restarts use that true common mean,
not an independently specified mixture, and identify the path laws.
This is an analytical result for affine factors. The segment condition
and the scale assumptions have not been derived under HLC.

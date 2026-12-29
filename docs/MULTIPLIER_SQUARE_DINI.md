# Concentrate only the calibrated multiplier, at a square-Dini scale

Use the bounded elliptic SDE, joint point start, common price marginal,
reference log-gradient estimate and strip entropy justifications of
[capped conditional entropy](CAPPED_CONDITIONAL_ENTROPY.md).
Keep bounded spatial derivatives of $a,s$, bounded $V_x$, and
allow $|V_y|\le C/\sqrt t$ on the finite horizon, with the positive
strip regularity required for the fixed-mean restart. Assume $V$
remains bounded above and away from zero.

Let $\ell(t)\ge\sqrt t$ with $j(t)=\ell(t)^2/t$ integrable.
Suppose $|V(t,x,y)-V(t,x,y_0)|\le C\ell(t)(1+|Y|)$,
where $Y=(y-y_0)/\sqrt t$. Write $X=(x-x_0)/\sqrt t$,
$w=V/n_2$ and for small fixed $\eta>0$ set
$$
 L_2=1+X^2+\log \pi_2(e^{\eta Y^2}),\quad
 L=L_2+\pi_1(Y^2),\quad B=\log(e+L).
$$
Replace conditional concentration of the factor by
$$
 \pi_2\exp\left(\frac{\delta (w-1)^2}
 {\ell(t)^2\log(e+L_2)}\right)\le C. \tag{1}
$$
Then the path laws agree. In particular (1) only sees variation
within the image of the multiplier. It is insensitive to the
distance between distinct factor states with the same value of $V$.

## 1. Two different conditional scales

As before $\int q e^{cL}\le C$: use the unconditional small
exponential square moments, conditional Jensen and Hölder.
Put $S=\partial_x\log\pi_2$. The log-gradient bound gives
$|\sqrt t S|\le C(\sqrt L+|Y|)$ and $M\le CL/t$ with the notation
of [centered continuation](CENTERED_ENTROPY_CONTINUATION.md).
Moreover $\pi_2\exp(c t S^2/L)\le C$ for small $c$, since
$\pi_2(e^{\eta Y^2/L})\le\pi_2(e^{\eta Y^2})^{1/L}\le e$.
The derivative of the normalizer obeys
$|(n_2)_x|\le C(1+\ell\sqrt{BL/t})$ by (1) and conditional
Cauchy–Schwarz. Thus $|w_x|\le C\sqrt{jBL}$.

For $H=\mathrm{KL}(\pi_1\mid\pi_2)$, $N=\min(H,L)$ and
$b^2=(\pi_1+\pi_2)((w-1)^2)$ the growth bound about $y_0$ gives
$b^2\le C\ell^2 L$ by subtracting the reference mean.
Entropy duality with (1) independently gives
$b^2\le C\ell^2 B(1+H)$. Therefore $b^2Md^2\le CjLBN$
since $d^2\le2\min(1,H)$.

## 2. Keep the product in the signed derivative

Let $U=(w-1)S$. Under $\pi_2$ the two factors have exponential
square moments at scales $\ell\sqrt B$ and $\sqrt{L/t}$.
Thus $U/\sqrt{jBL}$ has a uniform small absolute exponential
moment by Young and Cauchy–Schwarz, without independence.
For $H\le1$ the centered exponential argument of the parent proof
gives $|(\pi_1-\pi_2)(U)|^2\le CjBLH$.
For $H>1$ direct Cauchy–Schwarz under $\pi_1+\pi_2$ gives
$|(\pi_1-\pi_2)(U)|^2\le C b^2L/t\le CjBLN$.
The term with $w_x$ satisfies the same bound by Pinsker and
bounded total variation.

The two pointwise estimates in the parent proof now give
$$
 2E'+c_*D\le C j(t)\int q L B N .
$$
The cost is integrable even before entrance because $N\le L$.
The [one-score trace](ONE_SCORE_ENTROPY_TRACE.md) and the same
double-logarithmic Osgood estimate apply with integrable coefficient
$j$ instead of a constant. No curvature or density envelope is used.

## 3. Verifiable implications for the multiplier assumption

If a uniform nondecreasing concave modulus $\omega$ with
$\omega(0)=0$ controls variation of $V$ in the factor, take
$\ell(t)=\sqrt t+\omega(\sqrt t)$. The required integrability
near zero is equivalent to $\int_0^1\omega(r)^2dr/r<\infty$.
The growth bound follows from concavity. If the conditional
factor concentration in the parent proof holds, (1) follows by
comparing $V$ with its value at $y_0+\sqrt t\,\pi_2 Y$, using
$\omega(\sqrt t\,u)\le(1+u)\omega(\sqrt t)$ for $u\ge0$,
and then centering. The parent concentration uses a possibly
smaller logarithmic denominator. For $\omega(r)=Cr^\alpha$,
$0<\alpha\le1$, the time cost is $O(1+t^{\alpha-1})$.
This statement about moduli does not drop the separate positive-strip
derivative requirements. For instance one may smooth a bounded
Hölder profile at scale $\sqrt t$ in the factor to meet the stated
factor derivative bound, provided the remaining assumptions hold.
Alternatively (1) is automatic if the entire oscillation in the
factor is at most $C\ell(t)$, regardless of conditional factor spread.

No verification of the remaining score and strip assumptions under
(H), (L), (C) is claimed. This is an analytical argument without
Lean certification.

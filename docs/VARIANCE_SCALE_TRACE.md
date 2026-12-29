# A second-order trace from the calibrated variance flux

Use the strip identity of [integrated scale pairing](INTEGRATED_SCALE_PAIRING.md)
and the multiplier dynamics of [scale recovery](UNBOUNDED_SCALE_RECOVERY.md),
without any matching normalized moments. Suppose the initial multiplier
is deterministic $u_0>0$, $a$ is bounded above and below by positive
constants, and $\sup_x e^x q_t(x)\le Kt^{-1/2}$ near zero.
Assume the product balances and strip integrability there. For each law
assume, uniformly near zero,
$$
 \|U_t-u_0\|_p\le K_p\sqrt t\quad(1\le p<\infty),\qquad
 E U_t^{-\epsilon}\le K\quad\text{for some }\epsilon>0.
$$
Suppose $g,c$ are common and satisfy, for $f=g,c$,
$$
 |f(t,x,u_0)|\le K,\qquad
 |f(t,x,u)-f(t,x,u_0)|\le K|u-u_0|.
$$
Only a bound relative to the initial level is needed. In particular
the square root obeys it. No spatial derivative of these functions
or of the price target occurs.

## Conditional estimates

Work under one law and take spatial norms against $q_t dx$.
Write $n=E[U\mid X]$, $D=\mathrm{Var}(U\mid X)/n$.
Then $\|D\|_2=O(t)$. On $n\ge u_0/2$ this follows from
$\mathrm{Var}(U\mid X)\le E[(U-u_0)^2\mid X]$ and the fourth moment.
The exceptional set has probability $O(t^m)$ for every integer $m$
by conditional Jensen and the $2m$ moment. On it use $D\le F$,
where for $k>2$ conditional interpolation gives
$$
 F=\frac{E[U^2\mid X]}n\le
 (E[U^k\mid X])^{1/(k-1)}n^{-1/(k-1)}.
$$
Taking $k>5$ with $4/(k-5)\le\epsilon$, Hölder and Jensen bound
$E F^4$ uniformly. Thus $m=4$ suffices by Cauchy–Schwarz.

For $z=U/n$ the mixed coefficient differs from $c_0=c(t,X,u_0)$ by
$$
 |E[\sqrt z\,c\mid X]-c_0|
 \le K E[(U-u_0)^2\mid X]^{1/2}
       +K|1-E[\sqrt z\mid X]|.
$$
The first term uses $E[z\mid X]=1$. The last absolute difference is
at most one, and on the good set at most
$E[|U-n|\mid X]/n$ since $|\sqrt z-1|\le |z-1|$.
This proves an $O(\sqrt t)$ bound in spatial $L^2$.
The drift difference from $g(t,X,u_0)$ has the same bound by Jensen.
In particular the common marginal cancels the reference drift,
giving $|d(t)|=O(t^{3/2})$ for the unconditional mean difference
when the noises are true martingales.

## Energy gain

The two common reference terms cancel before estimating the fluxes.
With $R=aq(D_1-D_2)$ one has $Z=aw+R$ exactly. Since
$\|qh\|_e\le K^{1/2}t^{-1/4}\|h\|_{L^2(q)}$, the preceding estimates yield
$$
 \|R\|_e=O(t^{3/4}),\qquad
 \|C\|_e+\|TG\|_e=O(t^{1/4}).
$$
Consequently, with $a_-$ the lower bound,
$$
 \mathcal E'+(a_-/2)\|w\|_e^2
 \le K t^{3/2}+K t^{1/4}\sqrt{\mathcal E}.
$$
The [first trace](POINT_PRICE_SCALE_TRACE.md) gives continuity at
zero with value zero. Integrate from positive dates and pass to zero.
For $M(t)=\sup_{s\le t}\sqrt{\mathcal E(s)}$ this yields
$M^2\le Kt^{5/2}+Kt^{5/4}M$. Solving and reinserting gives
$$
 \boxed{\mathcal E(t)+\int_0^t\|w(s)\|_e^2\,ds=O(t^{5/2}).}
$$
Thus the separate homogeneous differential bound in the first trace
would now suffice for every $\lambda<5/2$. The additive variance
estimate itself does not imply that bound or uniqueness. The assumptions
on multiplier dynamics and moments are additional, particularly for
a general price-dependent multiplier. This proof has not been checked in Lean.

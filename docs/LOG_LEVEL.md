# Logarithmic level metric and its sharp contrast threshold

The [ancient rigidity theorem](LEVEL_METRIC.md) extends to
$\log(b/a)<\pi$. Keep the notation there, including the two level CDFs
$F_i$, tilted CDFs $G_i$, differences $d,e$ and mean $M_1$.
Use the fixed Hilbert space $L^2([a,b],dv/v)$ for both unknown and flux.
This norm is equivalent to the previous norm for $0<a<b<\infty$.
Only the secant estimate needs a new proof.

## Decomposition into cuts

Let $J(v)=\int_a^v d(w)\,dw$, $S=J(b)$ and let $\nu$ be the
second tilted level probability. The exact formula in the previous note
gives
$$
 M_1\langle d,e\rangle
 =\int_{[a,b]} Q_r(d)\,\nu(dr),\qquad
 Q_r(d)=\int_a^b d(v)\big[v d(v)-J(v)+S\,1_{r\le v}\big]\frac{dv}{v}.
$$
Fubini applies to bounded CDFs. No density of $\nu$ is required.
For a fixed cut $r$, on the lower interval use $U=J$ and on the upper
interval use $U=J-S$. On either interval $U'=d$ and $U$ vanishes at
the outer endpoint. There is no matching condition at the cut.
A zero-length interval contributes zero.

Use $x=\log(v/a)$ and $f(x)=U(v)/\sqrt v$ separately on each side.
Then $\sqrt v\,d(v)=f'(x)+f(x)/2$. The contributions to $Q_r$ and
to $N=\int_a^b d^2\,dv$ are respectively
$$
 \int (f'+f/2)(f'-f/2)\,dx=E-F/4,\qquad
 \int(f'+f/2)^2\,dx\le 2E+F/2,
$$
where $E=\int |f'|^2$ and $F=\int |f|^2$ on the relevant piece.
In particular no trace term at the moving cut has been discarded.

## The gap

Choose $1/2<k<\pi/(2\log(b/a))$. Reflect a piece if necessary so
that it has zero trace at the right endpoint of $[0,t]$. Reflection
is used only for $E,F$. The multiplier $R(x)=-k\tan(kx)$ is smooth
on this closed interval. Since $R'=-k^2-R^2$,
$$
 E-k^2 F=\int_0^t(f'-Rf)^2\,dx+[Rf^2]_0^t\ge0.
$$
This identity holds for absolutely continuous $H^1$ representatives
by the product rule and $R(0)=f(t)=0$. Thus $F\le4E$, and the
contribution to $N$ is at most $4E$. Summing the two bounds and
averaging the cuts proves
$$
 \langle d,e\rangle_{dv/v}
 \ge \frac{a}{b}\frac{4k^2-1}{16k^2}\|d\|_{dv/v}^2 .
$$
Here we used $M_1\le b$ and $N\ge a\|d\|_{dv/v}^2$.
The Lipschitz bound follows by norm equivalence. The space and time
difference estimates and heat argument of the previous note now apply
unchanged. This proves constancy of the full probability kernel for
every ancient frozen solution in this range. The same replacement
applies to the interior rescaling consequence there.

## Why this fixed metric stops at pi

Suppose all probability laws on $[a,b]$ are allowed as level laws.
Set $L=\log(b/a)$ and take the cut $r=b$. Choose
$f(x)=\sin(\pi x/(2L))$ on $[0,L]$ and let
$d(v)=(\sqrt v f(\log(v/a)))'$ with derivative in $v$.
Then $J(v)=\sqrt v f(\log(v/a))$ and
$Q_b(d)=((\pi/(2L))^2-1/4)F$. This is zero at $L=\pi$ and
negative for $L>\pi$.

To realize this direction by actual CDF differences, form the finite
signed measure $\lambda=d(a)\delta_a+d'(v)\,dv-d(b)\delta_b$.
It has zero mass and CDF $d$ on $[a,b)$. Put $m=|\lambda|([a,b])>0$.
For $0<\epsilon<1$ take
$$
 P_2=(1-\epsilon)\delta_b+\epsilon|\lambda|/m,\qquad
 P_1=P_2+\epsilon\lambda/m .
$$
Both are probabilities. Their CDF difference is $\epsilon d/m$ almost
everywhere and the tilted second probability tends in variation to
$\delta_b$. Hence the ratio of the pairing to the squared difference
norm tends to $Q_b(d)/(b\|d\|_{dv/v}^2)$. Uniform positive coercivity
fails at equality and even monotonicity fails above it. This concerns
one particular metric and does not disprove uniqueness.

The [rank-one correction](LEVEL_CORRECTION.md) changes the metric and exceeds this threshold.

## Formal scope

The Lean module LogLevel verifies the Riccati equation, the one-sided
integral inequality for continuously differentiable data, the transformed
product, the scalar cut gap and the uniform frequency choice. The
absolute-continuity extension, decomposition, sharpness construction
and PDE application are paper proofs. The original LSV problem still
requires control near the point start, treatment of unbounded levels
and removal of the extra compactness assumptions in the rescaling.

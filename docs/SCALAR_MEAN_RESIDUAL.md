# Reduction to a scalar price score

Keep all background hypotheses and notation of
[adaptive coercivity](ADAPTIVE_MEAN_COERCIVITY.md), dropping its
residual test (1). In particular the global exponential score input
is still needed. Put $s=t|\partial_x\log q|^2$, $v=R[Z]$.

A sufficient condition for trajectory uniqueness is that in the
nonzero case, **for every fixed $d>0$**, the quantity
$$
 \frac{\int_{v>d}q\Delta^2 s}{Ey} \tag{1}
$$
have vanishing logarithmic average at zero. In particular it suffices
that for each $d>0$ and each fixed polynomial window,
$$
 \mathop{\rm ess\,sup}_{v>d,\ |x-x_0|\le t^{-M}}
 \frac{s}{(1+|x-x_0|^2)/t}\longrightarrow0 \tag{2}
$$
in measure on shrinking dyadic time slabs (empty supremum zero).
This second test only uses the reference and the scalar marginal.
Neither test is established here from the primitive assumptions.

## Uniform constants in the principal estimate

Write $F_W=R[W\Psi(p/r)]$, $D_W=\int q\mathcal Q_W$.
For $0<\delta<\min(1,b/2)$ the following estimate has $c,C$
independent of $\delta$:
$$
\begin{aligned}
 tE_W'+ctD_W &\le C\int q\Delta^2(s+P[WS]+\delta^2 N[S])\\
 &+C_\delta\left[(t+t^{1-2\kappa})E+
 \int q\{H^2 N[ZS]+\omega^2 H^2 N[S]+t\omega F/h^2\}\right].
\end{aligned} \tag{3}
$$
Indeed in the centered derivative identity retain
$-(\Delta/m)\partial_x\log q$ exactly. Pair this term with
$P[WAU]$, whose square is at most $P[WA]\mathcal Q_W$
with $P[WA]\le C$. The coefficient errors multiplying the
derivatives of the likelihood ratio have score part bounded by
$$
 C|\Delta| P[W|G|(|X|+|Y|)]
 \le C|\Delta|\sqrt{P[W|G|^2]\mathcal Q_W}.
$$
Here ellipticity in the weighted norm has a constant independent
of the weight. Apply Young with fixed fractions of the uniform
rank gap to these terms and the remaining derivative errors of
section 2 of adaptive coercivity. For terms differentiating the
weight, first split $B$ as in that section. The part with $B_*$
uses another fixed fraction of the gap. Products of
$|\nabla W|_\infty H$ with $|\Delta|\sqrt{N[|G|^2]}$
(including the scalar score by Jensen) use Young with coefficient
$\delta^2$ on the squared score product. The reciprocal cost
multiplies $|\nabla W|_\infty^2 H^2$ and is allowed in the second
line. All other errors are as in section 3 there. This proves (3).

## Weighted entropy near a concentrated reference

On $\omega\le\delta$, put $u=|V-n|$. Then
$C^{-1}(u+\delta)\le W\le C(u+\delta)$.
Since $P[1]=R[1]$, weighted Hellinger gives
$$
 \Delta^2\le 2 F_W N[u^2/W]\le C F_W N[u]\le C F_W. \tag{4}
$$
Moreover for any $\epsilon>0$ we can choose $d>0$ and $\delta_0>0$
such that $\Delta^2\le\epsilon F_W$ whenever $v\le d$,
$\delta\le\delta_0$ and $\omega\le\delta$. Indeed if $F_W>K$
use boundedness of $\Delta$ and choose $K$ large. Otherwise for
any $\lambda>0$ convex duality gives
$$
 \lambda P[W]\le K+(e^\lambda-1)R[W],
 \qquad R[W]\le C(\sqrt d+\delta).
$$
Use $P[u]\le C P[W]$, choose $\lambda$ large after $K$, then
$d,\delta_0$ small. Apply (4).

## Logarithmic comparison

Suppose a difference exists. Use $L,y,y_W$ and the window with
$2M+1>P_0$ of section 4 of adaptive coercivity. For fixed $\delta$
the second line of (3) contributes arbitrarily little after
normalization by $E_W y_W$ and logarithmic averaging, absorbing
an arbitrarily small multiple of $tD_W$ on good dates since
$D_W\ge c_\delta\mathcal I$. The same exterior and discarded-date
bounds apply to the first line by $\Delta^2\le C H^2$, bounded
$W$ and $s\le R[S]$. Include dates failing $\omega\le\delta$
somewhere on the window among discarded dates.

On the retained region,
$$
 P[WS]\le C\delta P[S]+C\delta^{-1}N[ZS].
$$
The second part times $\Delta^2$ is absorbed with arbitrarily
small tolerance by weighted joint flatness for fixed $\delta$.
For the first part and the $\delta^2$ term use
$$
 \int_{\rm retained}q\Delta^2 N[S]\le C E_W(y_W+L).
$$
Indeed the mass $a_0$ of the restricted $q\Delta^2$ is at most
$CE_W$ by (4). Jensen under this normalized mass times $N/2$
and bounded $\Delta$ give $C a_0(1+L+\log(1/a_0))$ by the
global exponential input. Monotonicity for small masses proves
the estimate with uniform constants.

For $s$ on $v\le d$ use the same argument with mass at most
$\epsilon E_W$, costing at most
$C\epsilon E_W(y_W+L+\log(1/\epsilon))$. On $v>d$ use (1)
with fixed $d,\delta$, since $E/E_W\le C_\delta$.
Integrating backwards as in adaptive coercivity now gives
$$
 \limsup_{t\downarrow0}\frac{\log y_W(t)}{\log(1/t)}
 \le C(\epsilon+\delta).
$$
Here $L$ has bounded dyadic averages and $y_W=y+O_\delta(1)$.
Take $\epsilon$ small then $\delta$ small to contradict $y\ge c/t$.
The retained strip argument upgrades equality of time marginals
to path law equality.

Finally (2) implies (1) by $\Delta^2\le CF$ and the bound on
$\int qFt/h^2$ in adaptive coercivity on good dates, using
unrestricted score Jensen on exceptional dates and the same
exterior estimate. This reduction leaves open high variance at
prices with a large scalar score, as well as removal of the
background regularity and ellipticity assumptions. No Lean
verification is claimed.

[A sparse variance band test](SPARSE_VARIANCE_BANDS.md) gives another sufficient condition via limiting profiles.

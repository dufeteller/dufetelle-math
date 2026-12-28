# Backward similarity profiles of the frozen equation

This is a partial rigidity result for the [parabolic metric](PARABOLIC_METRIC.md)
approach. It applies to arbitrary finite contrast. It neither assumes a
finite set of factor values nor differentiates the multiplier in the factor.

[An entropy comparison](ANCIENT_ENTROPY.md) gives another rigidity test without similarity, under quantitative decay in the past.

## The frozen problem

Let $P$ be a probability kernel on the real factor line and let $V_0$
be Borel with $0<v_-\le V_0\le v_+<\infty$. Write

$$
 H=\frac{V_0 P}{M},\qquad M=\int V_0\,dP,\qquad P_s=H_{zz}.
$$

The last equality is distributional against smooth compact factor tests.
Every backward similarity solution on $s<0$ with $P=P(z/\sqrt{-s})$
is constant almost everywhere.

Indeed, in the coordinate $u=z/\sqrt{-s}$, the equation reads
$H''=uP'/2$. This change of variables holds distributionally by
pullback under the smooth diffeomorphism $(s,u)\mapsto(s,\sqrt{-s}u)$.
A primitive gives

$$
 H'(u)=K_0+\tfrac12 uP(u)-\tfrac12\int_0^u P(v)\,dv .
$$

Initially the integral is a weak integral of kernels. The constant $K_0$
is a finite signed measure, as seen by testing the identity in $u$
against a smooth bump of integral one and moving the derivative to the
bump. Hence the right side is bounded in total variation on compact
intervals. Integrating once more gives a locally TV-Lipschitz version
of $H$ (use a countable dense family in $C_0$ to identify versions,
and closedness of probabilities in TV). The inverse
$P=(H/V_0)/\int dH/V_0$ is Lipschitz in TV there. The primitive now
has a continuous right side, so $H$ and then $P$ are TV continuously
differentiable. Consequently $K=H'$ is continuously differentiable too.

Put $f(u)=\|K(u)\|_{\rm TV}$, with the full variation norm. Then
$f(u)\le\|K_0\|_{\rm TV}+|u|$. At each $x>0$ fix a Borel norming sign
$\sigma$ of $K(x)$ with $|\sigma|\le1$. The smoothness needed below
is only that $g(u)=\int\sigma\,dK(u)$ is differentiable. It touches
$f$ from below at $x$. With $w=M(x)/V_0$, $b=\int\sigma\,dP(x)$,
differentiating the inverse yields

$$
 P'=wK-P\int w\,dK,\qquad
 g'(x)=\tfrac{x}{2}\int w\,(d|K|-b\,dK)
 \ge \tfrac{x}{2}\frac{v_-}{v_+} f(x).
$$

The measure in parentheses is positive and has mass $f(x)$ since
$K$ has mass zero. This removes the normalization term before taking
any quadratic estimate.

If $f(a)>0$ at $a>0$, set $c=v_-/(2v_+)$ and choose $\epsilon>0$
with $\epsilon a^2<f(a)/2$ and $2\epsilon<c f(a)/2$. Maximize
$f(u)-\epsilon u^2$ on $[a,R]$ for large $R$. Linear growth excludes
the right endpoint. At a maximizer $x$, the touching function satisfies
$g'(x)\le 2\epsilon x$ by the right derivative, contradicting
$f(x)>f(a)/2$. Reflecting $u$ preserves the ODE and gives the other
ray. Continuity finishes the proof.

## Relation to a loss of vanishing mean oscillation

Here are sufficient additional hypotheses for the frozen problem to
arise. Work on an open interior time-price rectangle in the bounded
coefficient regime of the parabolic metric note. Assume a continuous
positive price density $q$, locally uniform tightness of the conditional
probabilities, and joint continuity of $V$ there, including time.
Assume for every compact subrectangle and smooth compact factor test
$\phi$ that $m=\int\phi\,dP$ satisfies
$\int_{Q_r}|m_x|^2\le C_\phi r$ uniformly on small parabolic boxes.
The bounded entropy inequality in that note gives this estimate by
the same cutoff argument with bounded oscillations. These assumptions
are stronger than the general existence hypotheses.

If one such average fails the uniform vanishing oscillation test,
take offending boxes of radii $r_n\downarrow0$ with centers converging
to an interior point $(t_*,x_*)$. Rescale by
$(t,x)=(t_n+r_n^2 s,x_n+r_n z)$. Every fixed bounded rescaled box
has uniformly bounded spatial gradient energy for each average by
the assumed scaling. The joint forward equation gives

$$
 \partial_s(q_n m_n)=
 \partial_{zz}\left(\frac{a_n q_n}{2}
 \frac{\int V_n\phi\,dP_n}{\int V_n\,dP_n}\right)
 +r_n\partial_z B_n+r_n^2 D_n
$$

with locally uniformly bounded remainders by bounded coefficients and
the derivatives of the test. The price drift and mixed derivative
both enter $B_n$. Since $q_n$ converges locally uniformly to a positive
constant, spatial mollification at width $\delta$ approximates
$q_n m_n$ in local $L^2$ with error $O(\delta)+o_n(1)$ by translation
of $m_n$. For fixed width the mollifications are bounded and
equicontinuous in both variables by the displayed equation. This proves
local strong compactness. Diagonal extraction for a countable dense
test set including the offending test gives almost everywhere narrow
convergence by tightness. The limit is a probability kernel and the
offending average still has positive oscillation on the unit box.

Tightness and uniform convergence on compact factor sets give convergence
of the quotient by bounded convergence. Spatial Lipschitz continuity
allows replacement of $a_n$ by $a(t_n+r_n^2s,x_n)$ at vanishing cost.
Extract a local weak-star limit $\alpha(s)$ of half this latter function.
It retains the positive lower and finite upper bounds. The limiting
equation is $P_s=\alpha(s)H_{zz}$ with $V_0=V(t_*,x_*,\cdot)$.
Changing clock by $\int_0^s\alpha(v)\,dv$ gives the frozen equation
on the entire plane (test first against a fixed spatial test, whose
pairing is locally absolutely continuous). No time continuity of the
target is required.

Thus a bad box sequence must produce a nonconstant entire solution.
The rigidity proof excludes backward similarity on any past half-plane
containing the offending box, in the changed clock. There is no proof
that such limits are self-similar. An arbitrary ancient-solution
Liouville theorem, or a mechanism selecting a nonconstant similarity
limit, is still needed. This interior argument also leaves the initial
price atom and unbounded multipliers untreated.

## Verification scope

In `LSV.Calibration.Comparison.BlowUp`, `inverse_pairing` proves
the signed integral estimate, `ray_rigidity` proves the barrier
argument, and `tangent_vanishes` combines them given the tested ODE
and growth. At each contact one can take $\mu=|K(x)|$ and
$k=dK(x)/d\mu$. The rescaling, regularity of profiles and derivation
of the tested identity above are paper arguments. No uniqueness of
joint marginals or path laws follows from this exclusion alone.

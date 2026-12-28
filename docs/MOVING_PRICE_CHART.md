# Removing factor shape assumptions in a moving price coordinate

Keep the bounded elliptic framework, matched labels, strip comparison,
mixed trace and scaled density power inputs of
[Gaussian tilting](LOCAL_GAUSSIAN_TILT.md). We give an alternative
to the height criterion. No concentration, upper curvature, preferred
mode or log concavity of the conditional factor density is required.
The price chart and lower supporting bounds below are extra hypotheses.

## Scalar chart

On an initial interval let $a(t,x)=\alpha(t)\sigma(t,x)^2$, both
factors bounded above and separated from zero. The clock speed
$\alpha$ may be measurable. Take $\sigma$ uniformly Lipschitz in
space with bounded time derivative, for example smooth with those
bounds. Require Itô's formula for
$$
 z=\phi(t,x)=\int_{x_0}^x \sigma(t,w)^{-1}dw,\qquad
 s=\int_0^t\alpha(v)dv .
$$
The argument also works whenever the scalar calibrated price in this
chart has unit variance rate in clock $s$, drift bounded by
$K(1+|z|)$, $s\asymp t$, and $\phi(t,x_0)=0$ with spatial
derivative bounded above and separated from zero. Indeed in the
displayed example the drift is
$\phi_t/\alpha-(\sigma+\sigma_x)/2$.
Only the scalar marginal diffusion is transformed for this computation.

Let $\tilde q$ and $\tilde r$ be the transformed price and reference
joint densities with respect to $dz$ and $dz\,dy$, including the
Jacobian. Assume for each coordinate $j=z,y$ and all real $h$
$$
 \log\tilde r(s,w+h\sqrt s\,e_j)
 \ge \log\tilde r(s,w)+h\sqrt s\,\partial_j\log\tilde r(s,w)
       -C(1+h^2)-\epsilon(s)z^2/s,\quad w=(z,y),
 \tag{1}
$$
where $\epsilon(s)\ge0$ tends to zero. A separate lower curvature
bound $-C/s$ suffices. The allowance in (1) also permits a defect
in the supporting parabola, including at the center.

Then the original one-time and trajectory laws agree.

## Sharp Gaussian exponent up to a lower order error

Write $g_s$ for the centered normal density of variance $s$.
For the scalar transformed diffusion with drift $b$ one has
$$
 |\log(\tilde q(s,z)/g_s(z))|\le C(1+z^2) \tag{2}
$$
at small times. Here are details for linear growth. Girsanov from
Brownian motion is valid by Novikov on short intervals using the
Gaussian supremum tail. Condition the exponential density on its
terminal Brownian value $z$. On the pinned bridge
$X_v=vz/s+U_v$ the log likelihood is
$$
 M+\int_0^s b(v,X_v)\frac{z-X_v}{s-v}\,dv
    -\tfrac12\langle M\rangle,\qquad
 M=\int_0^s b(v,X_v)\,dW_v^{\rm br}.
$$
This representation follows first up to $s-\delta$ by the bridge
semimartingale decomposition. The unconditioned likelihood converges
in $L^1$, hence its conditional expectations converge along a
subsequence for almost all endpoints. The bounds below also give
uniform integrability on each bridge for the truncated exponentials.

Put $A=\sup|U|/\sqrt s$ and
$B=s^{-1/2}\int_0^s |U_v|/(s-v)\,dv$. Both have a fixed
positive exponential moment of their square, uniformly in $s$.
For $A$ use the Brownian representation of a centered bridge.
For $B$ apply Jensen with probability weight
$dv/(2\sqrt{s(s-v)})$ to $2|U_v|/\sqrt{s-v}$, a scaled
absolute normal with uniformly bounded variance. Thus
$$
 \langle M\rangle\le C s(1+z^2+sA^2),\qquad
 \left|\int b\frac{z-X_v}{s-v}dv\right|
 \le C(1+|z|+\sqrt s A)(|z|+\sqrt s B)
 \le C'(1+z^2+s(A^2+B^2)).
$$
The same bounds hold for truncations. The martingale converges
in $L^2$ and the drift integral converges absolutely. For the upper
bound apply Cauchy-Schwarz, extracting the square root of the
stochastic exponential of $2M$ and bounding the remaining
exponential by the displayed estimates. The identical argument
with $4M$ controls the second moment of the likelihood after
shortening the interval. Jensen and the zero expectation of $M$
give the lower bound. This proves (2).

## Conditional scores

The conditional section $R=\tilde r/\tilde q$ is unchanged by
the price chart. Put $G_j=\sqrt s\,\partial_j\log\tilde r$.
Integrating (1) over $y$ and applying (2), we get
$$
 R\exp(h(G_z+z/\sqrt s))
 \le \exp\{C'(1+h^2+z^2)+\epsilon(s)z^2/s\}.
$$
The linear shift cancels exactly against the Gaussian density
ratio. The factor coordinate has the same bound without the shift,
by translation. For the price coordinate Jensen at both signs of
$h=\sqrt{1+z^2+\epsilon(s)z^2/s}$ bounds the squared mean of
$G_z+z/\sqrt s$ by $C(1+z^2+\epsilon(s)z^2/s)$.
Subtract this mean using Young's inequality. By normalization
the result is the scaled conditional price score. Integrating the
two moment bounds against a sufficiently narrow centered Gaussian
in $h$ and using Cauchy-Schwarz now yields, in original coordinates,
$$
 \log R\exp(\eta t|\nabla_{x,y}\log R|^2)
 \le C_0[1+(s+\epsilon(s))z^2/s]
$$
for a fixed $\eta>0$. Here the chart derivative is bounded and
$t/s$ is bounded. The derivative of the Jacobian cancels from
the conditional ratio. All differentiation of sections uses the
retained strip regularity, or the integrated bounds and weak
differentiation.

The entropy variational inequality gives the
[reference form](REFERENCE_SCORE_FORM.md) with no Fisher cost
and $B$ equal to the last log moment divided by $\eta$.
Fix the large structural parameter required by Gaussian tilting,
then shorten the interval. By (2) the price integral of
$\exp(\lambda B)$ is uniformly bounded there. This closes the
comparison in original coordinates and the retained strip argument
identifies the path laws.

The argument accommodates genuinely time-dependent spatial profiles
and nonconstant autonomous bounded multipliers. It does not derive
(1) from the primitive data or supply the chart for arbitrary (H).
It is an analytical argument without Lean certification.

[A price quantile chart](PRICE_QUANTILE_CHART.md) avoids time differentiation of the price transformation under (H) with separate density tests.

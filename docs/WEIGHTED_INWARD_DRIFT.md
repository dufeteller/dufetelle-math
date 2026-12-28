# Inward drift and variable factor noise with an unbounded price multiplier

> **Scope correction.** [Necessary wing growth](NECESSARY_WING_GROWTH.md) rules out a uniformly bounded reference mean on either wing for the exponential examples under its assumptions. This also excludes an affine log-mean scale. The coefficient checks below do not establish applicability to those examples.

## Result

In [weighted mixed duality](WEIGHTED_MIXED_DUALITY.md) replace
the factor dynamics by
$$
 dY=(\beta(t,Y)+b_0(t,X,Y))dt+\sqrt{D(t,X,Y)}\,dB .
$$
Assume the following uniformly in time, allowing Borel time dependence.

* $b_0$ is bounded and uniformly Lipschitz in $y$.
  The function $\beta$ is uniformly Lipschitz in $y$,
  $\beta(t,0)=0$ and $y\beta(t,y)\le0$.
* $0<d_-\le D\le d_+<\infty$ with spatial weak derivatives satisfying
  $|D_y|+(1+\sqrt W)|D_x|\le C$.
  In particular any spatially Lipschitz variance depending only on
  time and factor with these ellipticity bounds is admissible.

Retain the two-sided conditional mean bounds, reference section
bounds and approximation, strict correlation gap, full price
target (H) and all remaining assumptions of the linked proof.
Take a smooth comparable envelope $W$ from the outset and choose
$w=\exp(L\sqrt{1+y^2})$ with $L$ sufficiently large as there,
in particular $L>2\|(\log W)'\|_\infty+2$.
The same one-time and conditional path uniqueness conclusions hold.

For example this allows the coefficients $V=e^y$,
$\beta=-k(t)y$ with bounded measurable $k\ge0$, bounded
time-dependent drift offset and bounded uniformly positive factor
volatility depending on time. This is a coefficient check only.
No verification of the conditional mean or reference bounds for
an exponential Ornstein–Uhlenbeck model is implied.

## 1. The damping from the forward weight

Put $u=w'/w=L y/\sqrt{1+y^2}$ and $\Lambda=-2\beta u$.
For $v=e^{x/2}wd$ the conjugation of the factor transport gives
$$
 -2e^{x/2}w\partial_y(\beta d)
   =-2\partial_y(\beta v)-\Lambda v .
$$
Thus $\Lambda\ge0$ appears on the left of the forward equation.
Its spatial derivative is bounded, because $|\beta|\le C|y|$
and $u'=L(1+y^2)^{-3/2}$. The conjugation of the factor
variance gives exactly
$$
 \partial_{yy}(Dv)-2\partial_y(uDv)+(u'+u^2)Dv .
$$
The last two terms have bounded Lipschitz multipliers in the
factor. Use the same price and mixed normalizations as in weighted
mixed duality, multiplying the mixed flux by $\sqrt D$.

## 2. Uniform dual estimate

Use $P_0=-\partial_{xx}+1/4$, $T=\partial_x-1/2$ and the
two-sided truncation $W_N$ of the linked proof. Clip $\beta$
to $[-N,N]$ to get $\beta_N$ and set $\Lambda_N=-2\beta_N u$.
For each fixed $N$ solve the zero-terminal problem
$$
 -2\phi_t+KW_NP_0\phi-D\phi_{yy}-2\beta_N\phi_y+
 (\Lambda_N+\lambda(t))\phi=f ,
$$
where $\lambda$ is any bounded nonnegative component damping.
All spatial derivative bounds on $\beta_N,\Lambda_N$ are uniform.
As before time is reversed in the estimates.

Write $B_N=\|\sqrt{W_N}P_0^{1/2}\phi\|_2^2$ at a fixed time.
In the test by $KW_NP_0\phi$ the combined contribution from
transport and spatial damping is
$$
 K\int W_N\left[(\beta_N)_y+
      \beta_N(\log W_N)'+\Lambda_N\right]
              |P_0^{1/2}\phi|^2 .
$$
Indeed the drift and damping are independent of price.
The bracket is bounded below uniformly. Outside $|y|\le1$,
$\Lambda_N\ge\sqrt2 L|\beta_N|$ dominates the possible negative
logarithmic derivative term. Inside that interval all coefficients
in the bracket are bounded. This is where the inward sign matters.

The factor second derivative contributes $K$ times
$$
 \int W_ND(\phi_{xy}^2+\phi_y^2/4)
 +\int (W_N D)_y(\phi_x\phi_{xy}+\phi\phi_y/4)
 -\int W_N D_x\phi_x\phi_{yy}.
$$
This follows by integrating the $xx$ part first in $x$ and
then in $y$. The error is at most
$$
 C B_N^{1/2}\left(
   \left[\int W_N D(\phi_{xy}^2+\phi_y^2/4)\right]^{1/2}+\|\phi_{yy}\|_2\right)
$$
since
$\sqrt{W_N}|D_x|\le C$. We give the precise conversion below.

For the preliminary estimate test also by $-\phi_{yy}$.
The price term gives $K\int W_N(\phi_{xy}^2+\phi_y^2/4)$
up to an error bounded by half this quantity plus $C_K B_N$.
The factor term gives $\int D|\phi_{yy}|^2$. The transport
costs at most $C\|\phi_y\|_2^2$. The spatial damping gives
a nonnegative gradient term and an error bounded by
$C\|\phi\|_2\|\phi_y\|_2$. Testing by $\phi$ itself controls
its norm, using the bounded derivative $D_y$ and the drift
derivative. Summing the three tests, Young and Grönwall give
$$
 \sup_t(B_N+\|\phi\|_2^2+\|\phi_y\|_2^2)
 +\|KW_NP_0\phi\|_2^2+\|\phi_{yy}\|_2^2+
 \int W_N(\phi_{xy}^2+\phi_y^2/4)\le C_K\|f\|_2^2
$$
with space-time integrals on the second line of estimates.
For compact terminal data add $C_K\|g\|_{\mathcal H}^2$ as
in the linked proof. Fixed truncation existence follows by
continuation using these bounds. One may interpolate $D$ with one,
$W_N$ with one, and scale the transport and its damping together.

For the sharp estimate the conversion involving $D_x$ must be
handled carefully. Direct expansion gives
$$
 \int W_ND|T^*\phi_y|^2=
 \int W_ND(\phi_{xy}^2+\phi_y^2/4)
 -\tfrac12\int W_N D_x\phi_y^2 .
$$
The last term in space-time has size at most
$C\|\sqrt{W_N}\phi_y\|_2\|\phi_y\|_2\le C_K\sqrt h\|f\|_2^2$
on an interval of length $h$ for zero terminal data.
Returning to the first test with factor two, the preliminary
bounds similarly put the integrated derivative errors at
$C_K\sqrt h\|f\|_2^2$. The combined transport lower bound costs
only $C_Kh\|f\|_2^2$. Thus
$$
 \|KW_NP_0\phi\|_2^2+
 2K\|\sqrt{W_N D}\,T^*\phi_y\|_2^2
 \le (1+C_K\sqrt h)\|f\|_2^2 . \tag{1}
$$

## 3. Application

The strict principal gap now uses
$\langle U,v\rangle-\|J/\sqrt D\|^2$ by (1).
The extra $\sqrt D$ in the mixed flux cancels exactly there.
The dual cutoff is taken in $y$ at radius $R$ with $N$ large
enough to remove all truncations on its support. The derivative
of the cutoff times $\beta$ is bounded on the annulus. Its
pairing tends to zero by the tail of $v$ in $L^2$ and the uniform
dual bound, as in [transport duality](UNBOUNDED_FACTOR_TRANSPORT.md).
The spatial damping has no cutoff commutator. This proves the
same short interval and terminal estimates.

Bounded diffusion and at most linear drift give all fixed
exponential moments of $|Y|$ and displacement moments of order
$j$ bounded by $C_jt^{j/2}$ by the integral inequality for the
running supremum and the Gaussian martingale tail. Thus all
weighted marginal estimates used in factor smoothing persist.
The new commutators with $D,\beta,\Lambda$ cost at most
$C\epsilon$ times the locally smoothed positive weighted measure
by their uniform factor Lipschitz bounds. The additional $\sqrt D$
in the normalized mixed flux has the same property. The product
with $Z=\tanh(y-y_0)$ costs only bounded extra terms since
$\beta Z'$ is bounded. The increasing-width damping in the
initial pair is added to $\Lambda$ without changing (1).

On positive strips the projection weight $w_1$ equals a fixed
multiple of $w$ outside compact factor support. Hence the
difference between the two transport corrections
$2\beta(\partial_y\log w_1-u)$ is bounded. The factor divergence
and zeroth order product terms with $D$ have bounded relative
coefficients. In lowering the mixed projection error to first
order one differentiates $\sqrt D$ only in the factor, where its
derivative is bounded. All remaining arguments in weighted
mixed duality now apply, including its initial traces and
positive-strip continuation.

The result is analytical without Lean verification. It leaves
the conditional mean and reference hypotheses open and retains
uniform ellipticity of the factor variance.

[Moving exponential scale](MOVING_EXPONENTIAL_SCALE.md) allows both means to track a common price-dependent exponential profile in a separate unit-noise setting.

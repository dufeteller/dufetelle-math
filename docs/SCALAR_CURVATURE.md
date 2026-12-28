# Arbitrary measurable time dependence via a scalar curvature estimate

## Scalar result

Use (H), with log price marginal $q$ from a price atom. On a
small initial time interval assume also that for a.e. time the
spatial coefficients have locally bounded weak derivatives through
order three, with the following uniform bounds in space for
some $0\le\kappa<4/3$:
$$
 |a_x|\le C,\quad |a_{xx}|\le C t^{-\kappa},\quad
 |a_{xxx}|\le C t^{-2\kappa},\qquad
 \partial_x^4 a\ge -C t^{-3\kappa}.
 \tag{1}
$$
The last inequality can be distributional in space.
In particular arbitrary measurable switching among uniformly
elliptic profiles with uniformly bounded first four spatial
derivatives is allowed. No bound on time derivatives, variation,
or number of switches is used.

Set $\gamma=\max(1,3\kappa/2)<2$. Then in distributions
$$
 2 q_t\ge \lambda\,\frac{[(aq)_x+aq]^2}{q}
                -C' t^{-\gamma}q ,\qquad \lambda>0 . \tag{2}
$$
Constants depend only on the indicated bounds and ellipticity.
Consequently the scalar price assumption of
[marginal cancellation](PRICE_SCORE_CANCEL.md) is automatic under
(1). With all its remaining bounded joint model, score, trace
and positive-strip hypotheses the one-time and trajectory laws
coincide. This result is complementary to [switching Lipschitz
profiles](SWITCHING_PRICE.md): it removes the time partition
condition at the expense of spatial hypotheses. It is not a
proof for general spatially Lipschitz targets.

## Computation on a slab

Fix $0<s\le1$ small and work on $[s/2,2s]$. First take smooth
coefficients and a smooth strictly positive solution on a circle.
Write $A=a/2$, $B=2A_x+A$, $C_0=A_{xx}+A_x$. The density solves
$$
 q_t=A q_{xx}+B q_x+C_0q .
$$
Let $w=\log q$, $p=w_x$, $r=w_{xx}$ and $H=r+p^2/2$.
The equation for $w$ is $w_t=A(r+p^2)+Bp+C_0$.
With $\mathcal P=\partial_t-A\partial_{xx}
 -(2Ap+B+2A_x)\partial_x$, direct differentiation gives
$$
 \begin{aligned}
 \mathcal P p&=-A_x r+A_xp^2+B_xp+(C_0)_x,\\
 \mathcal P r&=2Ar^2+(4A_xp+2B_x+A_{xx})r
        +A_{xx}p^2+B_{xx}p+(C_0)_{xx},\\
 \mathcal P H&=Ar^2+(3A_xp+2B_x+A_{xx})r+A_x p^3\\
 &\quad +(A_{xx}+B_x)p^2+(B_{xx}+(C_0)_x)p+(C_0)_{xx}.
 \end{aligned}
$$
In the last line the product rule contributes $-Ar^2$.
Only the lower bound on $(C_0)_{xx}$ is needed.

At $H\le0$ put $R=-r$. Then $p^2\le2R$ and $R\ge|H|$.
With $D=s^{-\kappa}\ge1$, the magnitude of the unfavorable
lower-order terms is bounded by
$$
 C(R^{3/2}+D R+D^2 R^{1/2}+D^3).
$$
Young bounds this by half the positive quadratic term plus
$C'(1+D^2+D^{8/3}+D^3)$. Therefore
$$
 \mathcal P H\ge c H^2-C''D^3\qquad(H\le0).
$$
Choose $K$ so large that
$h(t)=-K[(t-s/2)^{-1}+D^{3/2}]$ satisfies
$h'<c h^2-C''D^3$. At the first contact from above,
$\mathcal P(H-h)\le0$, a contradiction. The singular lower
barrier removes dependence on the initial derivatives. On
$[s,2s]$ this proves $H\ge-C s^{-\gamma}$, independently of
the circle length. Equivalently
$$
 q_{xx}\ge \tfrac12 q_x^2/q-C s^{-\gamma}q .
 \tag{3}
$$
Substituting into the forward equation and absorbing the bounded
first derivative coefficient by Young gives
$2q_t/q\ge c_1 p^2-C_1 s^{-\gamma}$. Since
$[(aq)_x+aq]/q=ap+a_x+a$, this gives (2) on the slab.

## Approximation and the weak inequality

One can pass (3) to the limit before differentiating the target
or testing the entropy. Start each slab at $s/2$ with the
actual scalar law there. Extend the coefficient in time by
reflection at the ends of the slab, preserving the slab bounds.
On an increasing interval in space blend it with a fixed positive
constant using a cutoff equal to one on the middle half, zero
near the ends, with uniformly bounded derivatives through order
four. Periodize and convolve in space and time with nonnegative
smooth kernels. The fourth derivative lower bound survives:
the top derivative is multiplied by a nonnegative cutoff and
all other terms involve derivatives of order at most three.
Ellipticity and all slab bounds persist up to uniform constants.
Use the projected starting law smoothed on the circle, mixed
with a vanishing fraction of uniform measure for strict positivity.

On compact spatial sets these coefficients converge in time
$L^1$ with values in the spatial uniform norm, by measurability
and the uniform Lipschitz bound (or a finite spatial net).
The lifted scalar SDEs converge locally in law by the usual
synchronous Lipschitz estimate up to exit from a fixed compact
interval: the squared diffusion-coefficient error is controlled
by a constant times the target error. The initial laws can
be coupled in probability, discarding the vanishing uniform
component. Bounded drift and variance rates give tightness of
the paths on the slab and make wrapping errors vanish. Thus
the circle densities converge as space-time measures against
compactly supported continuous tests to the original marginal.

For nonnegative smooth compactly supported $\psi$ in the slab
interior and arbitrary smooth compactly supported $f$ use
$$
 \int q(\psi_{xx}+C s^{-\gamma}\psi)
 \ge \tfrac12\int q[-2(\psi f)_x-\psi f^2].
$$
This follows from (3) and passes directly by weak convergence.
Taking the supremum over $f$ recovers (3) by the square dual
formula for Fisher information. More explicitly, on compact
sets choose $\psi$ equal to one on a neighborhood and scale
$f$ by real constants to get continuity of the derivative
functional in $L^2(q)$. Riesz representation identifies the
weak spatial score there. Density then gives the supremum for
general $\psi$. Under the retained strip assumptions the score
already exists. The same dual passage can be applied directly
to (2), replacing $-2(\psi f)_x$ by
$2a[\psi f-(\psi f)_x]$ the prefactor $1/2$ by $\lambda$, and the left side by
$\int q[-2\psi_t+C s^{-\gamma}\psi]$. In this case first
approximate the limiting coefficient in time $L^1$ uniformly
on spatial compacts by continuous functions, using unit mass
at each date to control errors. This proves (2) without needing
to multiply a distribution by a rough time coefficient.
Overlapping slabs cover all positive dates near zero.

## Comparison consequence

The signed price term in the entropy identity is
$-2\int q_t\Phi$ with $\Phi=z-1-\log z$ for the conditional
mean ratio $z$. Inequality (2) gives the favorable square of
the marginal score and the error $C't^{-\gamma}\int q\Phi$.
The pairing is understood with the same strip regularity and
cutoffs as in marginal cancellation. Since
$\int_t^{t_*}s^{-\gamma}ds=o(1/t)$ for $\gamma<2$, its
backward entropy argument applies unchanged. No smallness
condition on the constant multiplying this time singularity is
needed. The joint-law assumptions remain independent of (1).

This is an analytical proof. No Lean certificate is claimed.

[Two scalar changes of unknown](SCALAR_COORDINATES.md) remove the third and fourth derivative assumptions under a logarithmic Dini condition on the second derivative.

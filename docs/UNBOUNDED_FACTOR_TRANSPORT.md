# Negative Sobolev comparison with an unbounded transport drift

## Theorem

In [backward comparison](BACKWARD_FACTOR_DUALITY.md) replace the
bounded factor drift by
$$
 b=\beta+b_0,\qquad |b_0|\le C,\quad
 |\beta(t,0,0)|\le C,\quad
 |\beta(t,x,y)-\beta(t,x',y')|\le C(|x-x'|+|y-y'|).
$$
Both terms may be merely measurable in time. Keep all other
assumptions of the chosen version, with the following adjustment
to the centers. Require bounded first and second price derivatives
and replace bounded time derivative by
$$
 |c_{i,t}(t,x)-\beta(t,x,c_i(t,x))|\le C . \tag{1}
$$
Keep local $C^{1,2}$ regularity of the centers. In particular with
the old bounded time derivative it suffices that the transport
is bounded along the centers. Use the same positive-strip
approximation in moving coordinates. The one-time and conditional
path conclusions are unchanged.

This includes linear mean reversion $\beta=-k(t)y$ with bounded
measurable $k$ and bounded centers. It also allows price-dependent
transport, for instance $\beta=-ky+\nu x$ with constants and affine
centers $c_i=e^{-kt}y_i+(\nu/k)(1-e^{-kt})x$ for $k>0$.
These examples concern the drift and center conditions only.

## 1. Uniform dual bounds with transport

Move $-2\partial_y(\beta v)$ into the principal forward equation.
Use the backward operator of the linked proof with the additional
term $-2\beta_N\phi_y$, where $\beta_N$ is clipped at heights
$\pm N$. For each finite $N$ solve on the whole plane. We also
allow terminal data $g\in H^1$.

After time reversal the test by $\phi$ gives a transport contribution
$\int(\beta_N)_y\phi^2$. The test by $-\phi_{yy}$ gives
$-\int(\beta_N)_y\phi_y^2$. The test by $-\phi_{xx}$ gives
$$
 2\int\beta_N\phi_y\phi_{xx}
 =-2\int(\beta_N)_x\phi_y\phi_x+\int(\beta_N)_y\phi_x^2 .
$$
All cost at most $C\|\phi\|_{H^1}^2$ independently of $N$.
First test by $-\phi_{yy}$ and use Grönwall to control the factor
gradient and the mixed and factor second derivatives. Next test
by $-\phi_{xx}$, bounding the term with $D\phi_{yy}$ by Young.
Finally test by $\phi$, using the already controlled $\phi_{yy}$.
Thus on intervals of length at most one,
$$
 \sup_t\|\phi(t)\|_{H^1}+\|\nabla^2\phi\|_2+
       \|\nabla\phi\|_4\le C_K(\|f\|_2+\|g\|_{H^1}).
$$
Damping remains nonnegative. For fixed $N$ existence follows by
the same continuation as before, including the bounded transport
in the interpolation. For nonzero terminal data one may first
subtract the heat extension of $g$, which has the requisite
$L^2_t H^2$ and $H^1_t L^2$ regularity by Plancherel.
The time derivative estimate may depend on $N$.

For zero terminal data the sharp test by $-2K\phi_{xx}$ now
has an additional error at most $C_K |I|\|f\|_2^2$. This
preserves (3) and hence the strict short-interval contraction
of the linked proof. No derivative of the drift in time is used.

## 2. Passing to the full drift in the pairing

One must not assume $\beta v\in L^2$ just from $v\in L^2$.
Take a smooth spatial cutoff $\chi_R$ equal to one on the radius
$R$ ball and zero outside radius $2R$, with derivatives of orders
one and two bounded by $C/R$ and $C/R^2$. Choose $N=N(R)$
so that $\beta_N=\beta$ on its support. Use $\chi_R\phi_N$
in the weak identity. This is justified by approximation on
compact sets where the drift is bounded and the equation gives
local negative Sobolev traces.

When a derivative lands on the cutoff in the transport term,
$|\beta\,\partial_y\chi_R|\le C$ on the annulus. Its cost is at
most $C\|v1_{\{|(x,y)|\ge R\}}\|_2\|\phi_N\|_2$, tending to zero.
All other cutoff derivative terms vanish by the uniform bounds
above and the flux norms. Keep the undifferentiated cutoff on
the test derivatives in the contraction estimate, where its
absolute value is at most one. The forcing pairing tends to
$\int vf$. The initial pairing is bounded by the initial
$H^{-1}$ norm times the uniform $H^1$ estimate. With terminal
data the terminal pairing tends to $\langle v(r),g\rangle$
since $\chi_R g\to g$ in $H^1$. Here one can first take smooth
compactly supported $g$ and interpret the terminal trace as a
distribution. These bounds need no convergence of the sequence
of backward solutions.

In particular (4) of backward comparison holds unchanged. Taking
$f=0$ and arbitrary unit $H^1$ terminal data also gives
$$
 \|v(r)\|_{H^{-1}}\le C\big(\|v(s)\|_{H^{-1}}+
       (1+\|B\|_{L^2(I)})\|v\|_2+\mathcal R\big),
 \tag{2}
$$
where $B$ bounds the lower order coefficients as in that proof.
This replaces the global time derivative argument there, since
transport need not be globally square integrable.

## 3. From measure data to the two energies

Bounded diffusion and linear drift growth give finite second
moments and expected squared displacement $O(t)$ from the finite
initial sites by the integral equation and Grönwall. The
finite-label coupling proof still works since
$E|\int_0^t b\,ds|^2\le t\int_0^t E|b|^2ds=O(t^2)$.
Factor-only smoothing produces the extra commutator
$(\beta d)^\epsilon-\beta d^\epsilon$, bounded in spatial
$L^2$ by $C\sqrt\epsilon\|q_t\|_2$ using the factor Lipschitz
bound. Only the bounded term $b_0$ needs drift interpolation.
At fixed smoothing radius the weak formulation and the cutoff
argument above are legitimate since all terms are locally square
integrable and the initial negative trace is controlled as before.

Let $Z$ be the single or finite-center multiplier of the preceding
proofs. With $\mathcal T=\partial_t+\beta\partial_y$ we have
$|\mathcal T(y-c_i)|\le C(1+|y-c_i|)$ by (1).
The product formula of
[finite mixtures](FINITE_LABEL_ENERGY.md) gives
$|\mathcal T Z|\le C(1+|Z|)$ using bounded offsets and the decay
of the derivatives of the normalized factors.
Use bounded truncations $Z_M=M\tanh(Z/M)$ for $M\ge1$.
Their first and second spatial derivatives are uniformly bounded
and $|\mathcal T Z_M|\le C(1+|Z_M|)$, since
$|u|\operatorname{sech}^2 u\le|\tanh u|$.
The new product terms combine to $2(\mathcal T Z_M)d$.
They cost only a bounded multiple of the norms of $d,Z_Md$.
Thus the same uniform truncated estimates and Fatou argument apply.
For the single-center unscaled estimates on $[0,s]$, (4) of
backward comparison gives space-time norms $O(\sqrt s)$,
then (2) above gives terminal negative norms $O(\sqrt s)$
for both components. The finite-site Fourier argument is
unchanged. In the scaled pair the same product terms cost at
most $C(1+b_*^{-1})$ times the pair norm, with $b_*$ the
integrable-width construction of the preceding proof.

## 4. Positive strips

For the common projection weight $w=(S+\delta h)^{-1/2}$ use
approximants compactly supported in the moving factor coordinate
$z=y-c_1$. This costs arbitrarily little in the required
$L^\infty_{t,x} L^2_z(h^{-1}dz)$ norm for each fixed approximant
because its ratio to $h=(1+z^2)^{-1}$ is bounded. Truncate
before fixing the final approximation accuracy. On this support
$\mathcal T z$ is bounded, and globally
$|\mathcal T h|\le Ch$. Therefore $|\mathcal T w|/w$ is bounded
for the chosen approximation. In the weighted equation only this
combined derivative occurs, through the product rule for time and
transport. All other spatial weight and flux estimates in
[common projection](COMMON_MIXED_PROJECTION.md) are unchanged.
The dual contraction propagates equality across positive strips.

The drift condition also permits any Borel drift with bounded value
at the spatial origin and uniformly bounded oscillation over pairs
at distance at most one. Spatial convolution at radius less than
one gives a Lipschitz transport part by cancellation of the
derivative kernel, leaving a bounded remainder. Condition (1) is
still required for the centers.

This result does not cover singular boundary drifts in general,
prove the reference hypotheses or remove the bounds on the
multiplier. It is an analytical proof without Lean verification.

[Weighted price duality](UNBOUNDED_PRICE_MULTIPLIER.md) gives a separate conditional comparison for unbounded multipliers with independent drivers.

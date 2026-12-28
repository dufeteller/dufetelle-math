# Spectral comparison with a Gaussian factor

## What Lean checks

[The Lean module](../LSV/Calibration/Comparison/SpectralEnergy.lean)
proves scalar dissipation for absolutely continuous modes, integrates the
sign over frequency and obtains the energy bound with constant one.
The theorem `Frequency.law_eq_of_spectral_evolution` in the
`LSV.Calibration.Comparison` namespace combines this with the
[finite spectrum contraction](../LSV/Calibration/Comparison/Frequency.lean).
Its inputs include the mode equations and the real Plancherel pairing.
Its conclusion is equality almost everywhere of the conditional laws.

## Analytical application outside Lean

The following proof explains how the spectral data arise. The stochastic
steps, the continuous spectrum extension, the stronger threshold and the
argument on path space below have not been checked by Lean.

Consider two calibrated weak solutions on $[0,T]$, with the same initial
law, $X_0=x_0$ and arbitrary initial factor law. Assume

$$
dX_t=-A_t\,dt/2+\sqrt{A_t}\,dW_t,\qquad
dY_t=\sqrt{d(t)}\,dB_t,\qquad
A_t=a(t,X_t)V(t,X_t,Y_t)/M(t,X_t).
$$

Here $M$ is the conditional mean of $V$ for the particular solution.
Assume independent driving Brownian motions, bounded deterministic
measurable $d>0$, and the target hypothesis (H). Assume a common
price density $q_t$ with $\|q_t\|_\infty\le C/\sqrt{t}$ and
$\int e^x q_t(x)\,dx=e^{x_0}$, as furnished by the scalar target
in the point-start setting of [V5](../LSV/Calibration/V5/JointDensity.lean).

After cancelling a common positive scale depending only on time and price,
assume

$$
V(t,x,y)=1+\int_{\mathbb R} c(t,x,\omega)e^{i\omega y}\,\sigma(d\omega)
$$

is real, with jointly measurable $|c|\le 1$ and a fixed positive measure
of mass $\delta<1/2$. In particular $1-\delta\le V,M\le1+\delta$,
so both price rates are bounded. Under these assumptions the two
solutions have the same law on continuous path space.

### Signed pairing at a fixed factor frequency

Let $\mu_i(t,x)$ denote the conditional factor laws and let
$P_i=V\mu_i/M_i$. Write $u_k$ for the difference of the characteristic
functions of $\mu_i$ at $k$, and $j_k$ for the corresponding difference
for $P_i$. The finite base measure

$$
dm=a(t,x)e^x q_t(x)^2\,dt\,dx
$$

has mass bounded by $2\sup(a)Ce^{x_0}\sqrt{T}$. Put
$U=e^{x/2}q_tu_k$ and $J=e^{x/2}q_t a j_k$. Both belong to space-time
$L^2$, and their spatial sections are integrable. Use the Fourier sign
$+i\xi x$ and the unitary convention. For fixed real $\xi,k$, Itô's
formula for $\exp((1/2+i\xi)X+ikY)$ gives

$$
2\partial_t\widehat U=-(\xi^2+1/4)\widehat J-k^2 d(t)\widehat U.
$$

Indeed $z^2-z=-(\xi^2+1/4)$ for $z=1/2+i\xi$. The mixed variation is
zero. Both stochastic integrals are square integrable by boundedness of the
rates and the price expectation. The difference of the two expected tests,
divided by $\sqrt{2\pi}$, supplies an absolutely continuous representative
of $\widehat U$ starting at zero. This argument also applies with an
initial date $s>0$ whenever the two initial measures at $s$ agree.

Apply scalar dissipation separately to the real and imaginary parts.
For each frequency the integrated real pairing is nonpositive.
The product of the two spatial transforms is integrable over frequency
and time by Plancherel and Cauchy–Schwarz. Fubini and Plancherel give

$$
\operatorname{Re}\int \overline{u_k}j_k\,dm\le0.
$$

In particular $\int |u_k|^2\,dm\le\int |u_k||j_k-u_k|\,dm$.
This is the energy bound used in the finite spectrum Lean proof, which
requires $\delta<1/4$. The two copies of the real frequency line for the
two components can be used as the spectral space.

### Keeping the first denominator in the weight

There is a stronger estimate on paper. Set $dn=dm/M_1$ and
$S=\sup_k\|u_k\|_{L^2(n)}<\infty$. The exact identity is

$$
M_1j_k=u_k+\int c(t,x,\omega)
  \big(u_{k+\omega}-\widehat P_2(k)u_\omega\big)\,\sigma(d\omega).
$$

This follows by subtracting the two unnormalized integrals and using
$M_1-M_2=\int c\,u_\omega\,d\sigma$. Substitute into the signed pairing.
The characteristic functions have modulus at most one. Fubini is applicable
since the measures are finite and all integrands are bounded. Thus

$$
\|u_k\|_{L^2(n)}^2
\le \|u_k\|_{L^2(n)}
\int(\|u_{k+\omega}\|_{L^2(n)}+\|u_\omega\|_{L^2(n)})\,d\sigma
\le 2\delta S\|u_k\|_{L^2(n)}.
$$

Taking the supremum gives $S=0$. The finite measure $n$ has the same
null sets as $q_t(x)\,dt\,dx$. A countable intersection over rational
frequencies and continuity of characteristic functions identify the
conditional laws almost everywhere. The joint laws agree first at almost
every date and then at every date by weak continuity.

### Path law

The physical coefficients now agree outside a common occupation-null
set. Fix a time $s$ and weight each law by the same measurable function
of finitely many past states taking values in $[0,1]$. Assume the weighted
state distributions at $s$ agree. Disintegrate the weighted measures
at each later date against the original price law, obtaining subprobability
kernels. The signed pairing proof still applies on $[s,T]$ because the
weight is measurable at $s$ and bounded. Use the already fixed common
denominator $M$ throughout. For the weighted difference the identity becomes

$$
M j_k=u_k+\int c(t,x,\omega)u_{k+\omega}\,\sigma(d\omega).
$$

The same bound now gives $S\le\delta S$. The weighted state distributions
therefore agree at all later dates, using continuity against bounded
continuous tests. Taking past cylinder indicators proves equality of all
finite-dimensional distributions by induction. Continuous paths then give
equality of path laws.

The argument relies on the diagonal factor generator, zero cross
variation and the spectral bound. It leaves the general (H), (L), (C)
problem open. In particular it does not treat the six families in full.

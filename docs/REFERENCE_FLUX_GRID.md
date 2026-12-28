# A one-sided local test from the reference Fokker–Planck equation

Use the bounded elliptic framework, (H), matched finite initial
levels, mixed trace, scaled density power and strip assumptions of
[conditional score averages](CONDITIONAL_SCORE_CELLS.md).
Replace its interval tests by the following reference conditions.
All computations take place at positive times with sufficient
regularity for the indicated fluxes, or their distributional
interpretation with the stated sections. No pointwise second
spatial derivative of the target is needed.

## A signed residual with no differentiated vertical score

Write $r=qR$ for the reference density, $C$ for its symmetric
covariance matrix and $b$ for its drift. Define
$$
 U=\nabla\log R,\quad J=CU,\quad
 D=\operatorname{div} C-2b+C e_x\,\partial_x\log q
$$
with row divergence. Then $2r_t=\operatorname{div}(r(J+D))$.
Consider the residual
$$
 \mathcal B=\frac{2r_t-\operatorname{div}(rD)}{r}
                -q^{-1}\partial_x(qJ_x).
 \tag{1}
$$
The subscripts on $J$ denote components. In particular (1) retains
the entire signed horizontal flux derivative, not its absolute
value. When necessary define the quotient of a divergence by
testing against the test function divided by the positive density
on compact sets, with strip regularity permitting these tests.
Combine terms before taking factor sections. The exact identity is
$$
 \mathcal B=\partial_y J_y+U^\top C U . \tag{2}
$$
Indeed $r^{-1}\partial_x(rJ_x)=q^{-1}\partial_x(qJ_x)+U_xJ_x$
and the corresponding vertical expansion gives
$\partial_y J_y+U_yJ_y$. In particular the mixed contribution
is twice the covariance times the two score components. It is
retained inside the elliptic quadratic form.

## Hypotheses on sections

Put $w=y/\sqrt t$, $A=1+|x-x_0|^2$, $S=t|U|^2$ and let $\mu$
be the reference section in $w$. Suppose there is a function
$g(w)\ge1$, possibly depending on the section, which is Lipschitz
with constant at most $K\sqrt A$ and satisfies
$\mu(\exp(\eta g^2))\le M$ for fixed positive $\eta,M$.
For each center $z$ put $h_z=1/(\sqrt A\,g(z))$.
Fix a smooth cutoff $\chi$ equal to one on $[-1,1]$ and zero
outside $[-2,2]$. Assume uniformly in centers and sections that
$$
 \left\langle t\mathcal B(t,x,\sqrt t\,\cdot),
       \chi((\cdot-z)/h_z)^2\right\rangle\le K_0/h_z . \tag{3}
$$
The pairing uses Lebesgue measure in $w$, not $\mu$.
It suffices for example that $t\mathcal B\le C_0 A g^2$
in these coordinates since $g(w)\le g(z)+2K/g(z)$ on the
support. A possible geometry for $g$ is one plus distance to
a finite collection of section-dependent centers, if the
corresponding exponential square moment is uniform. No such
moment or residual bound is asserted to be automatic.

## Local estimate and passage to the entropy comparison

Write $j=\sqrt t J_y$ in these coordinates. By (2),
$t\mathcal B=\partial_w j+tU^\top C U$, where
$|j|\le C_1\sqrt S$ and $tU^\top C U\ge c_1 S$.
Writing $\psi=\chi((w-z)/h_z)$ and using (3) gives
$$
 c_1\int\psi^2 S\,dw\le K_0/h_z+2\int\psi\psi' j\,dw
 \le K_0/h_z+\tfrac12 c_1\int\psi^2 S\,dw+
       C\int|\psi'|^2dw .
$$
Thus $\int_{z-h_z}^{z+h_z} S\,dw\le C_2/h_z$.
This step controls both components although testing used only
one factor variable.

Tile each half-line from zero outward by consecutive intervals of
length $\theta h_z$ from the current endpoint $z$, with fixed
small $0<\theta<1$. There is no finite accumulation since $g$
is locally bounded. On each cell $I$,
$$
 \operatorname{osc}_I\log(d\mu/dw)
 \le (|I|\int_I S\,dw)^{1/2}\le\sqrt{\theta C_2}.
$$
Take $\theta$ small to bound the density ratio by two. Then
$m_I=\mu(S1_I)/\mu(I)\le2C_2/(\theta h_z^2)$
and the resistance cost of conditional score averages is
$L_I\le2|I|^2m_I\le4C_2\theta$.
Shrink $\theta$ to meet its absorption threshold and ensure
$K\theta\le1/2$. Now $g(w)\ge g(z)/2$ on the cell, so
$m_I/A\le(8C_2/\theta)g(w)^2$ there.
The exponential cell sum follows by taking parameter at most
$\eta\theta/(8C_2)$ and summing. The cited comparison gives
one-time equality and then trajectory uniqueness in law.

## What this reduction does and does not gain

The local test is one-sided and preserves cancellations among
time evolution, the drift flux and horizontal transport. It is
not an estimate obtained from global Fisher control. In fact (2)
also bounds the absolute cutoff pairing by $C/h_z$ if the
Lebesgue integral of $S$ on the doubled interval is $O(1/h_z)$,
by Cauchy-Schwarz. Thus proving (3) by estimating the right side
of (2) would be circular without an independent local bound.
The missing step is a bound on (1) from primitive data, or
another argument bypassing this test. This is an analytical
conditional result, not a Lean certificate or a resolution of
the general (H), (L), (C) problem.

[Logarithmic time comparison](LOG_TIME_FLUX.md) replaces conditional factor concentration by unconditional displacement estimates and a growth test averaged in time.

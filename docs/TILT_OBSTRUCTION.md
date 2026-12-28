# Ordinary exponential price tilts can miss a whole interval

[Gaussian windows](GAUSSIAN_WINDOWS.md) use nonconvex log weights and control the displacement from each center in slab average.

## What fails

Even with a smooth autonomous target satisfying (H), there exist
a fixed open interval $I$ and $C<\infty$ such that for every
real $\lambda$, every sufficiently small $t>0$ and $X_0=0$,
$$
 \frac{E[1_I(X_t)e^{\lambda X_t}]}{E[e^{\lambda X_t}]}
 \le C e^{-3/(2t)} .
$$
Thus even an arbitrary time-dependent probability mixture of the
[normalized tilts](NORMALIZED_TILTS.md) cannot provide a uniform,
or polynomial in time, lower density on every fixed price interval.
This is a counterexample to a proposed comparison of measures only.
It does not produce two different calibrated laws.

## Target and density

Put
$$
 \Phi(x)=x+\frac1{2(1+(x-10)^2)}-\frac1{202},\qquad
 a(t,x)=\Phi'(x)^{-2}.
$$
Then $\Phi(0)=0$ and $\Phi'=1-u/(1+u^2)^2$ at $u=x-10$.
In particular $1/2\le\Phi'\le3/2$, so the target lies between
$4/9$ and $4$ and is globally Lipschitz with bounded derivatives.
For the scalar calibrated price $dX=-a(X)dt/2+\sqrt{a(X)}dW$,
Itô gives $d\Phi(X)=dW+B(\Phi(X))dt$ with
$B(\Phi(x))=a(x)(\Phi''(x)-\Phi'(x))/2$.
Both $B,B'$ are bounded. The Brownian likelihood formula of
[the drift-corrected tilt proof](TILTED_WINGS.md) therefore yields,
uniformly on $[8,12]$ for $0<t\le1$,
$$
 c t^{-1/2}e^{-\Phi(x)^2/(2t)}\le q(t,x)
 \le C_0 t^{-1/2}e^{-\Phi(x)^2/(2t)}.
$$
Indeed the drift primitive is bounded on this compact image, the
potential $(B^2+B')/2$ is bounded globally and the change-of-variable
Jacobian is bounded above and below. Bounded price characteristics
ensure finite exponential moments for every finite tilt.

## Translation proof

At $x=10$ direct rational evaluation gives
$$
 \Phi(x)^2-\tfrac12(\Phi(x-1)^2+\Phi(x+1)^2)>3.
$$
By continuity choose $I$ around 10 inside $(9.5,10.5)$ on which
the same bound holds. Write $b(x)=\lambda x-\Phi(x)^2/(2t)$.
The affine tilt cancels exactly, giving
$$
 b(x)+3/(2t)<(b(x-1)+b(x+1))/2.
$$
Consequently the normalized density $p_\lambda$ satisfies on $I$
$$
 p_\lambda(x)\le (C_0/c)e^{-3/(2t)}
       [p_\lambda(x-1)+p_\lambda(x+1)] .
$$
Integrate and translate both terms to obtain the stated estimate,
independently of the size and sign of $\lambda$. The same proof
works for any convex log weight in place of $\lambda x$ whenever
the normalizer is finite and positive.

In particular a fixed nonnegative smooth bump of height at most
one supported in $I$ can have positive Lebesgue integral while
satisfying much stronger tilted estimates than the normalized
comparison requires. This bump is a test function, not an asserted
conditional variance of an LSV law. A proof using special evolution
properties of the variance could still be possible. For this
particular target the nonlinear spatial coordinate $\Phi$ in
the drift-corrected tilt argument already restores coverage.

## Lean scope

The module verifies slope bounds, the strict rational gap and its
persistence on a neighborhood, affine cancellation, and the
exponential and integral inequalities. The diffusion density
comparison and change of variables remain analytical.

# A scalar upper hazard bound and comparison with a growing chart derivative

In the [price quantile criterion](PRICE_QUANTILE_CHART.md)
**delete the first hypothesis**. In the second take a bounded
defect, i.e. $\epsilon=0$ after enlarging the constant for any
uniformly bounded additive error. Keep its bounded elliptic
joint setting, matched levels, mixed trace, scaled density power
input and strip assumptions. Then the one-time and trajectory
laws agree. The transformed supporting inequality remains extra.
We prove the scalar estimate separately under (H) alone.

## 1. Scalar estimate

Let $u=|x-x_0|/\sqrt t$, $b=\min(F_t(x),1-F_t(x))$ and
$h=t/(1+tu^2)$. At small times,
$$
 q(t,x)\le C b(1+u)/\sqrt h,\qquad
 0<T_t'(x)\le C\sqrt{1+tu^2}. \tag{1}
$$
The second claim follows from the first and the normal tail
comparison in the quantile note. The gain is the factor $t$
in the square of the derivative.

First smooth the scalar coefficients in space, preserving all
bounds uniformly. Write $\beta=-a/2$, $\sigma=\sqrt a$ and
$X$ for the scalar diffusion. For a smooth increasing cutoff
$f$ rising from zero to one on $[x,x+\delta]$, put
$I=[t-h,t]$. Differentiation under a bounded drift perturbation
and Girsanov give
$$
 E[f'(X_t)Z]=E[f(X_t)M],\quad
 M=\int_I \sigma(s,X_s)dW_s,\quad
 Z=\int_I a(s,X_s)e^{L_s}ds ,
$$
$$
 L_s=\int_s^t(\beta_x-\sigma_x^2/2)(v,X_v)dv
       +\int_s^t\sigma_x(v,X_v)dW_v .
$$
Indeed adding drift $\theta a1_I$ gives the variation $Z$ by
the linearized equation and likelihood derivative $M$ at zero.
Bounded spatial derivatives justify the first variation by the
usual difference quotient estimate in mean square.
For the opposite tail use $1-f$ and take absolute values.
Since $M$ is centered and has Gaussian tails at scale $\sqrt h$,
letting $\delta$ decrease to zero bounds the absolute right side
by $C b\sqrt h(1+\sqrt{\log(1/b)})\le C b\sqrt h(1+u)$.
The last inequality uses the scalar Gaussian lower bound.

To lower bound the left side take $p=1/h$ and $K>0$. Pointwise
$e^{L_s}\ge e^{-K}(1-e^{-pK}e^{-pL_s})$.
Under the exponential tilt by $-p\sigma_x$ on $[s,t]$ the
scalar drift is bounded by $C(1+p)$ and the variance is unchanged.
The endpoint smoothing estimate in [linear excess](LINEAR_EXCESS.md)
on the final $c h^2$ units gives a density bound $C/h$ under
this tilt, uniformly in $s$. The deterministic exponential
correction is bounded by $\exp(C/h)$ since $p^2h=1/h$.
Thus $E[f'(X_t)e^{-pL_s}]\le C h^{-1}\exp(C/h)$.
Using the ellipticity lower bound before applying the pointwise
inequality, then sending $\delta$ to zero, gives
$$
 \liminf E[f'(X_t)Z]\ge c e^{-K}h
       [q(t,x)-C h^{-1}\exp((C-K)/h)] .
$$
The bracket dominates $q(t,x)/2$ for a fixed sufficiently
large $K$, since $q(t,x)\ge c t^{-1/2}\exp(-C_1u^2)$
and $1/h=1/t+u^2$. Combining the estimates proves (1).
For spatially Lipschitz coefficients pass through the smooth
approximations by weak convergence, integrating the density
inequality against compactly supported nonnegative tests.
The distribution functions converge at every point by absence
of atoms. This gives the bound almost everywhere, sufficient here.

## 2. Transfer to the original coordinates

The second hypothesis with bounded defect gives, exactly as in
the quantile note, a constant $C$ and $\eta>0$ with
$$
 R\exp\{\eta S/(1+tu^2)\}\le C,\qquad
 S=t|\nabla_{x,y}\log R|^2 .
$$
Indeed only the price component picks up $T_t'$. In particular
the reference mean satisfies $\sqrt t|n_x|\le C(1+\sqrt t u)$
by differentiation. This implies the local scaled derivative
estimate (2) of [local regularity](LOCAL_REFERENCE.md), since
on the scaled slab $u\le C D$ locally. Thus the local reference
lower bound and the forward estimate of
[Gaussian tilting](LOCAL_GAUSSIAN_TILT.md) apply. If entropy
is positive somewhere then $y=1+\log(1/E)\ge c t^{-1/13}$
near zero.

## 3. Paying for the derivative under the entropy measure

Let $F=\mathrm{KL}(P\Vert R)$ and
$N(t)=\int q\exp(\delta F)$ for sufficiently small fixed $\delta$.
Its averages on dyadic time slabs are bounded. Indeed conditional
Jensen gives $N\le\int p(p/r)^\delta$ for joint densities $p,r$.
In scaled slab coordinates the ratio is unchanged and the
reference density is bounded below by $c\exp(-C D^2)$ with
$D$ one plus distance to the nearest scaled starting label.
Cauchy-Schwarz for the space-time competitor measure bounds the
slab average by a constant times
$$
 \left(\int p_s^{1+2\delta}\right)^{1/2}
 \left(\int p_s e^{2C\delta D^2}\right)^{1/2}.
$$
Here $p_s$ is the scaled competitor density on $[1,2]$.
The first integral uses the scaled $L^{3/2}$ hypothesis and
the second uses Gaussian displacement from bounded characteristics
and finite labels. In particular $\log(1+N)$ is integrable in
ordinary time.

The entropy variational inequality gives
$(P+R)(S)\le C(1+tu^2)(1+F)$.
Since $H^2\le\min(F,2)$, the score cost of
[reference comparison](REFERENCE_SCORE_FORM.md) is bounded by
$$
 \int q H^2 K^2\le C E/t+C\int q F u^2 .
$$
For small fixed $\zeta>0$, Cauchy-Schwarz and the Gaussian
price tail give $\int q F e^{\zeta u^2}\le C\sqrt N$.
Jensen under $qF/E$ therefore yields
$\int q F u^2\le C E(y+\log(1+N))$.
The full scalar form comparison now gives
$$
 -y'\le C/t+C(y+\log(1+N))+C b_0(t)(1+t^{1/4}y^{1/4})
$$
with $b_0$ integrable. The coefficient of $y$ is integrable
after using $y^{1/4}\le y$. Backward Grönwall yields
$y(t)\le C(1+|\log t|)$, contradicting the forward estimate.
The retained fixed-coefficient strip comparison and continuity
then identify trajectories in law.

This does not prove a uniformly Lipschitz quantile chart, nor
does it derive the transformed joint supporting inequality from
the primitive data. Unbounded and degenerate joint coefficients
remain outside this comparison. The proof is analytical without
Lean verification.

[Conditional score averages](CONDITIONAL_SCORE_CELLS.md) replace transformed curvature by interval estimates with a Fisher remainder.

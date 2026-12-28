# Lyapunov-weighted relative entropy and the tilted metric

## Pointwise transfer using the V5 powers

Use $U,R$ of the potential assumption, with $R\ge U\ge1$.
At a fixed price and time let $P_1,P_2$ be the two conditional
factor laws, $m_i=P_i(V)$ finite and positive, and $Q_i=VP_i/m_i$.
Write $H^2$ for the squared Hellinger distance of the original
sections and $H_Q^2$ for that of the tilted sections, with no
factor one half. Define
$$
 M=\max(m_1,m_2),\qquad B_*=\min_i P_i(R),\qquad
 W_R=\int R(\sqrt{P_1}-\sqrt{P_2})^2 .
$$
For each allowed power $\beta>1$ and every $\epsilon>0$,
$$
 H_Q^2\le\epsilon W_R+
 [C_{\epsilon,\beta}+4B_\beta^{1/\beta} B_*^{1/\beta}]H^2 .
 \tag{1}
$$
This replaces the fractional power of the difference from
[the two-metric calculation](TILTED_PAIR.md) by an absorbable
weighted difference and a linear term with a price-dependent cost.

Indeed normalization by the larger norm gives
$H_Q^2\le 4\int (V/M)(\sqrt{P_1}-\sqrt{P_2})^2$.
For either index $i$, Jensen in an independent draw gives
$$
 (V(y)/M)^\beta\le
 \int (V(y)/V(z))^\beta P_i(dz)
 \le B_\beta(R(y)+P_i(R)).
$$
The gap in the V5 denominator is at most one. Minimize over $i$,
use subadditivity of the power $1/\beta$, and absorb
$4 B_\beta^{1/\beta} R^{1/\beta}\le\epsilon R+C_{\epsilon,\beta}$.
As usual assume the primitive section inequalities hold almost
everywhere for the conditional laws.

There is an alternative cost. If the multiplier is normalized
by a price-dependent scale $c$ as in V5 and
$V(y)/c\le C(1+R(y))^{1/\beta}$, use instead
$C'_{\epsilon,\beta}(1+(c/M)^{\beta/(\beta-1)})$ as the entire
coefficient of $H^2$. The growth bound follows on positive
time horizons by averaging the ratio-power bound over the
fixed reference segment using the geometric mean and a uniform
bound for $R$ there, as supplied by the potential envelope.
In particular a uniform lower bound for $M/c$ would suffice
for this transfer. Such a bound is extra.

## Where the weighted dissipation occurs

This part is a positive-strip calculation. Assume positive smooth
joint densities $p,r$ with common price marginal $q$, satisfying
the two forward equations, and sufficient integrability and
vanishing cutoff errors for all identities below. In particular
the weighted entropies, production terms and integrations by
parts must be justified. These assumptions are not inferred from
weak existence. Let $f=p/r$, $\Psi(f)=f\log f-f+1$,
$g=\nabla\log f$, and define
$$
 E_U=\iint U r\Psi(f),\quad D_R=\iint R r\Psi(f),\quad
 I_U=\iint U p\,g^\top A_1g .
$$
Here $A_i$ is the joint covariance matrix, with price entry
$a_i=aV/m_i$, common factor entry $\eta^2$ and mixed entry
$c_i=\rho\eta\sqrt{a_i}$. Let $\Delta a=a_1-a_2$,
$\Delta c=c_1-c_2$, and write $\mathcal L_i$ for the log-price
generator with price drift $-a_i/2$ and common factor drift.

Use $\mathcal L_1$ on both densities first. The remaining
term in the equation of $r$ pairs with $U(1-f)$. Since
$(\mathcal L_1-\mathcal L_2)U=0$, the result is
$$
 E_U'=\iint r\Psi(f)(\partial_t+\mathcal L_1)U
       -I_U/2+\iint r(\mathcal L_1-\mathcal L_2)(Uf).
$$
The common-generator identity follows by the chain rule, since
terms containing $\nabla U$ times the first derivatives of
$\log f$ and $1-f$ cancel. For the last term use
$$
 2(\mathcal L_1-\mathcal L_2)(Uf)
 =U\Delta a(f_{xx}-f_x)+2\Delta c\,\partial_y(U f_x).
$$
Integrate the price second derivative once in price and the
mixed term once in factor **before** expanding the derivative
of the weight. The last integral becomes
$\tfrac12\iint U p\,g_x J$ with
$$
 J=-\Delta a-r^{-1}\partial_x(r\Delta a)
                -2r^{-1}\partial_y(r\Delta c).
$$
There is no remaining derivative of $U$ in this mismatch.
By completion of the square
$g^\top A_1g\ge a_1(1-\rho^2)g_x^2$. Thus (L) yields
$$
 E_U'+D_R+I_U/4\le C E_U+\mathcal M/4,\qquad
 \mathcal M=\iint U p\,\frac{J^2}{a_1(1-\rho^2)}. \tag{2}
$$
No uniform gap was used in this algebra, but the mismatch
integral may be large or infinite. In particular it contains
a derivative of the difference of the calibration quotients.

## Combining the estimates

Since $(\sqrt f-1)^2\le\Psi(f)$, the common price marginal
gives $\int q W_R\le D_R$. Put
$T=\int q H_Q^2$ and $S=\int q B_*^{1/\beta}H^2$.
With $\epsilon=1/2$ in (1),
$$
 E_U'+D_R/2+I_U/4+T
 \le C_\beta E_U+4B_\beta^{1/\beta}S+\mathcal M/4 .
$$
More generally an arbitrary fixed multiple of $T$ can be placed
on the left by decreasing $\epsilon$. This controls the metric
needed for the nonlinear correction in price measure. The
occupation measure of weighted thresholds is a different measure.

For example, if $S\le b(t)E_U$ and
$\mathcal M\le b(t)E_U+D_R+I_U/2$ with $b$ integrable and
$E_U$ tending to zero along an initial sequence, Grönwall gives
equality of the one-time densities. Identification of trajectory
laws additionally requires uniqueness for the resulting fixed
coefficients on positive strips and continuity at the initial
date. The displayed bounds and weighted trace are not proved
here. They express precisely why this is not nonlinear uniqueness
under the three primitive assumptions.

## A limitation of pointwise absorption

The conditional cost in (1) cannot simply be dropped on the
basis of ratio powers. On three factor sites take
$V=(\delta,1,1)$, $R=(\delta^{-\beta},1,1)$ and laws
$$
 P_1=(1-3\delta,\delta,2\delta),\qquad
 P_2=(1-3\delta,2\delta,\delta),\qquad 0<\delta<1/4 .
$$
The pairwise ratio-power bound holds with constant one and gap
one. The common mean is $\delta(4-3\delta)$. The entire difference
is on the two high sites, so
$$
 W_R=H^2=2(\sqrt2-1)^2\delta,\qquad
 H_Q^2=H^2/[\delta(4-3\delta)] .
$$
Even the relative entropy weighted by $R$ is only $\delta\log2$.
This works for every fixed $\beta>1$. To keep the integrated
potential bounded, use these sections on a price set of mass
$\delta^\beta$ and identical laws supported on the two high sites
elsewhere. The integrated ratio of the tilted difference to the
weighted entropy still diverges like $1/\delta$. Thus a global
first moment of the potential by itself cannot yield a uniform
linear metric transfer. This is a section-level obstruction only,
not a pair of solutions of the calibrated equations.

These are analytical calculations. They have not been checked in Lean.

[Factor primitive transfer](FACTOR_PRIMITIVE.md) uses factor dissipation instead of the conditional inverse mean cost.

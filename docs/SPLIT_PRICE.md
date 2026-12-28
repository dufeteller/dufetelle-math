# Two price primitives and one stronger boundary weight

This note strengthens [Euler boundary comparison](EULER_BOUNDARY.md).
It does not assume a lower bound on the competing conditional mean,
an exponential factor moment or a uniform conditional upper moment
of order greater than one.

[The critical first weight](PHYSICAL_INVERSE.md) further weakens the reference condition to a physical inverse moment.

## Theorem

Use the target (H), common initial law with $X_0=x_0$, positive
factor, $V=Y$ up to common scaling, autonomous affine square-root
coefficients and $\rho(t,x)$ from that note. Thus
$d=g(t)y$, $2b=g(t)\nu(t)-2\theta(t)y$ with bounded coefficients,
$g$ bounded below by a positive constant, $\nu\ge\nu_*>1$ and
$|\rho|\le\kappa<1$. Assume for both solutions
$$
 \sup_t E(Y_t^{-p_0}+Y_t^2)<\infty\qquad(p_0>1).
$$
Keep the same locally Lipschitz scale $B(t,x)\ge b_*>0$ with bounded
logarithmic derivatives and uniform polynomial price ratios in both
directions. For the second solution only, assume that the conditional
law $P_2$ of $v=Y/B$ given price has $E_{P_2}v^{-\alpha}\le K$
for some $\alpha>0$ uniformly almost everywhere, and that its CDF
$C$ after weighting by $\max(1,v)$ and renormalizing satisfies
$$
 \int_0^1 C^2\,dv/v+\int_1^\infty(1-C)^2\,dv/v\le1-\delta
 \qquad(\delta>0).
$$
Then the calibrated solutions have the same continuous path law.

The strict test bounds the reference mean $n=E_{P_2}v$ above and
away from zero by the [moving price argument](MOVING_PRICE_WEIGHT.md).
The physical mean $Bn$ need not be bounded. No normalized moment
condition on the competing section is imposed. The reference assumptions
have not been proved for general HLC data.

## Price reserve with only a reference inverse moment

Keep the notation $F,J,q,m,n,S$ of the Euler note, so $M_1=Bm$,
$S=n-m$, and write $\int_x$ for integration with $e^x dx$.
Choose $1<k_1<k$ as there, additionally $k<3/2$. Let
$w=\max((B/y)^{2k_1},1)$, $P=\int w FJ\,dy$ and
$\mathcal P=\int_x P$. In the [logarithmic square](LOG_CORRELATION.md)
the upper coefficient is $K=-(1-G)$ above the cut, with $G$ the
reference tilted CDF. Its $L^2(d\log v)$ norm is uniformly bounded
by the strict test and the bounds on $n$. This part is independent
of $k_1$ and has total variation at most one. Below the cut the
reference inverse moment still gives all the uniform exponential bounds.
Thus the trace reserve persists by the same continuity proof. In
particular, writing $d_0$ for the ordinary conditional CDF difference,
$$
 P\ge c(a q^2 B/m)
 \left[S^2+\int_0^\infty \max(v^{-2k_1},1)v d_0^2\,dv\right].
$$
The exact principal square still has coefficient one.
The [lower flux estimate](MOVING_CORRELATION.md) gives
$\int_{y<B}wJ^2\,dy\le C P$. Its proof uses only the reference
inverse moment and bounds on $n$. In the mixed correction we need
only $\int v\sqrt w\,dP_2$ with $w$ evaluated at $Bv$, finite
uniformly by $n$ and the inverse moment. The term $K$ multiplying
the test without a derivative can be paired by $L^2$ directly.
In particular no $L^1$ bound on the upper log tail is needed.

## Splitting the original comparison

For $j=1,\lambda$ write $R_j=(\partial_x+j)^{-1}$,
$D_j=I-j R_j$, $U_j=R_j F$. Set $w_0=w-1$. Use the energy
$$
 E_1=\int_x\int (U_1^2+w_0 U_\lambda^2)\,dy .
$$
Thus the large resolvent parameter acts only below the cut.
At each $y$, $U_\lambda=U_1-(\lambda-1)R_\lambda U_1$ and
$U_1=U_\lambda+(\lambda-1)R_1 U_\lambda$.
In particular $\|U_\lambda\|_{L^2_x(e^x)}\le2\|U_1\|_{L^2_x(e^x)}$
by convolution with kernel of conjugated mass $1/(\lambda-1/2)$.
The same is true after log factor differentiation.
Consequently $E_1$ controls $\int_x\int wU_\lambda^2\,dy$.

Test the two primitive equations with $U_1,w_0 U_\lambda$ in
the exponential price measure. The combined price term is
$$
 -\mathcal P+\lambda(\lambda-1)\int_x\int w_0 U_\lambda R_\lambda J\,dy
 -\int_x\int w_x U_\lambda J\,dy .
$$
The last two terms cost $\epsilon\mathcal P+C_{\lambda,\epsilon}E_1$
by the lower flux estimate. For the resolvent use $w_0\le w1_{y<B}$,
but the price convolution need not preserve this support. More precisely
use $w_0\le (B/y)^{2k_1}$ **on the output**. For the input on $y<B$
the same power is controlled by the lower flux estimate. On $y\ge B$
we need the following additional decaying bound,
$$
 \int_{y\ge B}(B/y)^{2k_1}J^2\,dy\le C P.
$$
If $m$ is small use $|J|\le Cq$ and the mean separation.
Otherwise in normalized units use
$m e=v d_0+U_0-S(1-G)$ for the tilted difference $e$, where
$U_0(v)=\int_v^\infty d_0$. As in the
[price feedback note](PRICE_FEEDBACK.md),
$|U_0(v)|^2\le C(1+\log v)(S^2+\int Wv d_0^2)$
with $W=\max(v^{-2k_1},1)$. Integrate against $v^{-2k_1}$,
using $v^{2-2k_1}\le v$ for $v\ge1$. This proves the bound, so
polynomial price ratios and Young apply on the full input.
The weight time derivative costs $CE_1$.

Write $r=\log y$ and set
$$
 D_1=\int_x\int g(|(U_1)_r|^2+w_0|(U_\lambda)_r|^2)\,dr,\qquad
 L_1=\int_x\int (U_1^2+w U_\lambda^2)\,dr .
$$
Radial diffusion contributes $-D_1$ up to
$\epsilon D_1+C_\epsilon L_1$: the derivative of $w_0$ costs at
most $2k_1 w$, and the derivative comparison above controls the
missing unweighted part. Integrate the drift by parts in $r$.
The constant drift costs $C L_1$, the linear drift $C E_1$.
There is no interface term since $w_0$ is continuous.

For the mixed term the single log test of the original proof is replaced by
$$
 T_0=w^{-1/2}\big[D_{(1)}^\dagger U_1+
                      D_\lambda^\dagger(w_0 U_\lambda)\big],
$$
where the first adjoint means that of $I-R_1$ in the exponential
price measure, not the scalar dissipation. For any fixed $\zeta>0$
choose $\lambda$ large enough that $D_\lambda$ contracts in
$e^x(w_0+\zeta)dx$ by the bounded logarithmic derivative of this
strictly positive weight. Its adjoint therefore contracts in
$e^x/(w_0+\zeta)$. The first adjoint contracts with weight $e^x$.
For any inputs $A,H$ the pointwise inequality
$$
 |A+H|^2/w\le(1+\zeta)(|A|^2+|H|^2/(w_0+\zeta))
$$
follows by weighted Cauchy-Schwarz. Thus the principal part of
$(T_0)_r$ has squared norm with weight $g e^x dx\,dr$ at most
$(1+\zeta)D_1$, since $w_0^2/(w_0+\zeta)\le w_0$.
The terms differentiating the weights cost $C_\zeta\sqrt{L_1}$ in
norm by $w/(w_0+\zeta)\le\max(1,1/\zeta)$, and
$\|T_0\|_2\le C_\zeta\sqrt{L_1}$.

Now apply the exact principal mixed square and the log trace bound
as in the Euler note. The leading cost is at most
$2\kappa\sqrt{(1+\zeta)\mathcal P D_1}$.
All other terms cost an arbitrarily small fraction of $\mathcal P+D_1$
plus $C L_1$. Choose $(1+\zeta)\kappa^2<1$. This gives
$$
 E_1'+c_1(\mathcal P+D_1)\le C_1 L_1+C E_1 .
$$

## The stronger energy with no competing-mean bound

Use the Euler transform $T$ of the previous note, $H=TF$,
$G=TU_\lambda$, $w_2=B^{2k_1}y^{-2k}$ and $E_2=\int_x\int w_2G^2 dy$.
Retain its reserves $X_2^2,Y_2^2$. The correction from the reference
tilt satisfies at each section
$$
 (M_1/a)\int w_2 J_c^2\,dy/y\le C P .
$$
This follows exactly as before without any lower bound on $m$:
the left side costs $C a q^2 B^{1+2k_1-2k} S^2/m$.
Only this version is used for the principal pairing. The mixed correction
bound there also needs no lower bound on $m$.

For the price remainder use $h=\min(1,B/y)$ and prove
$$
 \int_x\int w_2 h (TJ)^2\,dy\le C(X_2^2+\mathcal P).
$$
When $m$ is bounded below the previous $B/y$ estimate applies.
When $m$ is small the competing tilted CDF in normalized units is
bounded by $\min(1,v/m)$ and the reference one by $\min(1,v/n)$.
Since $1<k<3/2$, integration below and above $m$ gives
$\int_0^\infty v^{-2k}e(v)^2dv\le C m^{1-2k}$.
The Euler transform is bounded in this norm by the exponential
kernel with shift $k-1/2$. Dropping $h\le1$, the section cost is
therefore at most $C a^2 q^2 B^{1+2k_1-2k}m^{1-2k}$.

On $4m\le v\le8m$, $d_0\ge1/2$ for all sufficiently small $m$
by the same inverse-moment and Markov argument as in the lower
flux estimate. Hence $\int v^{1-2k}d_0^2dv\ge c_k m^{2-2k}$.
The inverse $T^{-1}$ is bounded in this norm with shift $k-1>0$.
The section of $X_2^2$ is thus at least
$c a q^2 B^{1+2k_1-2k}m^{1-2k}$, paying exactly the cost above.
Finally $w_2/h\le C(w+w_2)$, so the companion norm of $G$ is
controlled by $E_1+E_2$ since $T$ is bounded in $L^2(w\,dy)$
by treating the constant and power weights separately. For the
constant weight the conjugated kernel has decay $p-1/2>0$.
The weight $w_2 h$ has polynomial price ratios, so the resolvent
estimate follows on the whole line before any pointwise case split
on its output. We obtain
$$
 E_2'+c_2(X_2^2+Y_2^2)\le C_2\mathcal P+C(E_1+E_2).
$$

## Closure and traces

For $0<d<\inf B$, on $y<d$ the weighted inverse of $T$ gives
control of $wU_\lambda^2$ in $dr$ by $C d^{2(k-k_1)}Y_2^2$
after integration. The unweighted $U_1$ term there is controlled
by $U_\lambda$ via the reverse price identity at fixed $y$.
Outside that region $dr\le dy/d$. Thus
$L_1\le C d^{2(k-k_1)}Y_2^2+C_d E_1$.
Take a small multiple of the second inequality and then small $d$.
Gronwall closes directly, with no exponential tail estimate.

The localization and trace arguments are those in the Euler note.
For clarity, $U_1$ in the first energy refers to the **nonlinear**
difference with zero mass. Thus the upper square estimates use
$\int|F|dx\le C y^{-2}$ and Holder as in the moving correlation
note, giving integrable physical tails. All new weights are polynomial
in price, and the same estimates apply. For the preliminary gradient bound test directly with the sum of
the two energies on compact factor strips, using the same squared
log cutoff for both. Remove the price cutoff first. The derivative
comparison at fixed $y$ then applies also with the log cutoff.
Terms differentiating that cutoff cost a small derivative fraction
plus a constant times $L_1$, using cutoffs with uniformly bounded
first derivatives. In this preliminary step a finite large multiple
of the already integrable full pressure is harmless. The norm
$L_1$ is finite before this step by the lower and upper estimates
with $2k_1-1<p'<p_0$. Absorb the derivative fractions and exhaust
the strips. With the resulting global gradient bound, cutoff errors
vanish by Cauchy-Schwarz on the escaping strips. The stronger energy is justified by the capped
flux estimate and the original local trace proof.
The fixed-denominator restart is unchanged from the Euler note
and uses the stronger transform alone. It identifies all path laws.

SplitPrice contains scalar algebra only. The estimates, energy
identities and path-law conclusion are analytic. The remaining scale
and signed reference conditions and the affine coefficient restrictions
are not consequences established here of the general existence theorem.

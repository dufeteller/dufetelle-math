# Centering the Gaussian flux leaves a fourth-power Hellinger error

Retain the hypotheses and notation of [Gaussian principal fluxes](GAUSSIAN_CALIBRATED_FLUX.md).
At a fixed base price $l$, let $f_h(z)$ be the factor-only Gaussian
smoothing at width $r$ of the slice at $l-h$, and let $E$ average
$h$ under $k_r$. Put
$$
 g=E f_h,\quad \kappa=-h/r^2,\quad gX=E(\kappa f_h),\qquad
 N_h=\int V(l,z) f_h(z)dz,\quad M=E N_h,\quad
 D_h^2=\int(\sqrt{f_h}-\sqrt g)^2 dz .
$$
All norms here concern factor probability densities. Define
$$
 \mathcal E_r=E[\kappa^2 |N_h-M|^2 D_h^2].
$$
Then the principal dissipation in the parent equation satisfies
$$
 \mathcal D_r(l)\ge c I_r(l)-K(1+\mathcal E_r),\qquad
 \mathcal E_r\le K E[\kappa^2 D_h^4]. \tag{1}
$$
In particular the whole scalar derivative of the smoothed mean
does not have to be estimated as a forcing term. The coefficient
$K$ is independent of the contrast scale of the densities, but
still depends on the fixed ellipticity bounds and correlation gap.

## 1. Extract the common linear correction

Set $\widehat v=a(l)V(l,z)/M$ and
$$
 \mu=E[\kappa(N_h-M)]/M=\int V(l,z)gX\,dz/M .
$$
For $\beta=1,1/2$, respectively, write $A=v,s\sqrt v$ and
$\widehat A=\widehat v,s\sqrt{\widehat v}$. We claim
$$
 \partial_l P_r(Af)=\widehat A g(X-\beta\mu)+e_\beta,\qquad
 \int e_\beta^2/g\le K(1+\mathcal E_r). \tag{2}
$$
First replace the spatial coefficients under the differentiated
Gaussian by their values at $(l,z)$ and the original denominator
$n(l-h)$ by $N_h$. The denominator difference is at most
$K(|h|+r)$ by Lipschitz continuity of $V$. With factor shift $j$,
the coefficient error is bounded by $K(|h|+|j|+r)$.
The parent kernel Cauchy–Schwarz estimate therefore costs at most
$K$ in squared norm with weight $1/g$. The expression left is
$\widehat A E[\kappa (M/N_h)^\beta f_h]$.

Uniform positivity permits Taylor expansion
$(M/N_h)^\beta=1-\beta(N_h-M)/M+O(|N_h-M|^2)$.
The linear term uses the exact splitting
$$
 E[\kappa(N_h-M) f_h]=M\mu g+E[\kappa(N_h-M)(f_h-g)] .
$$
For the remainder of this splitting factor the difference of squares.
Since $E(\sqrt{f_h}+\sqrt g)^2\le4g$ pointwise, Cauchy–Schwarz
gives
$$
 \int |E[\kappa(N_h-M)(f_h-g)]|^2/g\le4\mathcal E_r .
$$
The Taylor remainder has squared norm at most
$K E[\kappa^2|N_h-M|^4]$ by Cauchy–Schwarz against $f_h$.
Now $|N_h-M|\le2\|V\|_\infty D_h$, proving (2) and the second
inequality of (1).

## 2. Keep the correlation term until after centering

Write $Z=X-\mu$. Since $\int \widehat v g Z=0$ and $\int g X=0$,
$$
 \int \widehat v g XZ=\int\widehat v g Z^2,\qquad
 \int g Z^2=\int g X^2+\mu^2.
$$
The mixed flux in (2) contains $Z+\mu/2$. Its remaining scalar
term is bounded by $K|\mu|$ because
$\int s\sqrt{\widehat v}\,gY=-\int (s\sqrt{\widehat v})_z g$.
This integration by parts is valid by cutoff and the bounded first
factor derivatives. The factor flux is $s^2gY$ up to a bounded
weighted error by the parent proof. Thus the coercive form in
$(Z,Y)$ absorbs the scalar term and all errors by Young, giving
(1). No derivative of the unsmoothed profile is used.

## 3. Consequences and scale limitation

If, for example, $D_h\le K(|h|+r)^\gamma$ uniformly, then the
new error is $O(r^{4\gamma-2})$. An exponent $1/2$ suffices for
bounded principal error. A sufficient raw condition for this
example is a uniform Hellinger modulus of exponent $\gamma$ in
price for the unsmoothed slices: use contraction under factor
convolution and joint convexity of squared Hellinger distance to
compare $f_h$ with the mixture $g$. This example is not assumed
in (1).

There is also a local vanishing statement for the denominator
defect without a uniform modulus. Suppose $n_l$ is locally in
space-time $L^2$ on positive strips. Then $\mathcal E_r\to0$
in local space-time $L^1$. Indeed, at almost every date and price
the slice is an $L^1_z$ Lebesgue point in price. For fixed $A$,
$E[1_{|h|\le Ar}D_h^2]\to0$ by factor convolution contraction,
comparison to the convolved center slice and Gaussian tails.
At the same points take a Lebesgue point of $|n_l|^2$.
On $|h|\le Ar$, $|N_h-M|\le K_A(l)r$ uniformly for small $r$
by the fundamental theorem, the denominator replacement above
and Gaussian averaging. Here one uses
$|n(l-h)-n(l)|\le K(l)|h|$ for sufficiently small shifts,
and boundedness beyond. For the tail $|h|>Ar$ the same local
linear bound gives a Gaussian polynomial tail after scaling,
while shifts beyond the fixed neighborhood give an exponentially
small contribution. This proves pointwise convergence by letting
$A$ grow. For uniform integrability on a compact rectangle,
$\mathcal E_r\le K(1+O_r)$ by the denominator replacement and
$D_h^2\le2$. The parent bound on $O_r$ applies locally by cutting
off $n$ on a larger price interval, with exponentially small
error on the compact rectangle from bounded exterior values.
The Gaussian averages of the resulting squared derivative converge
in space-time $L^1$, proving uniform integrability and the claim.

Local convergence alone gives no uniform rate when the price center
escapes or the date approaches zero. Neither the bounded spatial
coefficient errors nor the scalar, temporal and cutoff terms of the
full entropy equation have been eliminated. This does not establish
the single-resolution Fisher test under (H), (L), (C). No Lean
verification is claimed.

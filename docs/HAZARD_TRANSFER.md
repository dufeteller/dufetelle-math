# Returning Gaussian windows to Lebesgue measure under (H)

[The reciprocal-tail test](RECIPROCAL_TAIL.md) gives a quantitative rate and controls the radius dependence.

## Result

In the bounded real-factor setting of [Gaussian windows](GAUSSIAN_WINDOWS.md)
with the same smooth multiplier, take any target (H) and any fixed
compact price interval away from the initial price. In outward
coordinates $x=e(X^{\rm orig}-x_0)$, $e=\pm1$, write $I=[a_*,b_*]$
with $0<a_*<b_*$. Then
$$
 \lim_{s\downarrow0}\fint_s^{2s}\int_I D(t,x)\,dx\,dt=0,
 \qquad D=\operatorname{Var}(V\mid X)/E[V\mid X].
$$
There is **no spatial modulus of the conditional moments** in this
estimate. It is local in price. It does not bound the supremum of
the variance, or by itself imply law uniqueness.

## 1. Windows of fixed multiple of the time scale

In the previous window proof replace $\sigma=s^{3/4}$ by
$\sigma=A s$, $v=\sigma^2$, keeping $A$ fixed and sufficiently
large as $s$ decreases. Write brackets for the normalized Gaussian
window at center $y$ and an overbar for uniform time and center
average. All constants in the following limsup are independent of
$A$ above the threshold:
$$
 \limsup_{s\downarrow0}\overline{\langle D\rangle}\le C_I/A,\qquad
 \overline{\langle (X-y)^2/s^2\rangle}\le C_I A^4 .
$$
Indeed the lower bound on $Z$ is still $e^{-C_I/s}$ since
$s/v\le1/s$. The tail error in convolution is negligible for
each fixed $A$ as $s\to0$, and $2(C_I s)^2/v\le1/8$ once
$A$ is large. Thus the same lower score bound and averaged
second moment apply. The previous production estimate multiplied
by $s^2$ costs $C_I(1/A+1/A^2+\sqrt s+s)$, as claimed.
The order of limits here is essential.

## 2. A spatial dissipation estimate for the scalar price law

Write $Q(t,x)=\Pr(X_t>x)$ and $q=-Q_x$ for the outward density.
In scaled time $\theta=t/s$ define
$$
 r(\theta,x)=s q(s\theta,x)/Q(s\theta,x),\qquad h=(1+r)^{-1}.
$$
Work on a slightly larger compact interval in the positive ray.
Throughout $1\le\theta\le2$, $r\ge c_I>0$ a.e. by the
[tail-to-density estimate](LINEAR_EXCESS.md), and $\int r\,dx\le C_I$
by integrating $-s(\log Q)_x$ and using the lower price tail
$Q\ge e^{-C_I/s}$ from the time-changed Brownian displacement bound.
The price forward equation gives, with spatial derivatives in the
outward coordinate, $a=a(s\theta,x_0+ex)$ and $b=a_x+ea$,
$$
 2r_\theta=\partial_x(s a r_x+s b r-a r^2).
$$
Indeed $2Q_t=-(a q)_x-ea q$ and one differentiates the logarithm
of $Q$ before changing time.

Here is a regularity justification for each fixed $s>0$. The
endpoint smoothing argument of the tail-to-density note bounds
$q$ on positive strips. Spatially mollify its forward equation.
The difference $(aq)_{\epsilon,x}-a q_{\epsilon,x}$ is bounded
there by $C\|q\|_\infty$ using the Lipschitz bound and the first
absolute moment of the differentiated mollifier. Hence testing by
the smoothed density with compact space and time cutoffs gives a
local $L^2$ bound on its spatial derivative by ellipticity and
Young. Passing to the limit gives $q_x\in L^2_{\rm loc}$ and
$Q_t\in L^2_{\rm loc}$ by the displayed tail equation (integrate
the forward equation using a bounded primitive of the compact test).
On compact rectangles $Q$ is bounded below for fixed $s$, so $r$
is bounded, locally in $L^2(H^1)$ with time derivative locally in
$L^2(H^{-1})$. The following entropy test is legitimate by time
regularization on a slightly larger strip: mollified $r$ converges
strongly in spatial $H^1$ in time mean square, and the composed
test gradients converge strongly by bounded continuous derivatives
and dominated convergence along a subsequence.

Test by $\chi^2\phi'(r)$ with $\phi(r)=1/(1+r)$ and $\chi$ a
smooth compact spatial cutoff equal to one on the desired interval.
The principal term controls $s\int\chi^2 r_x^2/(1+r)^3$.
The quadratic transport against the differentiated entropy is
$\chi^2 a\partial_x P(r)$ up to sign, where
$P(0)=0$ and $P'(r)=2r^2/(1+r)^3\le2$. Integrate by parts
and use the uniform spatial $L^1$ bound on $r$. The transport
against the cutoff is bounded because $r^2|\phi'|\le1$.
Young absorbs the two terms with $s b r\phi'' r_x$ and
$s a\chi\chi'\phi' r_x$ at bounded cost since $r^2\phi''$
and $(\phi')^2/\phi''$ are bounded. The remaining cutoff and time
endpoint terms are bounded. Thus
$$
 s\int_1^2\int_I |h_x|^2\,dx\,d\theta\le C_I .
$$
The same estimate holds on any fixed slightly enlarged interval.

## 3. Identification of the local posterior

For every fixed $M$, the integral over $\theta,y$ of
$\sup_{|u|\le M}|h(\theta,y+su)-h(\theta,y)|^2$
is $O_I(M^2 s)$ by the spatial fundamental theorem, Cauchy-Schwarz
and Fubini. Thus the corresponding supremum for $r$ tends to zero
in measure: first exclude $r(\theta,y)>K$ at cost $C_I/K$,
then use uniform continuity of the inverse on
$h\ge1/(2+2K)$, then let $K$ grow. Use spatially continuous
representatives for a.e. scaled time.

Since $q=rQ/s$, the exact price density ratio satisfies
$$
 \frac{q(s\theta,y+su)}{q(s\theta,y)}
 =\frac{r(\theta,y+su)}{r(\theta,y)}
   \exp\left(-\int_0^u r(\theta,y+sv)dv\right).
$$
On every bounded $u$ interval its log differs from $-u r(\theta,y)$
by a quantity tending uniformly in $u$ to zero in measure over
$\theta,y$, using the lower bound on $r$.
Consequently the window law of $u=(X-y)/s$ is close in averaged
total variation to the normal density
$$
 k_{r(\theta,y)}(u)=
 (2\pi A^2)^{-1/2}\exp(-(u+A^2 r(\theta,y))^2/(2A^2)).
$$
To justify normalization, condition both laws on $|u|\le M$.
The uniform log-ratio estimate up to an additive constant gives
convergence in measure of these conditional total variations and
hence convergence in average by boundedness. The omitted window
tails cost at most $C_I A^4/M^2$ in average by step 1. The
normal tails are uniformly small in average as $M$ increases by
first truncating $r$ with its uniform $L^1$ bound. This proves
the assertion for each fixed $A$.

## 4. Cancellation by translation

For any uniformly bounded measurable $f_s(\theta,x)$, including
the possibly oscillating conditional variance ratio, the preceding
step allows us to replace its window expectation by
$\int k_{r(\theta,y)}(u)f_s(\theta,y+su)du$ in the average.
Truncate to $|u|\le M$ as above. Replace $r(\theta,y)$ in the
kernel by $r(\theta,y+su)$ at vanishing integrated cost by the
same translation estimate and boundedness of the normal density.
Changing variables $x=y+su$ now leaves only the shifted endpoints
of $I$, of total cost $O_{A,M}(s)$. Removing the truncation
by the normal tail estimate proves
$$
 \overline{\langle f_s(\theta,X)\rangle}
 -\fint_1^2\fint_I f_s(\theta,x)dx\,d\theta \longrightarrow0 .
$$
Taking $f_s=D(s\theta,\cdot)$, then using step 1 and finally
letting $A\to\infty$ proves the result.

This closes the local change of measure for the bounded smooth
case. It permits narrow moving peaks and makes no assertion about
unbounded multipliers. Lean verifies selected algebra and the
bounded-test integral inequality, not the analytic argument.

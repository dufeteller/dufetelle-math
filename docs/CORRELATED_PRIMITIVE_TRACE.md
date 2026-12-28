# Correlated traces through a moving spatial primitive

## Statement

Keep the primitive limits, local drift bounds, point start and
notation of [variational profiles](VARIATIONAL_MEAN_TRACE.md).
In particular $V_0=v(x)F(y)$ and the limiting correlation
$p(u)=\rho_0(y(u))$ may be nonzero. Assume local positive upper
and lower bounds near zero on $M_t=m(t,\cdot)/v$, with no
compactness or convergence hypothesis on its sections.

Put $b_t=\sqrt{M_t/a_0}$. Assume there is a spatial chart
$Z(t,x)$ of class $C^{1,2}$ at positive times with
$Z(t,x_0)=0$ and, locally uniformly in price as $t\downarrow0$,
$$
 Z_x-b_t=o(1),\qquad
 t(|Z_t|+|Z_{xx}|)=o(1). \tag{1}
$$
In this display subscripts on $Z$ denote derivatives.
Use essential bounds for measurable data. The chart can be an
approximation to the primitive, not necessarily its exact integral.

Then on $\mathcal I=\{x:|d(x)|<R_*\}$ we have locally uniformly
$$
 \int_{x_0}^x b_t(s)\,ds\longrightarrow
 Z_*(x)=e L_e(|d(x)|),\qquad e=\operatorname{sign}(x-x_0),
 \tag{2}
$$
with value zero at $x_0$ and the same correlated control reach
$L_e$ as in the linked proof. Consequently
$$
 \sqrt{M_t}\ \overset{*}{\rightharpoonup}\
 L_e'(|d|)\quad\text{in }L^\infty_{\rm loc}(\mathcal I).
$$
If in addition $b_t$ has locally uniformly bounded variation in
price, $m(t,\cdot)$ converges in every finite local $L^p$,
$1\le p<\infty$, to $v L_e'(|d|)^2$. No continuity of this
limiting profile is asserted. All time conclusions are along a
common full-measure set when the assumptions use essential bounds.

## 1. Avoiding a nonintegrable error at the initial atom

For any sequence of horizons $T\downarrow0$ extract a subsequence
on which $Z(T,\cdot)$ converges locally uniformly to a strictly
increasing locally bi-Lipschitz function $\bar Z$. This follows
by normalization and the local bounds on $b_t$ and (1).
The issue is that an $o(1/t)$ derivative need not be integrable
down to zero. On each fixed compact price interval let $a_T$
bound the supremum of $t(|Z_t|+|Z_{xx}|)$ up to $T$, with
$a_T\to0$. Choose $\delta_T\downarrow0$ slowly enough that
$a_T\log(1/\delta_T)\to0$, for example
$\delta_T=\exp(-1/\sqrt{a_T+T})$. Put
$$
 Z^T(t,x)=Z(\max(t,\delta_T T),x),\qquad 0\le t\le T .
$$
Then $Z^T$ converges uniformly throughout that cylinder to
$\bar Z$. The integral of the supremum of the time and second
price derivatives tends to zero: the later part costs at most
$a_T\log(1/\delta_T)$ and the frozen second derivative contributes
at most $a_T$ before the cutoff. The chart is continuous at the
join and Itô applies on the two subintervals. A diagonal choice
of slowly increasing compact intervals works as well, or one
can make this choice after fixing the rectangle in each estimate.

## 2. Limiting control system

Stop inside a compact rectangle in physical coordinates.
Write $\widehat X_t=Z^T(t,X_t)$. Its drift has integrated
absolute value $o(1)$ by section 1 and boundedness of the
actual coefficients on the rectangle. Its diffusion amplitude
is $Z_x^T\sqrt{aV/m}$. On the later interval it tends uniformly
in essential bounds to $\sqrt{F(y)}$ by (1). On the earlier
interval it is bounded with relative duration $\delta_T$.
Thus after rescaling to unit time the integrated spatial sup
error of the loadings for $(\widehat X,Y)$ tends to zero.
The limiting loadings, in independent Brownian coordinates, are
$$
 \begin{pmatrix}
 \sqrt{F(y)}\sqrt{1-\rho_0(y)^2}&\sqrt{F(y)}\rho_0(y)\\
 0&\eta_0(y)
 \end{pmatrix}.
$$
The exceptional price sets have zero occupation by calibration.
The estimates also hold after each equivalent change of law.

With deterministic bounded controls the limiting ODE is unique:
in the coordinate $U=u(y)$ its vertical velocity is $h_2$,
and its horizontal velocity is
$f(U)(\sqrt{1-p(U)^2}h_1+p(U)h_2)$.
The original price is obtained by the continuous inverse of
$\bar Z$ within the chart. There is no need to differentiate
$\bar Z$ along a stochastic path.

## 3. Identifying every subsequential chart

Here are details of the probability comparison because the event
is specified in original coordinates. For a finite-length path
inside the limiting chart, use constant speed controls and shift
the two Brownian drivers by $h(t/T)/T$. The relative entropy
is the squared length divided by $2T$. The rescaled stopped
martingales vanish in probability and the preceding drift and
loading estimates give convergence to the controlled path by
compactness and ODE uniqueness. On a rectangle containing the
physical path in its interior, the convergence of $Z^T$ to
$\bar Z$ and the local inverse bounds exclude early exits with
probability tending to one. Thus for an endpoint strictly beyond
a price level, binary entropy gives a lower terminal exponent
of at least minus half the squared length. The scalar tail
exponent is $-d(x)^2/2$ at level $x$, so every path of length
$l$ ends at a price with $|d|\le l$. By truncating a path before
a putative first exit from the price chart, finite endpoints of
that chart cannot be reached at length below $R_*$, since $|d|$
diverges at price infinity. This gives
$L_e(r)\le e\bar Z(d^{-1}(er))$.

For the converse, if strict, choose $l>r$ below $R_*$ with the
same strict inequality at $l$, keeping the price level fixed.
Use the distance from the initial point in the limiting
$(\widehat X,y)$ geometry, on the full horizontal line.
Stop at factor endpoints of intrinsic distance greater than $l$
and price endpoints far enough that their maximal probability
has exponent strictly below $-l^2/2$ by the scalar maximal bound.
The level line at $\widehat X=\bar Z(x)$ cannot be reached at
length $l$. Every crossing of $X=x$ occurs at a transformed
horizontal coordinate uniformly within $o(1)$ of this line.
On the compact stopped region the limiting distance is locally
Lipschitz with limiting covariance gradient norm at most one,
as follows by comparison with straight segments. Mollify that
distance at fixed small radius. The martingale bracket in Itô's
formula is at most $T(1+o_{\rm moll}(1)+o_T(1))$ by integrated
covariance convergence. For fixed mollification the displacement
due to drift tends to zero, including the second derivative term
of the smooth distance. Thus crossing the price level or reaching
a factor endpoint before price exit costs upper exponent at most
$-l^2/2$ after sending the smoothing radius to zero. This
contradicts the scalar terminal tail. Equality follows and
identifies $\bar Z$ on $\mathcal I$ independently of the sequence.

## 4. Convergence and limitations

The primitives of $b_t$ differ from $Z(t,\cdot)$ by $o(1)$
locally, proving (2). Distributional differentiation and local
boundedness give weak-star convergence of $b_t$ to $Z_*'$.
Multiplication by $\sqrt{a_0}$ gives the stated result.
Uniform local variation bounds yield local $L^1$ precompactness
by the one-dimensional BV compactness theorem. Every cluster
point equals the weak-star limit. Local boundedness gives the
remaining finite powers and justifies squaring. Without such
compactness the weak-star conclusion alone does not justify
squaring.

For a check on (1), a smooth transition of the slope between
positive constants across $x=x_*$ with width $t^\alpha$,
$0<\alpha<1$, satisfies it if the transition has compactly
supported derivative. Indeed the second spatial derivative of
the primitive is $O(t^{-\alpha})$ and its time derivative is
$O(t^{\alpha-1})$ by integration across the layer. This checks
the chart assumption, not the existence of a calibrated solution
with that transition. Width of order $t$ is not covered by this
calculation.

The result does not supply (1) from the primitive assumptions,
cover arbitrary measurable initial coefficient behavior, or
identify the positive-time laws. It is an analytical argument
without Lean verification.

[Strong conditional traces](STRONG_CONDITIONAL_TRACE.md) remove the variation assumption by a strict terminal cost gap and positivity.

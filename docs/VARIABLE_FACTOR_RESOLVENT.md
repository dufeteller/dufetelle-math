# A variable factor variance in the negative Sobolev comparison

## Result

Replace the unit factor noise in either
[common mixed projection](COMMON_MIXED_PROJECTION.md) or
[finite initial mixtures](FINITE_LABEL_ENERGY.md) by
$$
 dY=b(t,X,Y)\,dt+\eta(t,X,Y)\,dB,\qquad
 d\langle W,B\rangle_t=\rho(t,X,Y)\,dt .
$$
Keep the other hypotheses of the chosen theorem. In particular
the reference sections are tested in the actual factor coordinate,
and the coefficient and reference assumptions of the two theorems
are alternatives. Suppose
$$
 0<d_-\le D=\eta^2\le d_+,\qquad \eta>0,
$$
with $D$ uniformly Lipschitz in both spatial variables.
Assume $D$ is uniformly approximable in essential supremum by
functions constant on each of finitely many time intervals with
spatial profiles satisfying the same bounds. Uniform continuity
in time in the spatial sup norm suffices. No extra regularity
of $a$ in time is required.

The same one-time uniqueness conclusion holds, with the same
fixed-reference qualification for path laws. No smallness of
the oscillation of $D$ or relation between its contrast, the
contrast of $V$ and $\kappa<1$ is required.

## 1. A fixed spatial resolvent on each time interval

Write $D_0(x,y)$ for one approximating profile and let
$$
 G=(1-K\partial_{xx}-\partial_y(D_0\partial_y))^{-1},
 \qquad f=Gv,\qquad E=\langle v,f\rangle .
$$
Use the coercive symmetric form on the whole plane. Its energy
is $\|f\|_2^2+K\|f_x\|_2^2+\|\sqrt{D_0}f_y\|_2^2$ and is
equivalent to $\|v\|_{H^{-1}}^2$ by the variational formula.
All constants are uniform over admissible profiles for fixed $K$.

For $v\in L^2$ we have $\|f\|_{H^2}\le C_K\|v\|_2$.
Indeed, testing the weak equation by the negative backward
difference of a forward difference of $f$ in either coordinate
gives a gradient difference bound by ellipticity. The right
side is bounded by $\|v\|_2$ times the gradient difference norm
and the coefficient commutator by
$\operatorname{Lip}(D_0)\|\nabla f\|_2$ times that same norm.
Pass to the limit. The resulting operator has domain $H^2$,
since the reverse inclusion follows by Lipschitz regularity.
The energy chain rule for $v\in L^2_tL^2$, $v_t\in L^2_tH^{-2}$
follows by smoothing in time, using $G:L^2\to H^2$ and continuity
in $H^{-1}$. These facts apply componentwise.

The sharp part of the estimate is
$$
 K^2\|f_{xx}\|_2^2+2K\|\sqrt{D_0}f_{xy}\|_2^2
 \le \|v\|_2^2+C_K\sqrt E\|v\|_2 . \tag{1}
$$
Expand the squared norm of the equation for $f$. The cross term
between the positive second-order operators uses
$$
 \int f_{xx}\partial_y(D_0f_y)
 =\int D_0 f_{xy}^2+\int (D_0)_x f_y f_{xy}.
$$
This identity follows first for smooth compactly supported $f$
by integration by parts and then by $H^2$ approximation. The
last integral costs $C_K\sqrt E\|v\|_2$ and all other dropped
terms are nonnegative. This proves (1).

## 2. Preserving the principal gap

Consider the second order terms in the equation for $2v_t$,
$$
 \partial_{xx}U+2\partial_{xy}W+\partial_{yy}(Dv).
$$
Suppose $\|U\|+\|W\|\le M\|v\|$ and
$$
 \langle U,v\rangle-\|W/\sqrt D\|^2\ge c\|v\|^2 . \tag{2}
$$
Here and below the same estimates include pairs of energies by
summing components. First take $\|D-D_0\|_\infty\le e$ small
enough to retain $c/2$ with $D_0$ in (2). Choose $K$ large so
$$
 \|U-Kv\|^2/K^2+2\|W/\sqrt{D_0}\|^2/K
 \le (1-c/K+M^2/K^2)\|v\|^2=\theta^2\|v\|^2
$$
with $\theta<1$. Testing against $f$, the terms with $Kv$ and
$D_0v$ give
$$
 E-\|v\|^2-\langle v,(D_0)_y f_y\rangle .
$$
The mixed term and the price error cost at most
$\theta\|v\|(\|v\|+C_K\sqrt E)$ by (1). The remaining variance
error costs $e C_K\|v\|^2$. Decrease $e$ once more so that this
last term absorbs at most a quarter of the gap $1-\theta$.
These choices precede the finite partition and do not depend on
its length. The usual first-order and zeroth-order terms cost
$C\|v\|\sqrt E$ when their coefficients are bounded in $L^2$
by $C\|v\|$. Young's inequality thus gives the same dissipative
estimate as for constant variance. Extra $L^2$ flux errors cost
a constant times their squared norms by the $H^2$ bound.

## 3. Application to the calibrated difference

Use the notation of the two linked proofs. The factor flux in
the difference equation is now $Dd$, where $d=p-r$.
The mixed flux is multiplied by $\eta$ compared with its unit
diffusion formula. In the initial diagonal calculation,
$$
 \langle Av,v\rangle-\|\rho\eta\sqrt A\,v/\sqrt D\|^2
 \ge (1-\kappa^2)\inf A\,\|v\|^2 .
$$
The small rank-one errors of the initial two-energy calculation
remain small since $\eta$ is bounded. On positive strips all
mixed projection terms acquire the same factor $\eta$. In
particular the estimate for the projected mixed norm in (2)
is unchanged, and the term lowered to first order still has
a bounded factor derivative of its multiplier because $\eta$
is uniformly Lipschitz. Thus the initial and strip gaps used
in section 2 are available without changing their contrast
requirements.

For completeness the remaining changes to the estimates are as
follows.

* Factor-only mollification now gives a third commutator
  $(Dd)^\epsilon-Dd^\epsilon$ of norm at most
  $C\sqrt\epsilon\|q_t\|_2$, just as for the other two fluxes.
  The drift interpolation uses $\|\nabla Gv\|_4\le
  C_K E^{1/4}\|v\|_2^{1/2}$ by the $H^2$ estimate and planar
  interpolation. These give the same integrability from measures.
* Multiplication by $Z$ changes the extra terms from the factor
  second derivative to
  $-2\partial_y(Z_y Dd)+Z_{yy}Dd$. The remaining product rules
  are unchanged. Boundedness of $D$ gives the same lower order
  bounds, including for truncations and for the strip weight.
* Bounded characteristics still give the displacement moments.
  For finite mixtures freeze **both** factor loadings at
  $(t,x_0,Y_0)$, using $\eta\rho$ and
  $\eta\sqrt{1-\rho^2}$. The strict gap and spatial Lipschitz
  bounds give the same squared coupling estimate by Itô isometry.
  The Fourier trace estimates apply to the constant reference
  norm first, then to $E$ by equivalence.
* Work on each finite time piece with its own fixed resolvent.
  At interior endpoints the two energies are comparable by
  equivalence with the same $H^{-1}$ norm. Thus integrability
  propagates across all pieces, and zero energy propagates
  without loss. At the initial atom only the first piece is
  needed for the small-time argument.

This proves the extension. It is also possible to allow
$D(t,x,y)=\lambda(t)D_1(t,x,y)$ with a merely measurable scalar
$\lambda$ bounded above and separated from zero and $D_1$ as
above. Use the deterministic clock $\int_0^t\lambda$ and divide
the target and drift by $\lambda$. In that statement use the
reference and moving-center hypotheses in the new clock.

## Interval corollary

For a factor confined to an open interval, take a fixed positive
$C^1$ profile $\sigma_0$ with $\Phi' = 1/\sigma_0$ mapping the
interval onto the real line. The proof applies in that coordinate
if the variance $(\eta/\sigma_0)^2$ meets the new conditions,
the drift $b/\sigma_0-\eta^2\sigma_0'/(2\sigma_0^2)$ is bounded
and all the other assumptions hold after transformation. This
allows dependence on both price and factor in the volatility
ratio even when the original diffusion vanishes at a boundary.

The result does not cover an arbitrary degeneracy, unbounded
multipliers or general initial factor laws. The reference
conditions are still additional. This proof is analytical and
has not been verified by Lean.

[Backward parabolic duality](BACKWARD_FACTOR_DUALITY.md) removes the time approximation requirement on the factor variance.

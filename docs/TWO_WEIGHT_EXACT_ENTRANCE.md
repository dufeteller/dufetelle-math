# From exponentially small central error to exact global path uniqueness

Use the bounded elliptic coefficient assumptions and joint point of
[one-sided entrance](ONE_SIDED_TUBE_ENTRANCE.md), including factor
Hölder exponent $\alpha>0$ for $V$. Drop the uniform tube assumption.
In particular $V$ can be independent of price. Put
$X=(x-x_0)/\sqrt t$, $Y=(y-y_0)/\sqrt t$, $R=(1+X^2)^{1/2}$.
On $(0,T]$ assume the following about one reference law.

* Its conditional density $\pi$ satisfies, for some finite $m\ge0$,
$$
 \int (1+Y^2)^2\pi(t,x,y)^2dy\le C t^{-1/2} R^m .
 \tag{1}
$$
* There is an approximate probability density $r$ as in
[conditional symmetrization](APPROXIMATE_CONDITIONAL_SYMMETRIZER.md)
with the same sufficiently small uniform chi-square error. The weight
$w=1/r$ satisfies the local regularity and bounded-price translation
conditions on positive strips, with
$$
 w\le C(1+t^{-1}+|x|+|y|)^N,\qquad
 |\partial_t\log w|+|\nabla\log w|^2\le C t^{-1}R^{2\gamma},
 \qquad 0\le\gamma<1 . \tag{2}
$$
Require a positive lower bound for $w$ on bounded price regions
on positive strips.

Then the nonlinear laws agree on the entire continuous path space.
The proof uses two different weights. The small-time estimate alone
would not establish this conclusion.

## 1. Local regularity and a universal tail estimate

All the fixed-price-cutoff calculations of the linked notes apply
on positive strips. Indeed price square integrability is automatic
by scalar smoothing, and (1) gives local weighted reference square
integrability for the weight $w_0=(1+(y-y_0)^2/t^{2\beta})^2$
when $\beta<1/2$; for $w$ use $\int w\pi^2\le1+\epsilon^2$.
For the missing joint density use the positive-measure convolution
estimate of one-sided entrance with compact price cutoffs as in the
symmetrization note. Only local estimates are needed before passing
to the energy identities. Write $P$ for the right tail of the
joint difference and $d=-P_x$. By factor marginal smoothing and
the outward tail bound, for $t\le1$,
$$
 \int w_0P^2dy\le Ct^{-1/2}e^{-cX^2},\qquad
 \int wP^2dy\le Ct^{-M-1/2}e^{-cX^2}.
 \tag{3}
$$
The second estimate follows by bounding the polynomial in (2)
by a power of $t^{-1}$ times a polynomial in the rescaled variables.
Enlarge $M$ and constants as needed on the finite horizon.

## 2. An expanding central region in rescaled price

Choose $1/(2+4\alpha)<\beta<1/2$, then $0<\kappa<1/2$
so small that $\beta(1+2\alpha)-1/2-m\kappa>0$.
Let $\chi$ be a smooth even cutoff nonincreasing on the positive
axis, one up to radius one and zero beyond two. Set
$\chi_t(x)=\chi(t^\kappa X)$.
On its support the squared nonlinear flux error coefficient of
[the localization test](MULTIPLIER_LOCALIZATION_TRADEOFF.md)
is at most $Ct^{\beta(1+2\alpha)-1/2-m\kappa}$ by (1).
Thus the central energy $E_0=\int\chi_t^2 w_0 P^2$ satisfies
$$
 E_0'+cD_0\le C(1+t^{-2\beta})E_0+
 C\exp(-c' t^{-2\kappa}),
 \qquad D_0=\int\chi_t^2 w_0(d^2+P_y^2).
$$
Here the cutoff time derivative can be positive, but it is bounded
by $C/t$ on the annulus $|X|\ge t^{-\kappa}$.
Price cutoff errors after Young cost $C|\partial_x\chi_t|^2 w_0P^2$
there. Both are exponentially small by (3), absorbing polynomial
losses by reducing $c'$. The weight itself has nonpositive time
derivative.

By boundedness of $E_0$ and strip integration $D_0$ is integrable.
Along dates with $tD_0\to0$ the rescaled function
$t^{1/4}\chi_t\sqrt{w_0}P$ has vanishing squared price derivative
norm in $(X,y)$, bounded by
$C tD_0+C t^{1-2\beta}E_0+C t^{2\kappa}\int w_0P^2$.
Its factor norm is bounded by $C e^{-c X^2}$ by (3).
The interval argument of [dissipative entrance](DISSIPATIVE_TUBE_ENTRANCE.md)
therefore gives $E_0\to0$ on these dates. Grönwall now gives
$E_0(t)\le C e^{-c''t^{-2\kappa}}$.
Adding the price complement by (3) gives the same bound for
$\int P^2$. By Cauchy–Schwarz and the polynomial-weight tail
estimate applied to $w^2$, the full energy $E=\int wP^2$ also
satisfies this bound with smaller exponent constant.

## 3. The second energy excludes every nonzero branch

The exact centering and mixed-term integration in the symmetrization
note give on positive strips
$$
 E'\le (C/t)\int R^{2\gamma} wP^2 .
$$
Indeed only the relative derivatives of $w$ enter the errors.
Pass from compact price cutoffs by (3), first obtaining finite
integrated weighted dissipation, then the absolutely continuous
energy identity on strips. Normalize $F=c_0 t^M E$ with $c_0$
small enough that $F\le1/2$. By (3) the normalized energy measure
has uniformly Gaussian tails in $X$. Splitting at
$X^2=C_1\log(e/F)$ with $C_1$ large gives
$$
 F'\le (C/t)F(\log(e/F))^\gamma .
$$
On any connected interval of positivity, $U=(\log(e/F))^{1-\gamma}$
therefore satisfies $U'\ge-C/t$. For fixed positive $F(t)$ this gives
$U(s)\le U(t)+C\log(t/s)$ to its left. A positive left endpoint
is impossible by continuity. At zero Section 2 forces
$U(s)\ge c s^{-2\kappa(1-\gamma)}$, also impossible. Thus $E=0$
throughout. Weak continuity and the unweighted frozen cylinder
restart on compact price cutoffs give path uniqueness. In that
restart (3) for the weighted state difference still holds by
domination and equality of the autonomous weighted factor marginals.

## 4. A check allowing separated conditional peaks

A sufficient profile for the two assumptions is a finite mixture
with fixed positive weights of Gaussian conditional densities of
variance $t$ and means $m_j(x)$ uniformly Lipschitz through the
joint start. For (1) take $m=4$. For (2) replace each standard
Gaussian profile in its own scaled coordinate by
$(1-\eta)\phi+\eta g$ with $g$ proportional to $(1+z^2)^{-2}$.
The mixture dominates $(1-\eta)\pi$, giving error at most
$\eta/(1-\eta)$. Each profile has bounded log derivative and bounded
$z$ times log derivative, hence the mixture satisfies (2) with
$\gamma=0$. Polynomial bounds and strip translation bounds follow
from the floor. Two distinct linear slopes give arbitrarily separated
peaks in scaled units as $|X|$ grows, violating the original uniform
single-center tube. This checks conditional profile assumptions only,
without claiming such a mixture solves the nonlinear SDE.

The subcritical power in (2) is essential to this argument. Neither
it nor (1) is proved here from (H), (L), (C). No Lean check is claimed.

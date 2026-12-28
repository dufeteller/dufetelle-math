# A logarithmic slope test for nonmonotone real-factor models

[The centered primitive](CENTERED_PRIMITIVE.md) extends the slope range under a conditional distribution test.

## Theorem

Use the real factor assumptions of [direct cumulative comparison](POINT_CUMULATIVE.md).
In particular take target (H), a common initial law with $X_0=x_0$,
bounded drift and variance of the factor uniformly Lipschitz in the
two spatial variables, variance uniformly positive, and correlation
uniformly Lipschitz in the factor with $|\rho|\le\kappa<1$.
Let $s=\psi(y)$ be a fixed smooth increasing bijection onto $(0,1)$
with $w=\psi'>0$, $|w'|\le Cw$ and $w$ comparable to
$\exp(-c|y|)$ for some $c>0$. Up to a common positive time-price
scale write $V=v(t,x,s)$. Assume $0<m\le v\le M$, uniformly
bounded first and second derivatives in $s$, Borel dependence on
time and price, and
$$
 L=\sup_{t,x,s}|\partial_s\log v(t,x,s)|<\pi .
$$
Then the calibrated solutions have identical joint laws at every
date and the same continuous path law. No test on either conditional
law is required. The multiplier can change direction any number of
times. This result is independent of the positive-factor Euler argument.

A more general sufficient condition, in place of $L<\pi$, is
$$
 \sup_{t,x,\,c\in[0,1]}\|K_c\|_{2\to2}\le 2\theta<2,
 \quad K_c h(s)=\int_c^s (\partial_r\log v) h(r)\,dr ,
$$
where the supremum uses all target times and prices and all cuts
$c$ in the unit interval. The simple slope condition gives
$\theta=L/\pi$. These conditions concern one common coordinate for
all sections. A section-dependent change of coordinate is not made.

## Examples and range

For logistic $\psi$ let
$$
 \log v=A(t,x)\left(\sqrt{1/4+10^{-4}}-
                   \sqrt{(s-1/2)^2+10^{-4}}\right),
 \qquad |A|\le3 .
$$
The slope is at most three. At $A=3$ the middle value is over
four times either endpoint limit, and changing the sign reverses
the ordering. The old $L^2$ derivative bound by the minimum fails
since even the variation from the left endpoint to the middle
exceeds the minimum. The test allows genuinely nonmonotone profiles
but does not cover arbitrary contrasts. For example $v=e^{Ls}$
allows ratios approaching $e^\pi$ under this test. For a fixed
monotone affine family the earlier determinant argument has a larger
range.

## Square identity for every cut

Freeze time and price. Put $B=I$ in the factor Hilbert space
$L^2(ds)=L^2(w\,dy)$. For any real $F\in L^2(0,1)$ write
$$
 J_c=vF-\int_c^s v'(r)F(r)\,dr,\quad
 f=\sqrt v F,\quad z=v^{-1/2}\int_c^s v'(r)F(r)\,dr,\quad
 h=f-z/2 .
$$
Differentiation of the absolutely continuous primitive gives
$z'=(v'/v)h$ and $z(c)=0$. Consequently $z=K_c h$ and
$$
 \int F J_c=\|h\|_2^2-\|z\|_2^2/4
 \ge \frac{1-\theta}{1+\theta}\|f\|_2^2.
$$
Indeed $\|f\|_2\le(1+\theta)\|h\|_2$. For the simple condition,
on each side of the cut reflect the function $z$ evenly at the
outer endpoint. It vanishes at both ends of the doubled interval.
The Dirichlet Poincaré inequality gives $\|z\|_2\le(2/\pi)\|z'\|_2$
after summing the pieces since each original length is at most one.
Degenerate sides contribute zero.

For this identity the threshold two is exact. Given any $h$, set
$z=K_c h$, $F=(h+z/2)/\sqrt v$. Differentiating $\sqrt v z$
recovers $v' F$ with zero value at the cut. For $v=e^{\pi s}$,
$c=0$ and $h=\cos(\pi s/2)$ one gets $z=2\sin(\pi s/2)$ and
zero pairing for nonzero $F$. This only obstructs strict coercivity
for this metric on all inputs. It does not show nonuniqueness.

## From the square to the laws

At fixed sections, $G_2$ is the CDF of the second factor law tilted
by $v$. The nonlinear cumulative variance difference is
$$
 J=\frac a{M_1}\left(vF-\int_0^s v'F+
 G_2(s)\int_0^1 v'F\right).
$$
For a deterministic cut in the CDF term the operator is
$$
 J^{[c]}=vF-\int_0^s v'F+1_{s\ge c}\int_0^1 v'F .
$$
On $s<c$ the primitive is anchored at zero and on $s\ge c$ it is
anchored at one. Thus apply the preceding square **separately** on
the two subintervals, with those respective anchors. The integral
norm assumptions hold by zero extension of the input and restriction
of the output for $K_0,K_1$. There is no derivative across the cut.
Averaging these two-sided operators against $dG_2(c)$ gives the
displayed $J$ and preserves the bound. In particular only the two
endpoint operator norms are needed. The fixed-denominator restart
uses $J_0$ alone, even for a nonzero mass difference.

In both comparisons this yields a uniform positive price reserve
on arbitrary inputs with frozen coefficients. The integral remainder
is a norm-precompact family of Hilbert-Schmidt operators since the
derivatives $v'$ are uniformly bounded and equicontinuous, the CDFs
are precompact in $L^2$ and the scalar coefficients are bounded.
The multiplications by $a v/M_1$ have uniformly small mesh oscillation.
Thus the smooth projection split in the direct argument retains
the exact multiplication on the complement, allowing every fixed
correlation gap. Also $q|M_1-M_2|\le\|v'\|_2\|F\|_2$ controls the
mixed correction. All other hypotheses of that argument are unchanged.
Its price primitive has zero initial trace and obeys the same Gronwall
inequality, which identifies the joint laws at each date. Applying
the fixed-denominator estimate to cylinder-weighted restarts identifies
the path law. This is an analytical result. The Lean lemmas verify
the scalar square and reserve steps.

# Two different limits or periodic profiles at the factor ends

This extends both [finite-moment uniqueness](FINITE_MOMENT_THRESHOLD_METRIC.md)
at arbitrary bounded contrast and the conditional-test-free
[cumulative theorem](CUMULATIVE_MULTIPLIER_ENERGY.md) in the
[improved contrast range](THRESHOLD_JUMP_CORRECTION.md).
Keep their respective assumptions except for the common constant
tail and associated spatial integrability assumptions on $V$.
In particular the finite-moment oscillation test is still needed
for the arbitrary-contrast route.

Here is a replacement. Keep uniform boundedness, ellipticity,
the autonomous factor, the correlation gap, the bounded first
two factor derivatives of the coefficients and the bounded first
time and price derivatives of $V$. On each end independently
allow either of the following.

* $V$ approaches a value $c_\pm(t,x)$ independent of the factor.
  No limiting profile for $b,s$ is needed on that end.
* $V,b,s$ approach periodic profiles of a common period on that
  end. The periods at opposite ends can be different.

Take profiles with the corresponding bounds and require the
differences on their half-lines to be bounded by $C e^{-c|y|}$,
including the first two factor derivatives and, for $V$, the
first time and price derivatives. In particular arbitrary smooth
compact modifications are allowed. The two constant limits need
not agree. The price target remains measurable bounded uniformly
positive; the factor can start from any common probability law.

## 1. Additional components after smoothing

Use the parent notation $U=SP$, $D=Sd=-U_x$, with the exponential
resolvent of length $e$. Take smooth cutoffs $\chi_\pm$ on their
respective half-lines, zero near the origin and equal to one beyond
distance two. Write $L_i f=\int\chi_i f$ on a constant end and
$$
 L_i f(z)=\sum_{k\in\mathbb Z}\chi_i(z+kT_i)f(z+kT_i),
 \qquad 0\le z<T_i ,
$$
on a periodic end of period $T_i$. The operators are applied to
integrable functions first. Define
$$
 \|f\|_*^2=\|f\|_{L^2(\mathbb R)}^2+\sum_i\|L_i f\|^2 ,
$$
where an end norm is scalar or circle $L^2$. Keep the original
real-line term even for periodic ends. It controls the middle
and the errors and makes inversion immediate.

The following elementary rules will be used.

* Translation by $h$ costs $C(1+|h|)^{1/2}$ in this norm.
  Indeed translate each end component directly (on its circle
  or trivially for scalars). The cutoff difference is supported
  on an interval of length $O(1+|h|)$ and bounded by one.
  Cauchy–Schwarz in the sum or integral gives the stated cost.
  Consequently convolution by $K_e,K_e'$ costs $C,C/e$ for
  $e\le1$.
* A multiplier $m$ with bounded constant or periodic profiles
  $m_i$ and exponentially decaying differences satisfies
  $L_i(mf)=m_i L_i f+R_i$, $\|R_i\|\le C\|f\|_2$.
  For periodic folding use Cauchy–Schwarz and the uniform sum of
  the squared exponential envelope along a lattice. The same
  rule holds on a periodic end for derivatives of the multiplier
  with such profiles. On a constant end it is needed for $V$
  but not for $b,s$.
* Pairing against a bounded test $a(y)$ with these end profiles
  costs at most
  $$
   \left(\sum_i\|a_i\|+
        \|a-\sum_i\chi_i a_i\|_2\right)\|f\|_* .
  $$
  This follows by splitting off the profiles. For a family of
  tests indexed by threshold $z$, the same bound uses the joint
  square norms in the threshold and factor variables.

By the resolvent product identity and the first two rules,
$S(Vd)=VD+O_*(e\|D\|_*)$. Also
$J=\langle d,V\rangle=J_0+O(e^2\|D\|_*)$ with $J_0=\int VD$
by the third rule applied to $V_{yy}$. For any probability
$\mu$, $\|S\mu\|_*\le C e^{-1/2}$ by Minkowski: on a periodic
end the folded absolute kernel is bounded by its periodization
of mass one and supremum $O(1/e)$, and the scalar mass is at most
one. In particular $|J|\le C\|D\|_*$.

## 2. Coercivity on the extra components

Set $Z_e=SZ$, $C_e=SC_0$ and
$B_e=\partial_y S(s^2 P)-2S(bP)$, so
$2U_t=-\partial_x Z_e-Z_e-2\partial_y C_e+\partial_y B_e$.
The price decomposition in the enlarged norm is
$$
 Z_e=k(VD-J_0 S\mu)+O_*(e\|D\|_*),\qquad
 k=a/n_1,\quad \mu=V\pi_2/n_2 .
$$
In the real-line norm the mixed and factor estimates of Section 3
of the cumulative proof still hold with $|J|$ retained.
In particular $\|C_e\|_2\le C(\|D\|_2+e^{-1/2}|J|)$ and
$\|B_e-s^2 U_y\|_2\le C\|U\|_2$.

Write $U_i=L_i U$, $D_i=L_iD$. On a periodic end the price,
mixed and divergence fluxes after folding have principal parts
$$
 k V_i D_i,\qquad \rho s_i\sqrt{kV_i}D_i,\qquad
 s_i^2\partial_z U_i .
$$
In the first two the errors are bounded by
$C(\|D\|_2+e\|D\|_*+e^{-1/2}|J_0|)$.
In the last they are bounded by $C(\|U_y\|_2+\|U\|_*)$.
For clarity, the convolution product identity in a single
periodic component uses only that end's multiplier profile:
the translation proof bounds each convolution by the real norm
and that single component. For the derivative of the commutator
use $e^2K_e''=K_e-\delta_0$. To fold $s^2 U_y$ use the second
rule and $L_i(U_y)=\partial_z U_i-\mathrm{fold}(\chi_i' U)$.
Folding the equation itself also produces terms with $\chi_i'$
multiplying $C_e,B_e$; they have compact support before folding
and are paired with $U_i$, not its derivative. Their cost is
bounded by $C_e'\|U\|_*(\|D\|_*+\|U_y\|_2+\|U\|_*)$.
Here and below constants with an $e$ dependence are finite at
the selected fixed resolution.

On a constant end the scalar price principal term is $k c_i D_i$
with the same error estimate. The entire mixed and factor
divergences integrate against $\chi_i'$ and therefore are lower
order as just described. No asymptotics of $b,s$ on that end
enter the calculation.

Test the real equation with $U$, the end equations with $\theta U_i$
and sum, where $\theta>0$ is a fixed small number. Put
$\mathcal N(U)=\|U\|_2^2+\theta\sum_i\|U_i\|^2$.
The correlation gap applies separately on the real line and
on each periodic component. After Young, end leakage into
$\|D\|_2^2+\|U_y\|_2^2$ costs $C\theta$ times that sum.
Choose $\theta$ small first and then $e$ small to absorb the
$O(e)$ errors. With spatial integration in price understood,
$$
 \mathcal N(U)' +c_\theta\left(\|D\|_*^2+\|U_y\|_2^2+
 \sum_{\rm periodic}\|\partial_z U_i\|^2\right)
 \le K_\theta e^{-1}\|J_0\|^2+K_{e,\theta}\mathcal N(U). \tag{1}
$$
For the varying metric route the same estimate holds with the
parent scalar weight, keeping its signed time derivative and
charging the squared log price derivative as in that proof.

## 3. Threshold tests with distinct ends

Use the **unsubtracted** test
$\psi_z(y)=\Pr(V(t,x,y)+e\xi\le z)$ of the cumulative proof,
with a smooth centered noise supported in $[-1,1]$. Its end
profiles are the same function of $V_i$. The third rule gives
an operator bound $O(\sqrt{1+|\log e|})$ from the enlarged space
to threshold $L^2$: on the middle region the test is bounded,
and on each end its difference from its profile is bounded by
$C\min(1,\exp(-c|y|)/e)$, where the exponential denotes decay in
the factor and the denominator is the resolvent length.
The first price, time and factor derivatives have finite operator
bounds for fixed $e$ by the assumed derivative decay.

Consequently the $O_*(e\|D\|_*)$ error in $Z_e$ costs
$o(\sqrt e)\|D\|_*$ after testing. The truncated noise moment
$E[e\xi 1_{V+e\xi\le z}]$ and its profiles are bounded by $Ce$
and their differences by $C\min(e,\exp(-c|y|))$. The same rule
bounds their operator by $O(e\sqrt{1+|\log e|})=o(\sqrt e)$.
The exact price mass cancellations and truncated moment identities
are unchanged. Thus with $G=\Psi D$, $H=\Psi U$,
$$
 J_0=-\int G,\qquad
 \Psi Z_e=k\mathcal L_FG+o_{L^2}(\sqrt e)\|D\|_* .
$$

When testing the factor divergences against $\psi$, its factor
derivative has zero profile on each constant end. Thus one
needs the real fluxes and periodic components only, precisely
those controlled in Section 2. Integration by parts is justified
by first cutting off the integrable smoothed fluxes on the line.
The other derivatives give the same lower-order terms as in the
parent proof with $\|U\|_*,\|D\|_*$ and the indicated gradient
norms. In particular the error after Young is $o(e)\|D\|_*^2$.
Multiply the threshold energy by $L/e$ choosing $L$ large
relative to $K_\theta$ and the applicable threshold coercivity
constant, then take $e$ small. This absorbs the rank term in (1).

All components have the strip integrability and initial trace
needed for these tests: the kernel and its first derivative map
finite measures into the enlarged norm at a fixed finite cost,
so the scalar space-time square bound and outward price probability
estimate suffice. Periodic tests may first be cut off on the real
line and then passed to the limit by finite measure and kernel
integrability. The fixed metric Gronwall argument or the
finite-moment weighted Osgood argument now applies unchanged.
The retained real component gives equality of joint state laws
by inversion, and the separate linear cylinder restart gives
equality of path laws.

For example $V=c(t,x)+a_1(t,x)\tanh y$ with bounded Lipschitz
coefficients and a uniform positivity gap is covered by the
two constant ends condition. It needs no periodic factor
coefficients. As in the parent results, arbitrary contrast
requires the moment test. This argument does not cover general
nondecaying shapes, unbounded variance or degenerate factors
and has not been checked in Lean.

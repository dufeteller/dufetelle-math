# Removing the competing upper mean bound

> **Scope correction.** [Necessary wing growth](NECESSARY_WING_GROWTH.md) rules out a uniformly bounded reference mean on either wing for the exponential examples under its assumptions. This also excludes an affine log-mean scale. The coefficient checks below do not establish applicability to those examples.

## Two conditional theorems

In [linear mean loss](LINEAR_MEAN_LOSS.md) assume additionally
that the bounded factor drift is uniformly Lipschitz in price
as well as in the factor. Delete the upper inequality in (1)
of that note. Thus the only additional mean condition on the
competitor is
$$
 m(t,x)\ge c_0 e^{c(x)} .
$$
No rate of upper growth of the ratio is needed. The reference
bounds and the other hypotheses of that note remain in force.

There is also a fixed-center version in which **no condition at
all is added on the competing law**. Use full (H), joint point
start, unit factor diffusion, bounded spatially Lipschitz factor
drift, and uniformly spatially Lipschitz correlation with a strict
gap. Take a smooth $W(y)\ge1$ with bounded relative first and
second derivatives, and
$$
 c_- W\le V(t,x,y)\le c_+ W,\qquad |\partial_y V|\le C W .
$$
Put $B=\sqrt W$, $w_0=\exp(L\sqrt{1+y^2})$ for
$L>2\|(\log W)'\|_\infty+4$. Take a smooth bounded $Z$ comparable
in absolute value to $\min(1,|y-y_0|)$ and constant on each
exterior ray. Require on the reference only
$$
 \sup_x\|B w_0 R\|_2\le C t^{-1/4},\qquad
 \sup_x\|Z B w_0 R\|_2=o(1)
$$
near zero, and uniform positive-strip approximation of $R$
in $L^2_y(Ww_0^2dy)$ by smooth nonnegative profiles compactly
supported in the factor with bounded derivatives. In this version
$V=1+e^y$ is an admissible multiplier, subject to the stated
reference tests.

In both cases the one-time laws coincide. Uniqueness in law for
the fixed reference dynamics suffices for equality of path laws.
The proof below works with the two versions simultaneously,
using $c=0$ in scalar exponential prefactors in the fixed version,
but retaining its specified $W,B,w_0,Z$.

## 1. Where the loss came from

Use the notation of linear mean loss. Write $g=e^c/m$ and
$v$ for the weighted difference, or the initial pair. Now $g$
has only a uniform upper bound and is positive almost everywhere.
In the fixed version $m\ge c_-$ and $n$ is bounded above by
subtracting $V(t,x,y_0)$ and using the weighted reference bounds
near zero, then Cauchy-Schwarz on strips. Both means are finite
almost everywhere by the factor tails. The principal estimates
of section 3 of linear mean loss still give, section by section,
$$
 \|U\|\le Cg\|v\|,\quad \|J\|\le C\sqrt g\|v\|,\quad
 \langle U,v\rangle-\|J\|^2\ge c_* g\|v\|^2 . \tag{1}
$$
In the fixed version the same proof uses
$|V-V(t,x,y_0)|\le C W |Z|$, $\sqrt W/w_0\in L^2$ and
$s=S+\delta/w_0^2$ on positive strips. The two moments
$\int Ws,\int s/W$ are uniformly bounded. For the resolvent use
smooth logarithmic truncations of $B$ as in moving exponential
scale, now independent of price. All their relative derivatives
through order two are uniformly bounded.

The previous loss of $1/g$ arose from bounding all lower terms
by a product of the unweighted norm of $v$ and a trace norm.
Separate the terms containing the factor operator from those
containing price or mixed fluxes. The latter already have a
factor $\sqrt g$ by (1), including the mixed term lowered to
first order, whose coefficient contains $\sqrt{A/W}$.
For the initial pair the terms caused by differentiating $Z$
in the price or mixed flux use the **first** component flux
times $t^{-\alpha}$ and retain the same factor. Thus their
integrated cost is at most
$$
 C A(t)\|\sqrt g\,v\|\sqrt{E_N},\qquad
 A(t)=1+t^{-\alpha}
$$
initially and with $A=1$ on a fixed strip. This uses the
boundedness of $B$ on the supports of the price derivatives
of the auxiliary weights, as detailed in moving exponential
scale. The fixed version has no such derivatives outside compact
factor support. Here $1/4<\alpha<1/2$.

## 2. A resolvent bound for the unscaled factor terms

Let $f=(1+K H_N^*H_N-\partial_{yy})^{-1}v$ as in the linked
proof, $E_N=\|f\|^2+K\|H_N f\|^2+\|f_y\|^2$ and
$Q_N=\|f_{yy}\|^2+K\|H_N f_y\|^2$.
For any two components $i,j$ and bounded spatially Lipschitz
functions $a,b$ with norms at most $M$, we have
$$
 |\langle v_i,a f_j+b\partial_y f_j\rangle|
 \le C_K M(\,E_N+\sqrt{E_N Q_N}\,). \tag{2}
$$
Indeed put $u=a f_j+b\partial_y f_j$ and expand the pairing as
$\langle f_i,u\rangle+K\langle H_N f_i,H_Nu\rangle
-\langle f_{i,yy},u\rangle$. We have $\|u\|\le C M\sqrt{E_N}$.
The product rule $H_N(ak)=aH_Nk-a_x B_N k$ and
$\|B_N k\|\le2\|H_N k\|$ give
$\|H_Nu\|\le C_K M(\sqrt{E_N}+\sqrt{Q_N})$.
This proves (2). In fact only price derivatives of $a,b$ are
used in this bound.

For the factor operator, conjugating by a multiplier $p$ gives
with $u_0=p_y/p$ and drift $b_0$
$$
 v_{yy}-2\partial_y((u_0+b_0)v)
 +(u_0'+u_0^2+2b_0u_0+2p_t/p)v ,
$$
where the prime is the factor derivative. For the basic component
$p=e^{x/2}Bw$, or its positive-strip replacement, the displayed
lower coefficients and their price derivatives are bounded.
Use smooth approximation profiles with bounded derivatives of
every needed order. This does not change the approximation
hypothesis since each compact-factor approximant with bounded
first derivatives can itself be mollified, extending time by
clamping. In the moving version choose the smooth function
defining $w_0$ with bounded higher derivatives, as it equals
absolute value outside a compact set.

For the second initial component first multiply the basic equation
by $Z$, then by $t^{-\alpha}$. Besides the same diagonal terms
and favorable damping the factor terms are
$$
 t^{-\alpha}\{-2\partial_y(Z_y v_1)
       +[Z_{yy}+2Z_y(u_0+b_0)]v_1\},
$$
where $v_1$ is the basic component. These are precisely the
off-diagonal terms allowed by (2). We use a smooth $Z$ with
bounded derivatives, constant outside the center region on
each side.

Section 1 of linear mean loss retains positive fractions of
$Q_N$ after paying the principal mixed term and the price error
(choose the Young fraction strictly inside the available gap).
Use (2) and Young against those fractions, and the estimates in
section 1 above against $\int g|v|^2$. The new inequality is
$$
 E_N'+c\int g|v|^2+c'Q_N
 \le C A(t)^2 E_N+\mathcal R . \tag{3}
$$
There is **no** price weight on the right. Moreover (2) works for
different components without differentiating the competitor mean.

## 3. Smoothing when the inverse gap is unbounded

Only the additive error in the normalized **price** flux needs
the squared norm with weight $1/g$. We verify its convergence
on each fixed positive interval. Write
$L_p=A d-A R l/n$, $l=\int Vd$ and smooth the original measures
in the factor first. In the diagonal commutator, division by $W$
and the relative derivative bound give a pointwise cost
$C\epsilon g$ times the locally smoothed positive weighted
measure. Thus division by $\sqrt g$ leaves a bounded multiplier.
The squared space-time cost is $O(\epsilon)$ as before.

For the rank term, $A/W=g\,a V/(e^c W)$ and
$V/(e^c W)$ is bounded and uniformly factor Lipschitz.
The entire rank commutator has the same exterior factor $g$,
since neither $g$ nor $n$ depends on the smoothing variable.
After division by $\sqrt g$ the remaining factors are bounded
exactly as in section 3 of linear mean loss. More explicitly
$|l^\epsilon-l|\le C\epsilon q(P+R)(V)$, and the remaining
translation error tends to zero in the weighted section norm
by strong translation continuity. A dominating price function
is a constant times $e^{C'|x|}q(P+R)(1+V)$ on the strip, which
is square integrable by conditional Jensen, the Gaussian price
bound and all fixed exponential moments of the factor.
The mixed commutator only requires the unweighted norm and
has exterior factor $\sqrt g$. The common projection replacement
is applied after smoothing, not differentiated in the error.
For the remaining drift commutator use factor Lipschitz continuity.

Thus $\int\mathcal R$ tends to zero in the same order as in
the linked proof: first remove the resolvent truncation for
fixed smoothing using the exponential tails, then send the
factor smoothing to zero. No global $L^2$ bound on the actual
unweighted competitor density is needed.

## 4. Initial trace and conclusion

The Fourier trace in linear mean loss uses only the lower mean
bound. In the fixed version the corresponding estimate follows
from $|V-V(t,x,y_0)|\le CW|Z|$, the exponential moments of the
factor and the fourth displacement moment. In both versions
$E|A_p-a|^2\le Ct$ and likewise for the reference. The same
coupling and frequency split apply. The spatial multipliers of
the trace and their first derivatives have at most exponential
growth. In the fixed version the auxiliary divisor
$B/(1+B)$ is also bounded away from zero.

Integrate (3) from a positive date, take the indicated two limits,
then send the initial date to zero using that trace. Since
$A^2$ is integrable, ordinary Grönwall suffices. The resulting
equality extends on positive strips by the common projection
and identifies trajectories in law under the stated fixed-law
condition.

The lower bound on $m/e^c$ in the moving version remains extra.
The fixed result removes all competitor tests but still requires
the reference estimates. Neither version proves general uniqueness
under (H), (L), (C). The argument is analytical without Lean
verification.

[Inward drift with a variable gap](INWARD_VARIABLE_GAP.md) retains the removal of the upper mean test for variable factor noise and inward transport.

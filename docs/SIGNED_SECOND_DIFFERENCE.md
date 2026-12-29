# A single signed second difference on the local price scale

Keep the assumptions of [direct frozen profiles](DIRECT_FROZEN_PROFILE.md)
except for the spatial oscillation condition on $v$. The time
condition is still on $U$, so $b,\lambda$ may be measurable in time.
Let $x_l=x_0\pm l$ and $h_l=t/(1+l)$ on either ray.
It suffices that in measure on shrinking dyadic slabs
$$
 \sup_{\pm,l\ge0}
 [v(t,x_{l+2h_l})-2v(t,x_{l+h_l})+v(t,x_l)]_+\to0. \tag{1}
$$
One may instead use the negative part throughout. There is no
supremum over step sizes. This retains equality of the one-time
laws and then trajectory equality without a numerical entropy
growth threshold, under the other background assumptions including
bounded ellipticity and the global score inputs.

## 1. Recovering the direction lemma with a time average

Take good dates and outward centers as in
[variance layers](VARIANCE_LAYER_DIRECTION.md). Its section 1 gives
a limiting positive nonincreasing log convex price profile $Q$
and locally uniform convergence of the initial variance profiles
to $v_*$. Indeed only the initial spatial test and the reference
covariance Lipschitz bound are needed for that compactness.
Extend each outward coordinate through the origin as there.
Put $B=Qv_*$. We claim $B''=cQ$ for a constant $c$.

Use the direct frozen proof with $G=U(t)$, but retain the
initial integrated second moment $T_2(\phi'',0)$ in place of the
central second moment times scalar mass. For clarity put
$f_0=R(t,x_l)[G]$, $\lambda_0=\lambda(t,x_l)$ and
$W_0(w)=\operatorname{Var}_{R(t,x_{l+hw})}G$.
Then
$$
 T_2(\phi'',0)=f_0^2 M_{\phi''}(0)+
 \int Q_0 W_0\phi''+o(1)
$$
by spatial control of the first mean alone. In this display
$Q_0$ denotes the prelimit scaled density at the starting date.
All integrated time estimates for the frozen tests still hold.
In particular choose the common endpoint $z\in[u,2u]$ with
vanishing time error for fixed $u$, and use
$\int_0^z |f_r-f_0|\,dr=O(u^2)+o(1)$ as in that proof.
Subtracting the scalar increment multiplied by $f_z$ now gives
$$
 (f_z-f_0) M_\phi(0)=
 \frac{1}{2\lambda_0^2}\left(\int_0^z a_r\lambda_r/n_r\,dr\right)
 \int Q_0(w)v(t,x_{l+hw})\phi''(w)\,dw
 +O_\phi(u^2)+o(1).
$$
Here $\lambda_0^2 W_0$ differs from the initial variance by
$o(1)$ on compact sets by spatial Lipschitz continuity.
Eliminate the left coefficient using a second test of positive
mass. The prefactor on the right is bounded below by a constant
times $u$ independently of the initial variance. First pass to
the profile limit with $u$ fixed, then send $u$ to zero. This
proves the claim including at zero variance. Section 2 of variance
layers now gives that $v_*$ is nondecreasing on the whole line.

## 2. Discrete concavity excludes a layer

If $l/h_l\to\infty$, apply (1) at $l+w h_l$ for each fixed real
$w$. The ratio of the displaced step to $h_l$ tends to one.
Local uniform convergence gives
$$
 v_*(w+2)-2v_*(w+1)+v_*(w)\le0 .
$$
Thus the differences on every two-sided integer orbit are
nonincreasing. Any positive difference would force unbounded
values backwards and any negative difference unbounded values
forwards. Boundedness therefore gives period one. Monotonicity
from section 1 makes this periodic profile constant. Reversing
the sign gives the same result by negation.

If $l/h_l$ stays bounded, extract its limit and recenter at
$x_0$ on scale $t$. For each choice of orientation the direction
lemma applies on the entire signed coordinate. The two limiting
profiles are reflections of each other and both nondecreasing,
so each is constant. Translation and $h_l/t\to1$ give the claim
at the original centers. This handles windows meeting the origin.

Consequently the spatial oscillation vanishes uniformly on every
fixed multiple of $h_l$ along good dates. Otherwise a violating
sequence would admit one of the preceding constant limits.
At positive variance $B''=cQ$ then yields $Q''=(c/v_*)Q$,
giving the required midpoint conclusion.

## 3. Cutoff and scope

Use convolution at variable radius $h=t/(1+|x-x_0|)$ rather
than $t$. Its error is $o(1)$ and the derivative is $o(1)/h$
almost everywhere by subtracting the center value in the kernel
derivative and using $|h_x|\le t$. As in section 3 of variance
layers the extra production cost is bounded by
$o_d(1)t\int qH^2/h^2=o_d(1)EY$ via the scalar Gaussian tail.
The high cells use the midpoint result above on enlarged windows.
The other steps of two moment localization remain unchanged.

A sufficient example for (1) is a distributional upper bound
$v_{xx}\le K(t)$ with $t^2 K(t)\to0$ on good dates, by subtracting
a quadratic and applying midpoint concavity. This example is
only a sufficient check. More generally, within this class the
signed test forces local flatness by the dynamics, so no strict
enlargement of the solution class over the full local oscillation
test is asserted. The signed test is not derived from (H), (L),
(C). The proof has not been checked in Lean.

# A scalar metric correction pays for exceptional windows, including the terminal one

Use the assumptions of [signed wing budgets](SIGNED_WING_BUDGET.md).
The following construction controls a class of derivative costs
in [critical closure](CRITICAL_WEIGHT_RESETS.md). It does not
construct the required approximate symmetrizer.

Write $R=R(t,x)=(1+(x-x_0)^2/t)^{1/2}$,
$L=\log(e+R)$ and $b(R)=\min(1,L^4/R)$.
In physical variables write
$J(s,l)=\int|\nabla_{l,y}\sqrt{\pi(s,l,y)}|^2dy$.
Fix $A>0$, put $D=\min(1/32,A/R^2)$, and define
$$
 \mathcal B(t,x)=\int_{t-tD}^t
 \frac1{b(R)\sqrt t}\int_{|l-x|\le b(R)\sqrt t}
 J(s,l)\,dl\,ds .
$$
For every fixed $K>0$ there is a scalar $\Phi(t,x)$, locally
Lipschitz on positive strips, such that
$$
 -C_K L^3\le\Phi\le0,\qquad
 \sqrt t|\Phi_x|\le C_K(1+R/L),\qquad
 t\Phi_t+K R^2\mathcal B(t,x)\le C_{K,A}(1+R^2/L). \tag{1}
$$
Constants may also depend on $A$ and model bounds throughout.
It suffices to prove (1) in the wings; bounded centers can be
included by the same construction. In particular for each fixed
$\epsilon>0$ the indicator of $\mathcal B\ge\epsilon$ can replace
$\mathcal B$ after changing $K$. No small exceptional fraction
is used.

## 1. A delayed potential in fixed coordinates

Use base date $T$ and center $x_i$, with $u=t/T$,
$R_i=R(T,x_i)$, $L_i=\log(e+R_i)$ and $w_i=b(R_i)$.
The potential $G_i=H_*-2L_i^3 M_*$ in the signed note satisfies
on $3/4\le u\le1$
$$
 |G_i|\le C L_i^3,\qquad
 G_i'+c I_{*,i}\le C(1+R_i^2/L_i).
$$
Indeed $P=R_i/w_i$ and the three costs in (2) there are
$P(L_i+L_i^3)$, $L_i^6$ and $R_i^2/L_i$.
The width has been chosen to make the first cost and the
eventual spatial gradient square strictly subquadratic.

For $7/8\le u\le1$ take a constant delay
$\Delta_i=\min(1/8,8A/R_i^2)$ and define
$$
 Z_i(u)=\Delta_i^{-1}\int_{u-\Delta_i}^{u}
 (G_i(v)-C_0 L_i^3)\,dv .
$$
Choose $C_0$ large enough that $-2C_0 L_i^3\le Z_i\le0$.
This is Lipschitz with
$$
 Z_i'(u)\le C(1+R_i^2/L_i)
 -c\Delta_i^{-1}\int_{u-\Delta_i}^{u} I_{*,i}(v)dv . \tag{2}
$$
The derivative is a difference of endpoint values. No space
derivative of entropy is needed.

## 2. Joining centers and dates

Take a smooth partition in log time subordinate to
$7/8<t/T<1$, using geometrically spaced $T$ with ratio close
to one. At the final horizon allow the last chart to include
its upper endpoint. Overlap and $t$ times the derivatives are
uniformly bounded. In each chart use the scaled price coordinate
$p=(x-x_0)/\sqrt T$. Partition this line with centers $p_i$
and support $|p-p_i|\le w_i/4$, where $x_i=x_0+\sqrt T p_i$.
The partition can be chosen with bounded overlap and derivatives
bounded by $C/w_i$: use a fine uniform grid after the change
$p\mapsto\int_0^p b(\sqrt{1+v^2})^{-1}dv$. Indeed the width
is positive and has bounded Lipschitz constant, so on sufficiently
short transformed intervals the widths are comparable.

For an active chart $R_i\asymp R$. More precisely the additive
change of scaled price is at most $1/4$ and the time scale factor
lies in $[7/8,1]$, giving $1/2\le R_i/R\le2$.
The function $b$ equals one up to its decreasing tail and has
absolute logarithmic slope in $\log R$ at most one there.
Thus $b(R)\le2 w_i$ and the price interval in $\mathcal B$
lies within the plateau of the cutoff of radius $4w_i$ in base
units. Also $uD\le\Delta_i$ and
$\Delta_i^{-1}\ge c_A R^2$. The change of units gives
$$
 \int_{u-\Delta_i}^u I_{*,i}(v)dv\ge c\mathcal B(t,x)
$$
since the scaled slice Fisher is $4T J$ and the price widths
are comparable. In particular this comparison includes the entire
last interval, without a choice of favorable date.

Let $\Phi$ be a positive constant multiple of the partition
average of the $Z_i$. Use (2) and choose the multiple large
enough for $K$. Time partition derivatives cost $O_{K,A}(L^3)$,
since the spatial partition is fixed within each chart. Spatial
derivatives cost at most $C_{K,A}L^3/w_i$ in scaled units.
This proves (1). The partitions are locally finite and on bounded
price regions away from zero the time Lipschitz bounds follow
directly from the delayed averages.

## 3. Conditional application to the weighted energy

Suppose the remaining hypotheses of the two-energy argument
hold, including the initial exponential estimate and a positive
slice metric $w_0$ with the required chi-square accuracy, regularity,
polynomial upper bound and local translation bounds. If for the
fixed energy constant $C_1$ sufficiently large,
$$
 t(\partial_t\log w_0+2C_1|\nabla\log w_0|^2)
 \le C_\eta+\eta R^2+K R^2\mathcal B
$$
for every $\eta>0$ with fixed $K$ (or a fixed sufficiently small
critical coefficient), then $w=e^\Phi w_0$ removes the last cost.
Indeed apply (1) and the squared triangle inequality. All added
positive remainders are $o(R^2)$ uniformly in the wings.
Keep the time derivative signed until after the combination.
Spatial derivatives have the same fixed energy coefficient as
before. Slice coercivity is homogeneous under the scalar multiplier,
the upper tail bound only improves, and local comparability
persists because $\Phi$ is locally Lipschitz and locally bounded.
The critical argument thus applies with the usual one-date
conclusion and separate fixed-mean path restart.

This does not show that a suitable $w_0$ exists under the signed
budget hypotheses. In particular an integrated spatial average
over width $\sqrt t L^4/R$ need not control the conditional profile
at its center, or averages over much narrower price windows.
Nor does this argument pay a cost growing as an unbounded function
of the inverse exceptional threshold. The assumptions on the
multiplier, scalar score and weak densities remain. No Lean check
is claimed.

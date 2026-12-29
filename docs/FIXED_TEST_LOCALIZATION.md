# A fixed test for temporally measurable multipliers without a growth threshold

Use the joint point setting and all background inputs of
[two moment localization](TWO_MOMENT_LOCALIZATION.md), including
full (H), bounded ellipticity, strict correlation gap, bounded drift,
uniform spatial Lipschitz bounds, exponential reference score with
dyadic bounds, trace, density, kernel and strip comparison inputs.
Replace its multiplier time modulus and second moment requirement
as follows. Let $F(x,y)$ be bounded Lipschitz, independent of time.
Write $n=R[V], f=R[F], j=R[F^2], w=j-f^2$, and $D=R[FV]$.
Assume for some $0\le\kappa<1/2$ that

* $n,f,j$ have spatial Lipschitz constants at most $Ct^{-\kappa}$.
* For every fixed $K$, the spatial oscillation of $D$ over distances
  at most $Kt$ tends uniformly to zero as $t\downarrow0$.
* $v=\operatorname{Var}_R V\le C w$ and for each $d>0$,
  $w\ge d$ implies $D-fn\ge c_d>0$.

Essential time bounds suffice. Then the joint laws agree at each
date and subsequently on path space. There is no numerical threshold
on the entropy growth exponent. Unlike the moving profile criterion,
this uses additional spatial moment control and a stationary test.

## 1. Elimination with a time-dependent coefficient

Use section 1 of two moment localization through monotonicity of the
limiting scalar profile. Write $h=t/(1+|x-x_0|)$, $s=t+h^2u$,
$M_\phi(u)=\int Q_u\phi$ as there, and take centers with $w(t,x)\ge d$.
The tests $\phi F,\phi F^2$ after spatial mollification at radius $h$
give $f(s,x)-f(t,x)=O(u)+o(1)$ and similarly for $j$, uniformly
for $0\le u\le1$. Indeed the leading price second derivative term
is bounded by boundedness of $V/n$ and local bounds on $Q_u$.
All other generator terms cost $O(h)$ in scaled time. Spatial
variation of the moments on scaled compacts costs $O(ht^{-\kappa})$.
Divide by a fixed positive scalar test mass as in the linked proof.
Thus $w(s,x)\ge d/2$ for small fixed $u$ and sufficiently late
sequence indices, almost everywhere in the intervening time interval.

For the first test retain the leading coefficient at its **current**
date. The spatial oscillation assumption and the bound on $n$ give
$$
 f(s,x)M_\phi(u)-f(t,x)M_\phi(0)
 =\tfrac12 M_{\phi''}(0)\int_0^u a_r D_r/n_r\,dr
 +O_\phi(u^2)+o(1),
$$
where subscripts mean evaluation at $(t+h^2r,x)$.
Here $M_{\phi''}(r)=M_{\phi''}(0)+O_\phi(r)$ by the scalar equation.
Subtract $f(s,x)$ times the scalar increment and replace that
coefficient inside the integral by $f_r$, costing $O(u^2)+o(1)$.
This gives
$$
 [f(s,x)-f(t,x)]M_\phi(0)
 =\tfrac12 M_{\phi''}(0)\int_0^u a_r(D_r-f_r n_r)/n_r\,dr
 +O_\phi(u^2)+o(1).
$$
The integral is common to all tests and at least $c'_d u$.
Eliminate the left coefficient with a second test of positive mass,
divide by the integral, pass to the sequence limit and then send
$u$ to zero. This yields $Q''=\lambda Q$. Positivity and monotonicity
on the line give a single exponential or a constant. In particular
the scalar midpoint conclusion holds uniformly at $w\ge d$ on good
dates. This argument never compares two temporal values of $V$.

## 2. Entropy localization

Use sections 2–4 of two moment localization with $w$ defining
the high region and the cutoff. Its spatial variation on enlarged
cells is $o(1)$ and $|\chi_x|\le C_d t^{-\kappa}$. In the low region
$v\le 2Cd$, so the variance discount there uses $2Cd$ instead of
$2d$ and its logarithmic denominator still diverges. In the high
region only the midpoint conclusion, the spatial covariance bound
from $n$, and the retained score and strip inputs are used.
The scalar form is unchanged, since the cutoff is inserted after
the entropy derivative is computed. The same backward contradiction
therefore gives equality of the one-time laws. The retained
fixed-coefficient strip comparison and continuity at zero give
equality of trajectory laws separately.

## 3. An example requiring only the original first mean bound among the moment bounds

Take $F=\tanh y$. Let the multiplier switch measurably among
$$
 V_0=2+F,\qquad V_k=2+F+F^k/(4k),\quad k\ge2,
$$
each index occurring on a set of positive measure in every open
time interval. Such a partition follows by assigning disjoint
positive-measure nowhere dense compact sets recursively to every
pair of index and rational interval, then assigning the remainder
to index zero. The slopes lie in $[3/4,5/4]$, giving both variance
and covariance conditions by independent copies.

Use weak continuity of sections on positive strips as in
[temporal recovery](TEMPORAL_PROFILE_RECOVERY.md). Approaching each
date through the times of index $k$ outside the null exceptional
set transfers the bound on $n$ to $R[V_k]$ simultaneously for
every fixed index with the same constant. Thus $f=R[V_0]-2$
and $R[F^k]=4k(R[V_k]-R[V_0])$ have spatial bounds respectively
$Ct^{-\kappa}$ and $8kCt^{-\kappa}$. In particular $j$ qualifies.
At index $k\ge2$, $D=2f+j+R[F^{k+1}]/(4k)$, so even its
Lipschitz constant is uniform in the index after factoring out
$t^{-\kappa}$. At zero omit the last term. The multiplier has
no uniform small-time forward modulus, since indices zero and two
occur arbitrarily close together. This verifies the reduction of
the moment conditions, not the original reference bound or other
background hypotheses. No Lean verification is claimed.

# Recovering the test mean from temporal limits of the multiplier

Use [moving covariance profiles](MOVING_COVARIANCE_PROFILE.md) with
its background assumptions, including the bound on $n=R[V]$.
Use weak continuity in time of the conditional factor laws at fixed
prices on positive strips. It suffices to have this at a dense set
of prices with weak continuity in price at fixed times. For continuous
joint densities and continuous strictly positive price density this
follows by Scheffé's lemma when the sections integrate to the price
density everywhere. Retain the spatial and time translation bounds
on the bounded test $F$.

The following primitive conditions replace the covariance tests and
the separate spatial bound on $R[F]$.

1. At fixed $(t,x)$ put $a=F(t,x,y)-F(t,x,z)$ and
   $b=V(t,x,y)-V(t,x,z)$. Require $ab\ge0$ and for every $r>0$
   a uniform $\delta_r>0$ such that
   $|a|\ge r\Rightarrow |b|\ge\delta_r$ and
   $|b|\ge r\Rightarrow |a|\ge\delta_r$.
2. At almost every $t>0$, for each integer $j\ge1$, approximate
   $F(t)$ uniformly to error $1/j$ by
   $$
   b_j(x)+\sum_{i=1}^{m_j} c_{ji}(x)V(u_{ji},x,y),
   \qquad |u_{ji}-t|<\min(1/j,t/2).
   $$
   The sum of bounded Lipschitz norms of all coefficients including
   $b_j$ is bounded independently of $t,j$. The choice must remain
   possible after excluding any null set of sampling times.
   Use the time translation proof with almost-everywhere versions
   of the spatial bounds, or impose this condition at every date.

Then the same conditional uniqueness conclusion holds. In particular
the growth restriction remains $P<1+(1-2\kappa)/(1-\alpha)$.
This criterion does not remove the original bound on $n$.

## Verification

For two independent conditional draws the variances are half the
expectations of $a^2,b^2$ and the covariance is half the expectation
of $ab$. If $E[a^2]\ge2d$, the event $|a|\ge\sqrt d$ has probability
at least $d/(4\|F\|_\infty^2)$ in the nonconstant case. There
$ab\ge\sqrt d\,\delta_{\sqrt d}$. Starting instead from $E[b^2]\ge2d$
gives a positive lower bound on $E[a^2]$ in the same way. These
are exactly the covariance tests. Conversely if the tests are
required uniformly for **every** probability on the factor space,
equal masses on $y,z$ give $w=a^2/4$, $v=b^2/4$ and $p=ab/(4n)$.
The tests and uniform bounds on $V,F$ then force condition 1.
This necessity concerns the distribution-free version only.

Exclude times where the spatial estimate on $n$ fails. Form
$$
 f_j(x)=b_j(x)+\sum_i c_{ji}(x)n(u_{ji},x).
$$
Its Lipschitz constant is at most $C(1+t^{-\kappa})$ by the
coefficient budget. For each fixed price the difference from
$R(t,x)[F(t,x,\cdot)]$ is at most $1/j$ plus a constant times
$$
 \sup_{|u-t|<1/j} d_{\rm BL}(R(u,x),R(t,x)),
$$
where the bounded Lipschitz distance tends to zero by weak
continuity and the uniform spatial bounds on $V$ control all
the tests simultaneously. Pointwise passage to the limit proves
the required spatial estimate. With continuity only on a dense
set, extend the estimate by spatial continuity. Null dates can be
discarded for the slab integrals and the finitely many translated
endpoint tests on each slab. The backward cutoff uses the spatial
estimate only in a time integral.

## Example with nonlinear maps at every sampling date

Let $F(t,x,y)=\cos(\pi\log_2 t)\tanh y$ at positive times.
Take a measurable set $A$ with both $A$ and its complement of
positive measure in each open time interval. Such a set exists:
enumerate the rational subintervals, at each step place two disjoint
compact nowhere dense sets of positive measure inside the interval
away from all earlier sets, and take the union of the first sets.
Put $V=2+F+\beta F^3$, with $\beta=1/8$ on $A$ and $1/4$ elsewhere.
The slope bounds give condition 1. Approaching any positive time
through the two sets gives uniform limits $V_1,V_2$ since $F$ is
continuous in time in supremum norm there. Then
$2V_1-V_2-2=F$, proving condition 2 even after null deletions.
The test satisfies (T) as in the linked note. Neither sampling
map needs to be affine. This verifies only the primitive reduction,
not the background estimates for solutions. No Lean verification
is claimed.

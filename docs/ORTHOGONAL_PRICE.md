# Ordinary relative entropy with an orthogonal price projection

The [signed mixed flux proof](SIGNED_MIXED.md) removes the dispersion threshold below while retaining the score assumption.

## Conditional path uniqueness

Use [the joint trace hypotheses](MIXED_TRACE.md) for two calibrated
laws with densities $p,r$, including finite initial factor support,
and the positive-strip regularity and Gaussian reference lower bound
of [price comparison](PRICE_CURRENT.md). Here $m,n$ are conditional
means of $V$ under $p,r$. Allow $V(t,x,y)$ uniformly spatially
Lipschitz, bounded above and away from zero, continuous at the initial
sites as in the trace theorem (retain its continuity assumption at
all initial-time factor locations). Keep (H), bounded spatially
Lipschitz $b,d,\rho$, uniformly positive $d$, and
$|\rho|\le\kappa<1$, including constant nonzero correlation.

Write $P=p/q,R=r/q$, use brackets for expectation under $P$,
and $\|g\|_*^2=\int(P+R)g^2dy$. Impose the following additional
conditions almost everywhere on the whole horizon.

* $\sqrt{m\langle 1/V\rangle-1}\le\theta<2(1-\kappa^2)$.
* Put $F_x=\partial_x\log r$, $F_y=\partial_y\log r$
  (joint reference scores), $\sigma=\|V-m\|_*$ and
  $K=1+\|(V-m)F_x\|_*+\sigma(\|F_x\|_*+\|F_y\|_*)$.
  Require $K^2\le A(t)(1+|x-x_0|^2/t)$ with $A\in L^1(0,T)$.

Then the original path laws coincide. There is no separate residual
current assumption. The score hypothesis is a pair condition, and
must not be inferred just from the initial atom. For example, a
sufficient small-time regime is conditional fourth-root fourth
moments of $V-m$ bounded by $Ct^\alpha$ for some $\alpha>0$ and
those of both scores bounded by $C(1+|z|)/\sqrt t$ under $P+R$,
$z=(x-x_0)/\sqrt t$. Indeed Hölder gives the second condition near
zero and $\theta$ can be made arbitrarily small there by the identity
$m\langle1/V\rangle-1=\langle(V-m)^2/V\rangle/m$.
This regime need not hold for different initial multiplier levels.
No conclusion for unbounded multipliers follows.

## Flux difference

Use ordinary relative entropy $E=\iint p\log(p/r)$, $f=p/r$,
$U=\partial_x\log f$, $Z=\partial_y\log f$. Let
$A_p=aV/m$, $c_p=\rho\sqrt{A_p d}$, and similarly for $r$.
Define $\delta=1-n/m$ and $\gamma=1-\sqrt{n/m}$.
Write $H^2=\int(\sqrt P-\sqrt R)^2dy$.
On a positive strip, the contribution per price to $2E'$ divided
by $q$ is
$$
 -\langle A_p U^2+2c_p UZ+dZ^2\rangle
 +\left\langle U\left[A_r\delta_x+
 \delta((A_r)_x+A_r F_x+A_r)+
 2\gamma((c_r)_y+c_r F_y)\right]\right\rangle .
$$
Indeed use the same generator with coefficients of $p$ on both
laws first. Its diffusion gives the negative quadratic form by the
chain rule and its drift cancels. In the remaining reference term
$A_r-A_p=\delta A_r$ and $c_r-c_p=\gamma c_r$.
Integrate the price second derivative once in price and the mixed
derivative once **in the factor**, so no derivative of $\gamma$
appears. The log-price drift gives $+\delta A_r U$.
Cutoffs and the same positive-strip testing as in price comparison
apply, with no derivative of $V$ in time.

## Centering the mean derivative

Factoring the square-root difference gives
$|m-n|\le\sqrt2\sigma H$ and hence
$|\delta|+|\gamma|\le C\sigma H$.
By differentiating $\int(p-r)dy=0$ and the means,
$$
 m_x-n_x=\langle(V-m)U\rangle+
 \int(P-R)[V_x+(V-m)F_x]dy+(n-m)q_x/q .
$$
Indeed the subtracted constant $m$ in the derivative of the densities
multiplies zero. Also $q_x/q=\int R F_x$ and
$|n_x|\le C(1+\|F_x\|_*)$. Therefore
$$
 \delta_x=\frac n{m^2}\langle(V-m)U\rangle+O(KH)
$$
by $\delta_x=n(m_x-n_x)/m^2-\delta n_x/m$.
The remaining price and mixed flux errors cost at most
$CKH\sqrt{\langle A_p U^2\rangle}$, using bounded spatial
derivatives of the primitive coefficients and uniform ellipticity.

## Orthogonality saves a factor two

Use probability $d\mu=(V/m)Pdy$ and $g=1-m/V$. Then
$\mu(g)=0$, $\mu(g^2)=m\langle1/V\rangle-1$. The principal
mean correction is precisely
$$
 \frac n{m^2}\langle A_r U\rangle\langle(V-m)U\rangle
 = a\,\mu(U)\mu(gU).
$$
Since $\mu(gU)=\mu(g(U-\mu(U)))$, Cauchy-Schwarz and twice-product
absorption bound its absolute value by
$a\theta\mu(U^2)/2=\theta\langle A_p U^2\rangle/2$.
The mixed square leaves at least
$(1-\kappa^2)\langle A_p U^2\rangle$ by completing the square
in $Z$. Thus the strict gap absorbs the flux errors by Young, giving
$$
 2E'\le C\int q K^2 H^2dx .
$$
Now $H^2\le2$ and $\int qH^2\le E$. The Gaussian splitting of
price comparison yields the Osgood inequality with integrable
coefficient. The [mixed trace](MIXED_TRACE.md) and lower bound
supply $\liminf_{t\downarrow0}E(t)=0$. Hence $E=0$ at every
positive time. Equality on trajectory space follows by fixed-mean
uniqueness on positive strips, as in mixed comparison.

This result does not derive either conditional dispersion or score
bounds from (H), (L), (C). In particular the score bound is designed
to handle the critical time singularity through small conditional
variation, which is an additional requirement.

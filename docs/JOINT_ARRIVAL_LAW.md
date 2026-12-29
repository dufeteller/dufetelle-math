# The joint arrival law at several backward dates

Use the autonomous assumptions and the good marked cells of
[scalar bridge splitting](SCALAR_BRIDGE_SPLIT.md), keeping the
original positive conditional variance mark at the outward endpoint.
We work here with the actual entropy radii, deterministic on each
slab for a fixed pair of laws. Unlike the scalar note, the transition
densities below are those of the reference **joint** law, with only
terminal price conditioned. Use the positive strip Markov kernels of
the fixed reference coefficients. No Markov assumption is made on
its price projection.

## Statement on extracted profiles

Write $H=s/L$, let $l$ be the outward endpoint and put
$$
 A_j(u)=H^{-2}\int_{t-uH^2}^t a(r,x_l)\,dr,\qquad
 D_j(u)=(l-X^{\rm out}_{t-uH^2})/H .
$$
Here $j$ indexes the sequence of slabs and the starting price has
outward coordinate zero. Extract $A_j\to A$ locally uniformly by
ellipticity and boundedness. Write $Q$ for the terminal scalar
density ratio limit, $\mu$ for the terminal conditional multiplier
limit, $n_*=\int z\,\mu(dz)$ and $Q(w)=\int e^{-pw}\nu(dp)$ as
in the scalar note. Put $\mu^\circ=\mu|_{\{z\ne n_*\}}$ and
$b=\mu^\circ(\mathbb R)$.

After the good-date refinement below, conditional on terminal price
$l$, the finite-dimensional limits of the multiplier and $D_j$ are
as follows. Draw $(Z,P)$ with law
$$
 \mu^\circ(dz)\delta_0(dp)
 +\delta_{n_*}(dz)\,[\nu(dp)-b\delta_0(dp)] . \tag{1}
$$
Then the multiplier stays equal to $Z$ at every fixed sampled
backward time, and with an independent standard Brownian motion
$\mathcal B$ the limiting displacement is
$$
 D(u)=P A(u)+\sqrt{Z/n_*}\,\mathcal B_{A(u)} . \tag{2}
$$
In particular the drift is shared across dates. Nonzero drift
requires the mean multiplier. The scalar bridge of the earlier
note has a different noise mixture.

## 1. Earlier good dates and their profiles

For each fixed positive integer $K$, require the earlier date
$t-KH^2$ also to satisfy the good-date conditions of
[multiplier classification](MULTIPLIER_LAYER_CLASSIFICATION.md)
and [first mean time rigidity](FIRST_MOMENT_TIME_RIGIDITY.md).
This costs a vanishing fraction for any finite list, by translation
on an enlarged slab. Require a slowly increasing number by diagonal
selection, keeping all shifts inside the enlarged slab. The actual
radius is fixed before selecting dates; this argument does not
take a union over a continuum of shifts. The physical scale $H$
is comparable to the local scale throughout the active annulus.
The endpoints remain in an enlarged polynomial window.

Extract the earlier scalar profiles $Q_K$ normalized by their own
central density. With $c_K$ the earlier to terminal central density
ratio limit, $0<c_K<\infty$: the upper and lower scalar convolution
bounds at duration $KH^2$ from a good earlier date give both
comparisons, with constants depending on $K$. Time rigidity starting
there and the spatial mean bound give the same limiting mean $n_*$
throughout the interval on bounded scaled price sets.
In units of the terminal central density the earlier price and
multiplier measure therefore has the form
$$
 dw\,[\sigma_K(dz)+(c_KQ_K(w)-b_K)\delta_{n_*}(dz)] ,\qquad
 b_K=\sigma_K(\mathbb R),
$$
where $\sigma_K$ is supported off the mean in the sense of giving
zero mass to the mean. This is precisely the off-mean identity.
The scalar Gaussian translation argument of the scalar bridge note
applies also at the earlier date, without needing a shoulder for
the representation itself. Hence $c_KQ_K(w)$ is the bilateral
Laplace transform of a compactly supported positive measure
$\nu_K$ on $[0,\infty)$. Its zero atom is at least $b_K$ by
letting $w\to+\infty$.

## 2. Propagation to a pinned price

Between any fixed ordered dates in the scaled interval the limiting
price kernel at label $z$ is the centered Gaussian with variance
$(z/n_*)$ times the corresponding increment of $A$.
Here is the justification for finite products, including the last
transition to an exact price. At each step freeze the joint spatial
coefficient at the step's starting point, keeping time measurable.
The integrated error bound of [forward variance lag](FORWARD_VARIANCE_LAG.md)
is $O_K(Ht^{-\kappa})$ times a wider normalized price Gaussian
in scaled units, uniformly in the starting factor. The terminal
step uses that density estimate at the pinned price, integrating
the final factor. Earlier steps use it in factor total variation
at each price. Telescoping a fixed number of factors gives vanishing
error since products of the wider Gaussians integrate against the
earlier scalar ratio bound $C_K\exp(C_K|w|+C_K H^2 w^2/t)$
with bounded result. The same domination discards unbounded scaled
price displacements by first enlarging a compact set. Gaussian
factor increments of physical order $H$ allow every sampled
multiplier to be replaced by the initial label for bounded Lipschitz
tests, with vanishing integrated error by the same wider kernels.
On compacts the integrated price covariance then converges uniformly
to the stated label-dependent variance by mean rigidity and spatial
Lipschitz continuity. These arguments also apply to continuous
label tests by uniform approximation on the bounded label interval.
This proves convergence of the finite products without identifying
a scalar Markov transition for the original price.

In particular convolution preserves the constant density of every
off-mean label. At the terminal date this gives
$\sigma_K=\mu^\circ$ and $b_K=b$. At the mean label each exponential
mode $e^{-pw}$ propagates over the full interval by multiplication
by $e^{p^2 A(K)/2}$. Uniqueness of Laplace transforms gives
$$
 \nu(dp)-b\delta_0(dp)=
 e^{p^2 A(K)/2}[\nu_K(dp)-b\delta_0(dp)] .
$$
This also proves positivity and normalization in (1).

## 3. Common drift and the distinction from a scalar bridge

Pin the final scaled price at zero. With a constant earlier
off-mean density, reversing the symmetric Gaussian increments
gives independent centered increments at that label. For an earlier
mean mode $e^{-pw}$, the initial price coordinate equals minus
the sum of the backward displacement increments. The exponential
therefore tilts each Gaussian independently by $e^{p\Delta D}$.
Completing squares shifts each mean by $p\Delta A$ and the product
of normalizers is $e^{p^2 A(K)/2}$, already included in (1).
This proves (2) for any finite list by choosing a larger integer $K$.

For example the limiting joint and scalar displacements have equal
first and second moments at each date, since $E Z=n_*$. But their
fourth moments differ by exactly
$$
 E[D(u)^4]-E[(P A(u)+\mathcal B_{A(u)})^4]
 =3 A(u)^2\operatorname{Var}_{\mu}(Z)/n_*^2 .
$$
Indeed $P^2(Z-n_*)=0$ by (1). This is strictly positive at the
retained variance peaks. These are moments of the limiting laws.
The construction identifies finite-dimensional limits only and
does not assert tightness on the infinite time axis or exclusion
of these profiles under the primitive hypotheses. No Lean check
is claimed.

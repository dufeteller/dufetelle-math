# Continuous arrival paths and the exact singular mass

Keep the extraction and assumptions of [joint arrivals](JOINT_ARRIVAL_LAW.md).
The results here compare the reference price conditioned at its
endpoint with the scalar Markov bridge. They do not compare two
solutions of the nonlinear problem.

## 1. Tightness at the pinned endpoint

Write $Z_j(u)$ for the actual multiplier at backward time $u$,
and retain $D_j,A_j,H$ from the linked proof. On each fixed
$[0,K]$ with integer $K\ge1$, for all sufficiently large indices
and $0\le v<u\le K$, every $p\ge2$ satisfies
$$
 E_j[|D_j(u)-D_j(v)|^p+
 H^{-p}|Z_j(u)-Z_j(v)|^p]\le C_{K,p}|u-v|^{p/2}. \tag{1}
$$
Here $E_j$ uses the terminal price density disintegration. For a
precise version at the pinned price, use the finite products of
strip transition kernels divided by the terminal density, then
take the continuous modification given by the estimate.

Indeed start the product at backward time $K$, using further
times $u,v,0$ in that order, omitting repetitions. The earlier
price density divided by the terminal central density at scaled
position $w$ is bounded by
$C_K\exp(C_K|w|+C_K H^2 w^2/t)$ from the earlier good date and
central normalization. Conditionally on this starting price the
factor law is a probability. Each joint kernel for a scaled step
$r$ is bounded by
$$
 \frac{C_K}{H^2 r}\exp[-c_K|\Delta(x,y)|^2/(H^2r)] .
$$
The constants are uniform by the rescaled spatial covariance
bound on the fixed time window. Multiply the kernel from $u$ to
$v$ by the increment in (1). Spatial Lipschitz continuity and
autonomy of the multiplier bound the product by a wider kernel
times $C_{K,p}(u-v)^{p/2}$. Integrate the factor variables from
the terminal date back to the starting date, leaving normalized
price Gaussian upper bounds. Their convolution at the pinned
price is bounded by $C_K H^{-1}\exp(-c_K w^2)$, and the initial
price differential contributes $H\,dw$. The resulting integral
is bounded because $H^2/t\to0$. This also handles $v=0$ and
$u=K$ with no inverse power of a vanishing endpoint duration.

The scalar bridge satisfies the same displacement estimate by
the one-dimensional argument. Since $D_j(0)=0$ and $Z_j(0)$
is bounded, Kolmogorov tightness with $p>2$ and the finite-dimensional
identification give convergence in continuous paths on each fixed
compact. Extending constantly after the available backward horizon
$t/H^2\to\infty$ gives convergence on $C_{\rm loc}([0,\infty))$
by compact exhaustion. This is not uniform approximation up to
the physical initial date. Moment bounds of arbitrary order also
justify convergence of the fourth moments at each fixed date.

The joint limit is $(D,Z)$ with $Z$ constant in backward time and
$$
 D(u)=P A(u)+\sqrt{Z/n_*}\,\mathcal B_{A(u)} .
$$
The scalar path limit has unit noise coefficient and drift law
$\nu$. To see the multi-date scalar assertion, repeat the Gaussian
product proof of joint arrivals with the single label $n_*$:
each earlier Laplace mode acquires the factor
$\exp(p^2 A(K)/2)$ at the pin, and reversal tilts all independent
Gaussian increments by the same $p$.

## 2. A price-only statistic on every nontrivial interval

Fix $T>0$ in backward units. For a continuous price path $d$ let
$S_T(d)$ be the limit of sums of squared increments on the uniform
dyadic partitions of $[0,T]$, divided by $A(T)$, with a sentinel
value if no finite limit exists. This is a measurable functional.
Under the joint limit $S_T=Z/n_*$ almost surely. Under the scalar
limit $S_T=1$ almost surely. Indeed condition on the drift and
label. The centered Brownian squared sum has variance bounded
by a constant times $\sum(\Delta A)^2=O_T(2^{-k})$ at level $k$,
since $A$ is Lipschitz. Chebyshev and Borel–Cantelli give convergence.
The drift squared sum vanishes, and Cauchy-Schwarz handles the
cross term. This argument works directly in the limiting laws
without assuming continuity of quadratic variation under weak
convergence.

Let $\mathsf J_T,\mathsf S_T$ be the two limiting price laws on
$[0,T]$, and $b=\mu(\{z\ne n_*\})$. The exact distance is
$$
 \sup_E|\mathsf J_T(E)-\mathsf S_T(E)|=b .
$$
In fact let $\mathsf G_p$ denote the unit-noise law with drift $p$
in clock time. The joint arrival formula gives
$$
 \mathsf J_T=\int\mathsf G_p\,(\nu-b\delta_0)(dp)+\mathsf M_T,
 \qquad
 \mathsf S_T=\int\mathsf G_p\,(\nu-b\delta_0)(dp)+b\mathsf G_0 ,
$$
where $\mathsf M_T$ has mass $b$ and is supported on $S_T\ne1$.
Thus the residuals are mutually singular and the common part
has exactly mass $1-b$. In particular the singular mass of
$\mathsf J_T$ relative to $\mathsf S_T$ is $b$, and the joint
relative entropy with respect to the scalar path law is infinite
when $b>0$. At a peak of variance at least $d_0$ the mass is at
least $d_0/(\sup V-\inf V)^2$ for nonconstant $V$.

## 3. Consequences for finite observations

The total variation distances of the limiting dyadic sample laws
increase to $b$. Indeed the nested evaluation fields generate the
Borel field of continuous paths, and conditional expectations of
the two densities relative to their sum converge in $L^1$ by
martingale convergence. For each fixed grid, weak convergence of
the prelimit sampled laws gives a lower limit of their distances
at least the corresponding limiting distance, by testing bounded
continuous functions and regularity of finite Borel measures.
Thus for each $\epsilon>0$ a single finite grid separates the
two prelimit bridges by at least $b-\epsilon$ eventually along
the extracted sequence. No upper bound for prelimit path distance
follows from this argument.

Finally $D(u)/A(u)\to P$ almost surely in the limiting process
by the Brownian strong law. Thus the full limiting price path
recovers both variables, and $(S_T-1)P=0$ almost surely.
The separation is compatible with equality of one-time calibrated
marginals. It does not contradict nonlinear uniqueness or yield a
counterexample to it. This proof is analytical and not Lean verified.

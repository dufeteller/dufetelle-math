# Normalized price tilts for the full target (H)

Keep the bounded model and smooth multiplier assumptions of
[exponential price tilts](TILTED_WINGS.md), now with arbitrary (H).
Write $D=\operatorname{Var}(V\mid X)/n$, $n=E[V\mid X]$.
For any $R\ge a_*>0$ and small $s$, use either interval
$I=[R/s,2R/s]$ or $I=[-2R/s,-R/s]$. Let $E_{\lambda,t}$ denote
expectation under the joint law weighted by
$e^{\lambda(X_t-x_0)}$ and normalized to have mass one. Then
$$
 \fint_I\fint_s^{2s} E_{\lambda,t}D\,dt\,d\lambda
 \le C_{a_*}\sqrt s .
$$
No spatial regularity of conditional moments is used. The result
averages under tilted price laws and is not an unweighted estimate
on a price annulus.

## Proof

Write $k=(\lambda^2-\lambda)/2$ and $N=E_{\lambda,t}V$.
The product formula applied to the weighted multiplier and then
the quotient rule give
$$
 \partial_t N=k(E_{\lambda,t}[aD]+
 \operatorname{Cov}_{\lambda,t}(a,n))+E_{\lambda,t}(f+\lambda G).
$$
Here $f$ is the drift of $V$ and $G$ its covariation rate with
price. Both are bounded. Indeed the derivative of the normalizing
mass divided by itself is $kE_{\lambda,t}a$, whereas the weighted
price generator term in the numerator involves $a(n+D)$.
Bounded characteristics justify localization for each fixed tilt.
For $|\lambda|\ge2$, $k\ge\lambda^2/4$. Integration in time and
ellipticity give
$$
 \fint_s^{2s}E_{\lambda,t}D\,dt
 \le C\big((s\lambda^2)^{-1}+|\lambda|^{-1}
           +\fint_s^{2s}|\operatorname{Cov}_{\lambda,t}(a,n)|dt\big).
$$
By Lipschitz continuity in (H) and boundedness of $n$, the last
integrand is at most $C\sqrt{\operatorname{Var}_{\lambda,t} X_t}$.
This follows by subtracting the value of $a$ at the tilted price
mean before Cauchy-Schwarz.

Let $K(\lambda)=\log E e^{\lambda(X_t-x_0)}$ at fixed time.
The exponential martingale bound and Jensen imply
$-Ct|\lambda|\le K(\lambda)\le Ct(|\lambda|+\lambda^2)$.
The secants of step $1+|\lambda|$ on both sides bound
$|K'(\lambda)|\le Ct(1+|\lambda|)$. Differentiation is legitimate
by exponential integrability, and $K''$ is the tilted price variance.
Integrating this second derivative over $I$ and dividing by its
length bounds the average variance by $C_{a_*}s$ on the slab.
Cauchy-Schwarz now proves the claim. In particular the covariance
cost is controlled by differentiating in tilt rather than in time
or price.

## Missing comparison

[An explicit smooth target](TILT_OBSTRUCTION.md) shows that uniform interval coverage by these tilts fails even under (H).

The estimate would control an annulus if the mixture of tilted
marginals had a suitable lower density there. The bound on the
average variance of the tilted laws does not itself imply that
lower density. The Gaussian completion in the separable argument
uses a different tilt after a spatial change of coordinates.
No such coverage assertion or general uniqueness conclusion is
made here.

The Lean module checks the normalized algebra and integrated
scalar absorption step. The stochastic estimates remain analytical.

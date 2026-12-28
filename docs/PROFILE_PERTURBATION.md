# Unbounded nonmonotone profiles with price and time dependence

This is a perturbative extension of the [price feedback theorem](PRICE_FEEDBACK.md).
It works in the original ordering of the factor even if the price
multiplier changes its order. It does not use a change of state variable
depending on the price.

The [logarithmic correlation argument](LOG_CORRELATION.md) replaces the small correlation assumption by a boundary drift condition under additional coefficient regularity.

## Statement

Keep all assumptions of that theorem except the formula $V=Y$.
In particular the reference test and conditional moment bounds are
still on the law of $v=Y/B(t,x)$, not on the law of the new multiplier.
After a common positive time-price scaling take
$$
 V(t,x,y)=B(t,x)\phi_{t,x}(y/B(t,x)),\qquad
 \phi(v)=v+u(v),\qquad u(v)=\int_0^v p(z)\,dz .
$$
Here $p$ is Borel in all variables, with a fixed finite uniform bound
$K_0$, and uniformly in time and price
$$
 \int_0^\infty (1+\log_+ v)|p(v)|^2\,\frac{dv}{v}\le \delta^2 .
$$
The letter $p$ in this note denotes the profile derivative perturbation,
not a moment exponent. For sufficiently small $\delta$ and sufficiently
small correlation in the norm of the preceding theorem, the calibrated
solutions have identical path laws. The thresholds depend on the
uniform data. There is no smallness requirement on $K_0$ itself.
No time or price derivatives of $p$ are used.

For example take $p=-2$ on $[r(t,x),r(t,x)+h(t,x)]$ and zero
elsewhere, with arbitrary Borel $1\le r\le2$, $0<h\le h_0<1$.
The squared integral is at most $4(1+\log 3)h_0$. The multiplier
decreases on this interval, increases outside it and tends to infinity.
This is an example of a profile, not a construction of a reference
solution. Smooth negative bumps with the same bound also work.

## Exact secant and error

Use the notation of the price feedback proof. At a fixed time-price
section let $P_i$ be the two laws of $v$, $d_0$ their CDF difference,
$m,n$ their means and $S=n-m=\int d_0$. Let $G,H$ be the CDFs of
the **second** law tilted respectively by $v,\phi$, and let $e,e_\phi$
be the two CDF differences under the respective tilts. Define
$m_\phi,n_\phi$ as the means of $\phi$.
Cauchy-Schwarz gives $|u(v)|\le \delta v/\sqrt2$. Take
$\delta<1/2$. Hence $\phi$ is positive, the two types of means are
comparable, and
$$
 |H-G|\le 4\delta\min(G,1-G).
$$
Indeed apply the relative error estimate separately on each side
of the level, including the normalization of the whole mass.

Write $W=\max(v^{-2-\eta},1)$ with the small fixed exponent chosen
in the preceding proof, $E=\int Wv d_0^2$, and define the dual norm
$\|f\|_*^2=\int W f^2/v$. Integration of CDFs gives
$$
 m_\phi e_\phi-m e =
 u d_0-(1-H)\int_0^v p d_0+H\int_v^\infty p d_0+(H-G)S .
$$
In particular $|n_\phi-m_\phi-S|\le\delta\sqrt E$ by
$\int p^2/(Wv)\le\delta^2$. The first term of the identity costs
at most $\delta\sqrt E$ in the dual norm. For the other terms use
$G(v)\le C v^{1+\alpha}$ below one and $1-G(v)\le C v^{1-s}$
above one, from the reference moments in the
[moving correlation argument](MOVING_CORRELATION.md).
The same bounds hold for $H$ and its tail. Thus the last term costs
at most $C\delta |S|$ since $\eta<2\alpha$.

For either primitive of $p d_0$ the pointwise absolute bound
$\delta\sqrt E$ suffices wherever its prefactor is $H$ below one or
$1-H$ above one. The two remaining pieces have the estimates
$$
 \int_0^1 v^{-3-\eta}\left|\int_0^v p d_0\right|^2dv
 \le E\int_0^1 p(z)^2 z^{1+\eta}
              \int_z^1 v^{-3-\eta}dv\,dz\le E\delta^2/(2+\eta),
$$
$$
 \int_1^\infty v^{-1}\left|\int_v^\infty p d_0\right|^2dv
 \le E\int_1^\infty p(z)^2\log z\,dz/z\le E\delta^2 .
$$
These follow directly by weighted Cauchy-Schwarz and Tonelli.
Consequently
$$
 \|m_\phi e_\phi-m e\|_*\le C\delta(\sqrt E+|S|),\qquad
 m_\phi\int Wd_0 e_\phi\ge c_1(E+S^2)
$$
by the unperturbed strict reserve and absorption for small $\delta$.
This conclusion uses only the dual norm of the difference. The
unperturbed upper primitive need not have finite dual norm.

## Nonlinear price and mixed estimates

For $m$ bounded below by the fixed small threshold of the preceding
argument, the dual error contributes at most $C L\delta^2(E+S^2)$
to the squared norm of the numerator on $0<v<L$ with weight $W$,
for $L\ge1$. Combine with the old numerator bounds and divide by
$m_\phi^2$. This gives the same lower flux and truncated price bounds
with $P_*=\int Wd_0 e_\phi$. For small $m$, the annular lower bound
$E\ge c m^{-\eta}$ is unchanged. The competing tilted CDF is bounded
by $\min(1,Cv/m)$, so the lower cost is $O(m^{-1-\eta})$ as before.
Above one use $|e_\phi|\le1$ and the mean separation.
In physical coordinates $P=a q^2 B P_*$ and $|J_{\rm pr}|\le Cq$.

In the mixed measure replace the coefficient $\rho\sqrt{ag}$ by
$\rho\sqrt{ag}\sqrt{\phi(v)/v}$ and the physical means by
$Bm_\phi,Bn_\phi$. The extra factor is bounded and uniformly
Lipschitz in $\log v$ since
$v(\phi/v)'=p-u/v$ almost everywhere. The mixed test estimate now
uses $|n_\phi-m_\phi|\le |S|+\delta\sqrt E$. All reference bounds
used there concern the same underlying $P_2$. Thus the estimate
persists, with its constant allowed to depend on $K_0$. The exponent
in the Osgood modulus is unchanged.

## Weighted restart

Here the linear CDF difference $F$ need not vanish at infinity.
In physical coordinates let $w=y^{-2-\eta}$ and write
$V=y+\widetilde u(y)$, $\widetilde u(y)=B u(y/B)$.
The extra term in the unnormalized linear flux is
$$
 R(y)=\widetilde u(y) F(y)-\int_0^y p(z/B) F(z)\,dz.
$$
With $E_0=\int wy F^2$, the same lower primitive calculation now
on the entire half-line gives
$$
 \int_0^\infty w R^2/y\le C\delta^2 E_0,
$$
since $\int_0^\infty p(z/B)^2 dz/z\le\delta^2$ by scale invariance.
The unperturbed lower primitive pairing controls $E_0$ before division
by the mean. This absorbs $R$ for small enough $\delta$ and retains
the reciprocal-weight flux bound in the linear restart. The fixed
denominator is bounded below by the scale and reference hypotheses.
The mixed measure at a restart has only its first term and the same
log derivative estimate applies. The weighted mass at infinity is
handled by the same annular transfer as in the price feedback theorem.
Consequently equality of joint marginals and cylinder induction
give equality of path laws.

ProfilePerturbation records scalar identities and estimates. The
weighted integral bounds, comparison argument and path-law conclusion
are paper proofs. The reference assumptions and the perturbation
condition have not been derived from HLC.

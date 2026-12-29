# A common ordering of factor states suffices for the delayed switch

Retain the joint point, bounded ellipticity, autonomous factor,
scalar doubling and one-sided nonconcentrating Fisher assumptions of
[delayed mean](DELAYED_CONDITIONAL_MEAN.md). Keep uniform factor
Hölder continuity of $V$ for the entrance argument. Replace all
differentiability requirements on $V$ by the following sufficient
condition on a short initial interval.

There is a bounded uniformly continuous real score $U(t,l,y)$.
At each $(t,l)$ write $u=U(t,l,\cdot)$ and $v=V(t,l,\cdot)$.
For any two states the differences satisfy
$$
 (u(y)-u(z))(v(y)-v(z))\ge0,\qquad
 |v(y)-v(z)|\le \omega(|u(y)-u(z)|)
$$
with a common nondecreasing modulus tending to zero at zero.
The nonlinear path-law conclusion of the parent argument persists.
For example one may take $U=V$ for uniformly continuous multipliers.
Another example is
$V=c(t,l)+b(t,l)F_{t,l}(\cos y)$ with measurable bounded $c,b$,
$b\ge0$, uniformly bounded nondecreasing uniformly Lipschitz
$F_{t,l}$, joint measurability and a uniform positive lower bound.
No continuity of these parameters in price or date is needed.
The proof below changes only the initial switch.

## A positive measure of the cost

At each date and price let $J=\operatorname{Cov}_{\pi}(u,v)/n$
where $n=\pi(v)$. For independent samples from the slice the
covariance is half the expectation of the product of differences.
Consequently $0\le J\le C$, and for every $\delta>0$
$$
 \|(v/n-1)\pi\|_1\le C(\omega(\delta)+J/\delta).
$$
Indeed use Jensen and split the pair at score separation $\delta$.
The large-separation contribution is bounded by the product of
differences divided by $\delta$ thanks to the sign condition.

Use the wide bump, $Q,d,L,R$ of the parent proof. Define the signed
price measure at each date $s$, with $d=d(s,x)$, by
$$
 d\mu(l)=a(s,l)(\chi''-\chi')\,dq_s(l)/(2Q).
$$
Section 1 there gives **separate** bounds
$\|\mu\|\le C/d^2$ and $\|\mu^-\|\le C/(Ld)^2$.
The latter follows from the pointwise lower bound relative to the
bump before integration. Put $I(s,x)=\int J(s,l)d\mu^+(l)$.
There is no freezing of $v$ at the center of the bump.

## A smooth test with fixed accuracy

Extend $U$ by clamping time to the interval (using the uniform
continuous extension at zero). Convolve in all variables to obtain
a smooth $W$ within $\epsilon\le1$ uniformly, with bounded derivatives
depending on $\epsilon$. Define $m=E[\chi W]/Q$. In the wings,
$$
 |m_s-I|\le [C(\epsilon+L^{-2})+C_{L,\epsilon}R^{-1/2}]d^{-2},
 \qquad \sqrt s |m_x|\le C_{L,\epsilon}\sqrt R .
$$
Indeed the pure price bracket at $l$ is exactly
$$
 \operatorname{Cov}_{\pi_{s,l}}(W,v)/n(s,l)
       +\pi_{s,l}(W)-m .
$$
The first term differs from $J$ by $C\epsilon$. The second is
$O_{L,\epsilon}(R^{-1/2})$ by the slice trace and the bounded
price derivative of $W$. The same centered second term gives the
spatial estimate by differentiating the test bump. The generator
terms involving derivatives of $W$ cost $C_\epsilon(1+d^{-1})$,
and the moving test costs $C_L/s$. Thus the leading upper bound
for $s|m_s|$ is $CR^2$ independently of $L,\epsilon$.
On bounded $R$ the central confinement argument still applies.

For the same moving average $G_s$ of the smoothed factor law as
in the parent proof, the pure price bracket at $l$ is the convolution
of $(v/n-1)\pi_{s,l}$ plus the difference between the smoothed
slice and $G_s$. The latter costs $O_L(R^{-1/2})$ in $L^1$.
Bound the negative measure directly and apply the pair estimate
only on the positive measure. Keeping the same mixed and factor costs,
$$
 \|\partial_sG_s\|_1\le C I(s,x)/\delta+
 [C(\omega(\delta)+L^{-2}+M^{-1})+C_L R^{-1/2}]d^{-2}.
$$
Integrating on the parent window of length $D=At/(N+R)^2$ gives
$$
 \int_{t-D}^t\|\partial_sG_s\|_1ds
 \le C_A\left[\omega(\delta)+M^{-1}+L^{-2}
 +\frac{\Delta_++\epsilon+L^{-2}}{\delta}\right]+o(1),
 \quad
 \Delta_-\le CA(\epsilon+L^{-2})+o(1),
$$
where $\Delta=m(t,x)-m(t-D,x)$ and the errors vanish uniformly
in the wings for fixed parameters.

## Closing the parameter choices

After fixing the floor, slow rate and $A$, fix $\delta$ small
for the slow comparison tolerance, then the switch threshold
$\tau$ small relative to $\delta$ and $M$ sufficiently large.
The fast comparison uses only bounded dispersion. Fix its rate
and the cutoff. As in Sections 3–4 of the parent proof, the
leading switch cost $C_*$ is independent of $L,\epsilon$.
Choose $P\tau/A>C_*+1$. The delayed correction now adds at most
$CP(\epsilon+L^{-2})$ to the critical quadratic coefficient outside
the switch, up to lower order terms. Choose $\epsilon$ sufficiently
small and $L$ sufficiently large for both comparisons and the
critical threshold. Only now take the wing cutoff sufficiently
large, then shorten the initial interval for the complementary
bounded range. The derivative bounds of $W$ enter only lower order
terms. All remaining steps are those of the delayed mean proof,
including the separate fixed-mean restart for path laws.

This is conditional on the stated extra assumptions. It neither
derives the Fisher modulus from the existence estimates nor treats
unbounded or degenerate multipliers. This is an analytical argument,
not a Lean certificate.

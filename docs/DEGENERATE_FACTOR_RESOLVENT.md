# Degenerate Lipschitz factor noise by a one-sided resolvent

The factor diffusion need not be bounded below in the cumulative
threshold proof. This note also removes the second factor derivatives
in its fixed metric version. The price variance remains uniformly
elliptic.

## 1. Scope

Take the joint model of [cumulative energy](CUMULATIVE_MULTIPLIER_ENERGY.md)
with $X_0=x_0$, any common initial factor law, autonomous bounded
$b,s$ uniformly Lipschitz in the factor, and $|\rho|\le\rho_*<1$.
Allow $s$ to vanish, including on intervals or identically.
Keep the bounded measurable uniformly positive target. Assume
$0<m\le V\le M$ uniformly Lipschitz in time, price and factor,
after any permitted scalar normalization. Keep the tail conditions
of Section 1 of the cumulative note but replace the square bound
on $V_{yy}$ by $\sup_{t,x}\|V_y\|_{L^2(dy)}<\infty$.

Then the conditional-test-free conclusion holds in the
[improved contrast range](THRESHOLD_JUMP_CORRECTION.md).
The [finite moment argument](FINITE_MOMENT_THRESHOLD_METRIC.md)
also applies for arbitrary finite contrast with its additional
moment test and bounded second factor derivative of $V$ for its
generator tests (take $V$ twice continuously differentiable in
factor there). Neither case requires a density of the factor law.
Section 5 below covers different constant ends as well.

## 2. Reduce the derivative count

Now use $S=(1+e\partial_y)^{-1}$ with probability kernel
$e^{-1}\exp(-y/e)1_{y>0}$, where $e>0$ is a small length.
For any finite signed measure $\mu$, $F=S\mu$ is in $L^1\cap L^2$
and $F_y=(\mu-F)/e$ is a measure. For bounded Lipschitz $m_0$,
distributional multiplication gives
$$
 S(m_0\mu)=m_0F-e S(m_0'F),\qquad
 \partial_y S(m_0\mu)=m_0 F_y+S(m_0'F). \tag{1}
$$
The derivative of the commutator in the first formula is bounded
in $L^2$ by $2\|m_0'\|_\infty\|F\|_2$. These identities use
the BV product rule with a continuous Lipschitz multiplier.

Write $U=SP$, $D=Sd=-U_x$, $J=\langle d,V\rangle$,
$J_0=\int VD$ as in the parent proof. Then
$J=J_0-e\int V_y D$ by the inverse, so $|J-J_0|\le Ke\|D\|$.
The smoothed price flux is
$$
 SZ=k(VD-J S\mu)+O_{L^2}(e\|D\|),\qquad k=a/n_1,\quad
 \mu=V\pi_2/n_2.
$$
In the base energy the replacement of $J$ by $J_0$ costs
$O(\sqrt e)\|D\|$ in flux norm, which is small. In the threshold
test make this replacement **after testing**: $\|\Psi S\mu\|$
is uniformly bounded since the tests are bounded by one and
the threshold interval is fixed. Thus the cost there is
$O(e)\|D\|=o(\sqrt e)\|D\|$. The other errors in the threshold
identity have exactly the bounds of the parent note. The factor
perturbation used in its CDF coupling now has exponential law
of mean $e$; its expected absolute size still suffices.

## 3. Retain the weighted gradient

Put $A=s^2$ and $m_0=\rho s\sqrt{kV}$. In the real-line equation
the mixed flux commutator has derivative bounded in $L^2$ by
$K_e\|D\|$ by (1). The derivative of the one-sided kernel contains
a point mass, so the rank term requires a different estimate.
The rank term itself has the
form $J S(s\nu)$ where $\nu$ is a signed measure of uniformly
bounded total variation (the remaining bounded coefficient times
$\pi_2$). Decompose instead
$$
 SC_0=m_0D+s J S\nu+R,\qquad
 \|\partial_y R\|\le K_e\|D\| .
$$
This follows by (1) also for $s\nu$, using
$\|S\nu\|\le K e^{-1/2}$ and $|J|\le K\|D\|$.
Thus only $sU_y$ must pair with the rank term. Its Young cost
is $K e^{-1}|J_0|^2+K e\|D\|^2$ after allowing a small fraction
of $\|sU_y\|^2$.

The factor diffusion flux is $A U_y+S(A' U)$ by (1).
The derivative of the last term costs $K_e\|U\|$ in $L^2$.
The drift is $bU-e S(b'U)$, with the analogous derivative
bound for its remainder; $bU$ contributes only the bounded
derivative of $b$ by integration by parts. The main quadratic
form now controls $\|D\|^2+\|sU_y\|^2$ by the correlation gap.
No division by $s$ occurs.

## 4. Justifying this calculation even at atoms

Work first on a positive time strip with compact price cutoff.
Mollify the smoothed equation once more by a compact nonnegative
smooth factor kernel $J_\delta$ of radius $\delta$, and write
$U^\delta=J_\delta*U$. The total variation of $U_y$ on each
slice is at most $2\|P\|_{\rm TV}/e$.
In particular $\|U_y^\delta\|\le K_e\delta^{-1/2}\|P\|_{\rm TV}$
in factor $L^2$. The outward price bound makes the squared TV
bound integrable in price and time.

The diffusion commutator is bounded pointwise by
$$
 |J_\delta*(A U_y)-A U_y^\delta|
 \le K(\delta |s(y)|+\delta^2)(J_\delta*|U_y|)(y).
$$
This uses the square structure of $A$. Against $U_y^\delta$
its first part costs an arbitrarily small fixed fraction of
$\|s U_y^\delta\|^2$ plus $K_e\delta\|P\|_{\rm TV}^2$,
and its second part costs $K_e\delta\|P\|_{\rm TV}^2$.
For $m_0 D$, $s J S\nu$ and $bU$ the ordinary Lipschitz
commutators have norms at most $K_e\delta(\|D\|+\|U\|)$.
Even tested against the unweighted $U_y^\delta$ they disappear
by Cauchy–Schwarz on the strip. The differentiated remainders
are paired with $U^\delta$ directly. The price term and $D^\delta$
converge strongly in $L^2$ by the scalar space-time square estimate.
For each fixed $\delta$ the usual time chain rule is applicable
since all factor derivatives are regularized and the price term
is a divergence of a square integrable flux.

The resulting uniform bound on $s U_y^\delta$ gives a weak
$L^2$ limit equal to the measure $s U_y$ by continuity of $s$
and the slice TV bound. Lower semicontinuity gives (3) of the
cumulative note with $\|s U_y\|^2$ in place of $\|U_y\|^2$.
The flux $A U_y$ is now in $L^2$ with norm at most
$\|s\|_\infty\|s U_y\|$. Hence the threshold equation can be
tested directly by moving one derivative onto the threshold
functions, and every occurrence of $\|U_y\|$ on its right is
replaced by $\|s U_y\|$. The same estimates hold with scalar
weights on compact positive boxes in the finite-moment proof:
they do not depend on the factor coordinate. The weight derivative
terms are handled before removing the price cutoff.

The parent energy combination and initial trace use only the
$L^2$ norm of the kernel and price tails. For the separate
fixed-mean cylinder restart omit the rank term and repeat the
mollified base estimate. The one-sided kernel has continuous
translations in $L^2$ despite its jump, so the smoothed path
restart trace argument still applies. Thus the joint state
laws agree at every date and the path laws agree.

## 5. Different constant limits

The two constant ends of [two-end energy](TWO_END_MULTIPLIER_ENERGY.md)
are allowed, with exponential decay of the stated differences
only through the first factor derivative, retaining the time and
price derivative decay there. Use its augmented norm with the two
scalar components $\int\chi_\pm U$. Formula (1) holds in that
norm for the price commutator by the translation and multiplier
rules there. The moment correction now uses the pairing with
$V_y$ and is $O(e)\|D\|_*$. Again test the rank error directly
against the bounded threshold functions before taking norms.
In the two scalar equations every factor divergence pairs with
the compactly supported cutoff derivative, so only the real
$L^2$ norm of $A U_y$ is needed. The argument of Section 4 can
first be used for local finiteness with $\|D\|_*$ on the right,
finite on strips by kernel bounds. The remaining end leakage
is absorbed exactly as in the two-end proof. No extension to
degenerate periodic ends is claimed.

For instance $s(t,y)=\sigma(t)\min(1,|y|)$ and a bounded
Lipschitz drift vanishing at zero allow an absorbing factor atom
there. A multiplier $c(t,x)+a_1(t,x)\tanh y$ with the required
bounds is admissible. The price multiplier itself must still
stay uniformly positive. The square-root CIR diffusion is not
Lipschitz at zero and is not covered by this argument. This is
an analytical proof, not a Lean verification.

# A weak spatial price test and an obstruction to the time derivative test

## A replacement for the scalar assumption

In [marginal cancellation](PRICE_SCORE_CANCEL.md) keep the
bounded-model, regularity, trace and score requirements, but
delete the lower bound on $2q_t/q$. Write
$F=1+\partial_x\log(aq)$. Assume a decomposition $F=G+J$ such
that for a.e. time
$$
 \partial_x G\ge -(1-\theta)G^2-b(t)
 \quad\text{in distributions},\qquad 0<\theta\le1,
 \tag{1}
$$
where $G$ is locally of bounded variation with at most polynomial
growth on positive strips, and
$$
 \sup_{z\in\mathbb R}\int_z^{z+\ell(t)} |J|^2\,dx
 \le M/\ell(t),\qquad 0<\ell(t)\le1 . \tag{2}
$$
Here $b\ge0$, and $b+\ell^{-2}+K^2$ is locally integrable
on positive time intervals with integral from $t$ to a fixed
small date of order $o(1/t)$. In particular $\ell=\sqrt t$
works near zero if the other terms are $O(1/t)$. Keep the strip
cutoff and integrability conditions needed for the calculations
below. No time derivative of the marginal is tested.

Then the same conclusion of one-time and trajectory uniqueness
holds. The condition allows positive jumps of $G$ and does not
differentiate the remainder $J$. We do not derive (1)-(2) for
all targets (H).

## Absorption of the spatial error

Use $z=m_1/m_2$, $\Phi=z-1-\log z$, $B=\partial_x\log z$,
$H$ and $\mathcal D$ of marginal cancellation. Write
$$
 U=\int q\mathcal D^2,\quad V_*=\int qG^2\Phi,\quad
 W_*=\int qJ^2\Phi .
$$
Here $U,V_*$ are scalar integrals, unrelated to the primitive
potential and multiplier. For $f=\sqrt{q\Phi}$ the elementary
bounds on the compact range of $z$ and the marginal score identity
give
$$
 \int f^2\le C E,\qquad
 \int |f'|^2\le C(U+V_*+W_*+K^2 E).
$$
Indeed $\sqrt\Phi$ is Lipschitz there, $|B|\le C(\mathcal D+KH)$
and $q_x/q=G+J-1-a_x/a$. Weak derivatives suffice at $z=1$.
For any $\epsilon>0$ the interval estimate (2) implies
$$
 \int J^2 f^2\le\epsilon\int |f'|^2+
 C_{\epsilon,M}\ell^{-2}\int f^2 .
$$
To see this partition into intervals of length $\ell$ and bound
the supremum of $f^2$ on each by its average plus
$2\|f\|_2\|f'\|_2$ on the interval. Multiply by $M/\ell$,
sum and apply Young. Absorbing the resulting $W_*$ gives for
arbitrarily small fixed $\delta>0$
$$
 W_*\le\delta(U+V_*)+C_\delta(K^2+\ell^{-2})E . \tag{3}
$$

In the exact derivative term split
$\int aq F\partial_x\Phi$ into the $G$ and $J$ parts.
The $G$ part after integration by parts is
$$
 -\int aq\Phi\,dG-\int aq\Phi\,G(G+J-1)\,dx
 \le -c V_*+C W_*+C(1+b)E .
$$
Here $c>0$ depends on ellipticity and $\theta$.
Use (1), then Young on $GJ$ and $G$. In particular any positive
singular part of $dG$ has favorable sign. The $J$ part costs at
most $C\sqrt{W_*}(\sqrt U+K\sqrt E)$ because
$\partial_x\Phi=(z-1)B$. All other terms carrying $F$ cost
$CK\sqrt E(\sqrt{V_*}+\sqrt{W_*})$ by the two cancellations
of the preceding note. The terms without $F$ cost at most
$U/4+C K^2E$ by Young. Taking small fractions of $U,V_*$
and then using (3) yields
$$
 2E'+c'(U+V_*)\le C'(K^2+b+\ell^{-2})E .
$$
The same backward integral contradiction proves the assertion.
All integration by parts steps may first use spatial cutoffs,
with $aq\Phi$ continuous for pairing with the measure derivative.
The bounds on the absolutely continuous negative part and the
cutoff errors permit dropping the favorable singular term.

## A target in (H) failing the old test

Here is a scalar construction starting at zero. Let $g$ be the
Gaussian density with mean $-t/2$ and variance $t$, and put
$D=\partial_{xx}+\partial_x$. Thus $2g_t=Dg$. Choose smooth
compactly supported functions $\psi$ on $(-1,1)$ and $\chi$ on
$(0,1)$ with $\psi'(0)=0$, $\psi''(0)=-1$ and $\chi'\ge1$
on a nonempty interval. On each small dyadic slab $[s,2s]$,
$s=2^{-j}$, set $\delta=s^3$ and divide the slab into
$s/\delta^2=2^{5j}$ cells of length $\delta^2$.
For a cell starting at $r$ define
$$
 P(t,x)=\epsilon s^{-1/2}\delta^3
 \chi((t-r)/\delta^2)\psi(x/\delta).
$$
Use zero off these cells and define
$$
 q=g+DP,\qquad A=g+2P_t,\qquad a=A/q .
$$
The parameter $\epsilon>0$ is fixed and sufficiently small.
There are no interface terms since the pulses vanish near each
cell endpoint. We have $2q_t=D(aq)$ exactly. Both perturbations
of $g$ are bounded by $C\epsilon s^{-1/2}\delta$ on
$|x|\le\delta$, where $g\asymp s^{-1/2}$. Their first spatial
derivatives are bounded by $C\epsilon s^{-1/2}$ and
$|g_x/g|\le C$ there. Thus $q>0$, $a$ is uniformly elliptic
and uniformly spatially Lipschitz, and equals one outside the
pulse support. Set $a(0,x)=1$. Also $\int DP=0$ and
$\|DP\|_1\le C\epsilon s^{-1/2}\delta^2\to0$, giving mass one
and the point initial trace. Well-posedness of the scalar
Lipschitz diffusion and its forward equation identifies $q$
as its price density.

At $x=0$ on the indicated part of each cell,
$$
 q_t(t,0)=g_t(t,0)-\epsilon s^{-1/2}\delta^{-1}
                  \chi'((t-r)/\delta^2).
$$
Since $|g_t/g|(t,0)\le C/s$, $2q_t/q\le-c\epsilon s^{-3}$
there for small $s$, and also in a spatial neighborhood by
continuity. Hence any lower test
$2q_t/q\ge\lambda F^2-b(t)$ with $\lambda>0$ requires
$\int_s^{2s}b\ge c'\epsilon s^{-2}$. It cannot have the
required backward integral $o(1/s)$.

Nevertheless take $G=1+g_x/g=1/2-x/t$. Its derivative is
$-1/t$, and $J=\partial_x\log(A/g)$ is uniformly bounded by
the first derivative estimates above. Thus (1)-(2) hold with
$\theta=1$, $b=1/t$ and $\ell=\sqrt t$ near zero.
This proves strict extra coverage relative to the old scalar
test in the sense that this example passes the new test while
failing the old one. It verifies only the scalar assumptions,
not the comparison assumptions on joint densities. In particular
this is not a counterexample to nonlinear uniqueness.

This note is analytical and has not been verified in Lean.

[The bridge estimate](LIPSCHITZ_BRIDGE.md) verifies scalar absorption for separable spatially Lipschitz targets.

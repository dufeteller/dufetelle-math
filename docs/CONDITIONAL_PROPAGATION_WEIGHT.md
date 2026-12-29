# One conditional propagation test for both weights

Use the bounded elliptic joint point SDE and coefficient hypotheses
of [one-sided entrance](ONE_SIDED_TUBE_ENTRANCE.md), without its
tube or density assumptions. Suppose one candidate has a positive
conditional density $\pi(t,x,y)$, normalized for every $x$, with
a version satisfying, for all $0<t<s<T$ and $z,z'\in\mathbb R^2$,
$$
 \pi(t,z)\le (s/t)^C
 \exp\left(\frac{|z-z'|^2}{4K(s-t)}\right)\pi(s,z'). \tag{1}
$$
Here $K$ is sufficiently large in terms of the fixed coefficient
bounds and correlation gap. This is a **conditional** forward
comparison, not a claim about the joint heat kernel. Then the two
nonlinear path laws agree through $T$. No separate conditional
moment, time derivative, score or weight approximation hypothesis
is required. Condition (1) is a strong extra input.

## 1. Derive the polynomial moment estimate

For $2t<T$ put $X=(x-x_0)/\sqrt t$, $Y=(y-y_0)/\sqrt t$.
Integrate (1) at $s=2t$ over $|y'-y|\le\sqrt t$ at the same
price. Normalization gives $\pi(t,x,y)\le C'/\sqrt t$.
For the wing estimate take also $|x'-x|\le\sqrt t$ and integrate
against the price law at $2t$. The resulting bound is
$$
 \sqrt t\,\pi(t,x,y)\,\mathbb P(|X_{2t}-x|\le\sqrt t)
 \le C' e^{-cY^2},
$$
where $X_{2t}$ denotes the actual price coordinate. The right side
uses the bounded factor SDE.

For clarity the scalar probability on the left is at least
$c_1 e^{-C_1 X^2}$ for small $t$. By Brownian time change the price
martingale at $2t$ is a Brownian motion evaluated at a random time
in $[2\lambda t,2\Lambda t]$ for fixed variance bounds. At the
left endpoint require it within $\sqrt t/4$ of $x-x_0$ and require
subsequent increments over the deterministic interval to stay within
$\sqrt t/4$ of zero. The Gaussian probability times the positive
Brownian confinement probability gives the claimed lower bound;
the bounded drift costs at most $\sqrt t/2$ for small $t$.
No independence from the random clock is needed.

Thus the scaled conditional density is bounded everywhere and has
Gaussian decay for $|Y|>C_2(1+|X|)$. By normalization,
$$
 \int (1+Y^2)^2\pi(t,x,y)^2dy\le C t^{-1/2}(1+X^2)^2.
$$
On any compact positive strip strictly before $T$ the same bounds
with strip constants follow by taking $s=t+\tau<T$ with fixed
small $\tau>0$ and a fixed price window wide enough to absorb the
bounded drift. This gives polynomial weighted reference square
integrability locally in price using the automatic scalar estimate.
By local joint density recovery and Section 2 of
[two-weight entrance](TWO_WEIGHT_EXACT_ENTRANCE.md), the unweighted
tail energy is exponentially small at zero. That section uses only
the moment estimate, not the second weight derivative bounds.

## 2. Preserve the signed inequality under regularization

Let $g(y)=c(1+y^2)^{-2}$ be normalized. On an interior time strip
convolve $\pi$ in time and both spatial variables with a nonnegative
smooth compact probability kernel of radius $\delta$ smaller than
half the lower strip time and the distance to $T$. Denote the
result by $\pi^\delta$. It is a probability density in the factor.
Define $r_\delta=(1-\eta)\pi^\delta+\eta g$ and
$\phi_\delta=-\log r_\delta$. For fixed $\eta>0$ the weights
$w_\delta=1/r_\delta$ are bounded above by $1/(\eta g)$ and below
by a positive strip constant. On bounded price regions their
log derivatives are bounded for fixed $\delta$, since the preceding
factor tail bounds dominate all differentiated convolution kernels
by a strip Gaussian in the factor away from a compact set.

Integrating the translated comparisons (1) gives the same comparison
for $\pi^\delta$ with the time ratio replaced by
$((s-\delta)/(t-\delta))^C$. For a smooth density, take
$s=t+h$, $z'=z+h v$, divide the log inequality by $h$ and
optimize over $v$. For $\psi=-\log\pi^\delta$ this yields
$\psi_t+K|\nabla\psi|^2\le C/(t-\delta)$.
The derivatives of $\phi_\delta$ are convex combinations of those
of $\psi$ and $-\log g$, with the same mixing fraction.
Convexity therefore gives
$$
 (\phi_\delta)_t+K|\nabla\phi_\delta|^2\le C_0/t
$$
uniformly in the smoothing radius, since $\nabla\log g$ is bounded.

## 3. Use an additive flux error before removing smoothing

Work on a fixed strip and with a compact price cutoff $\chi$.
For the right-tail identity use $r_\delta$ in the decomposition
of [signed critical weights](SIGNED_CRITICAL_WEIGHT.md), Section 3.
The actual approximation error need not be uniformly small yet.
Write $e_\delta=\int(\pi-r_\delta)^2/r_\delta\,dy$.
Uniformly in the smoothing radius on the chosen price compact,
$e_\delta$ is bounded by a strip constant by the polynomial floor
and the conditional square moment. Moreover almost everywhere in
time and price
$$
 \lim_{\delta\to0}e_\delta
 =\int\pi^2/((1-\eta)\pi+\eta g)-1\le\eta/(1-\eta)
$$
by differentiation and dominated convergence (the majorant is
$\pi^2/(\eta g)$).

For precision let $U=\sqrt{w_\delta}P$, $D=d-r_\delta J/n_{r_\delta}$
and $H=\sqrt{w_\delta v}D$ as in the linked calculation.
The two flux remainders have weighted factor norm at most
$C\sqrt{e_\delta}\|H\|_2$ by Cauchy–Schwarz, with no smallness
needed. The centered principal form controls $\|H\|_2^2$ and
$\|\sqrt{w_\delta}P_y\|_2^2$ with a fixed gap. In the mixed
rank term use uniform factor smoothing of $s\sqrt V$ within a
fixed small tolerance as in the approximate symmetrizer proof,
so Hölder regularity suffices. After integration by parts the cost
is bounded by a small fraction of the dissipation plus
$C\int(1+|\nabla\phi_\delta|^2)U^2$. For the flux remainders
apply Young **with the gradient of the log weight on the energy
side**: their cost is bounded by a small fraction of dissipation,
$C e_\delta\|H\|_2^2$ and $C\int(1+|\nabla\phi_\delta|^2)U^2$.
Price cutoff derivatives add $C\int|\chi'|^2 U^2$ and the same
cutoff-weighted error. All constants in these algebraic estimates
are independent of $\eta,\delta$ and the price cutoff.
Thus taking $K$ large in (1) leaves
$$
 E_{\chi,\delta}'+c\iint\chi^2 w_\delta(d^2+P_y^2)
 \le (C_0/t)E_{\chi,\delta}+C\iint|\chi'|^2 U^2+
 C\int\chi^2 e_\delta\|H\|_2^2dx ,
$$
where $E_{\chi,\delta}=\iint\chi^2 U^2$.

Integrate first on the strip. The polynomial floor dominates the
dissipation error integrand by a compact-price constant times
$\int(1+y^2)^2 d^2dy$, locally integrable by the one-sided
mollified recovery with polynomial weight. Pass to the limit at
Lebesgue endpoints. In the limit $\|H\|_2^2\le C\int w d^2$
with $w=1/((1-\eta)\pi+\eta g)$. Take $\eta$ sufficiently small
to absorb the error. Remove the price cutoff by the polynomial
tail estimates. This yields $E(t)\le E(s)+C_0\int_s^t E(u)du/u$
at regular endpoints for $E=\iint wP^2$. The initial exponential
estimate transfers by Cauchy–Schwarz using the universal polynomial
tail estimate with $(1+y^2)^4$. Grönwall from $s\downarrow0$
therefore gives equality. Weak continuity extends through $T$,
and the fixed-mean cylinder restart gives path uniqueness.

This argument constructs the approximate weight and uses its signed
derivative. It does not prove (1) for calibrated laws under (H),
(L), (C). Even a Gaussian conditional profile need not meet an
arbitrarily large prescribed $K$. The result is not Lean certified.

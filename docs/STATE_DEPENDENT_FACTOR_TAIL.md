# State-dependent factor volatility in the vector tail proof

In the [vector tail theorem](FACTOR_SOBOLEV_PRICE_TAIL.md) replace
$s(t)$ by $s(t,y)$, bounded above, uniformly positive with lower
bound $s_*$, uniformly Lipschitz in space. Keep the other assumptions.
One sufficient replacement for the correlation restriction is
$$
 \|\rho\|_\infty K(\|s\|_\infty+\|s_y\|_\infty)
 < s_*\sqrt{(1-L)/M}.
$$
Indeed multiplication gives the mixed bound with the parenthesis
in place of $s(t)$. Write $A=s^2$. The factor term in the equation
is now $\partial_{yy}(AP)/2$. Its contribution to the energy is
$$
 \langle P,AP\rangle_e-\int e^x A|P|^2\,dx\,dy,
$$
by $(1-\partial_{yy})^{-1}\partial_{yy}=(1-\partial_{yy})^{-1}-I$.
The first term costs at most a constant times the energy. The second
is at most $-s_*^2(\|P\|_e^2+\|P_y\|_e^2)$ by Plancherel. The same
quadratic form and cylinder argument therefore apply.

## Justifying the factor regularity

To avoid assuming an $L^2$ density in $y$, replace the frequency
projection throughout by convolution $J_\delta$ with a smooth compactly
supported probability mollifier at scale $\delta$. The factor contribution
is the displayed formula with $P,AP$ replaced separately by
$J_\delta P,J_\delta(AP)$. Uniformly in the scale,
$$
 \|J_\delta(AP)-A J_\delta P\|_{L^2_y}
 \le C\|A_y\|_\infty\|P\|_{H^{-1}_y},\qquad 0<\delta\le1.
$$
Indeed write $P=f+\partial_y g$ with $f=RP$, $g=-\partial_y RP$,
$R=(1-\partial_{yy})^{-1}$. The sum of squared $L^2$ norms equals
the squared negative norm. For $f$ use the Lipschitz difference
against the kernel. For $g$ integrate by parts, obtaining kernels
bounded by $\|A_y\|_\infty(|z||J_\delta'(z)|+J_\delta(z))$
in the displacement variable, uniformly integrable in norm.
This proof extends by density.

Thus the error in the negative integral is bounded by half the
coercive $L^2$ term plus a constant times $E$. The mixed and drift
pairings absorb another quarter by Young since
$\|\partial_y J_\delta P\|_{H^{-1}}\le\|J_\delta P\|_{L^2}$.
As in the parent proof this first yields a uniform space-time
$L^2(e^x dx\,dy\,dt)$ bound on $J_\delta P$, using only the known
flux norms. Weak compactness identifies $P$ in that space.
Now both $J_\delta P$ and $J_\delta(AP)$ converge strongly there.
Passing to the limit restores the full coercivity without the
temporary losses. This extension is analytical and retains the
small multiplier perturbation requirement.

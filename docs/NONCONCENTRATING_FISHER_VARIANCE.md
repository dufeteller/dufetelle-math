# Direct multiplier variance with nonconcentrating strip Fisher energy

Keep the setting of [direct multiplier variance](DIRECT_MULTIPLIER_VARIANCE.md)
including price doubling and $b(t)\to0$, but replace the pointwise
Fisher condition by
$$
 \underset{t,x}{\operatorname{ess\,sup}}\;
 \sqrt t\int_{x-r\sqrt t}^{x+r\sqrt t}\int
 |\nabla_{l,y}\sqrt{\pi(t,l,y)}|^2\,dy\,dl\le\omega(r),
 \quad 0<r\le1,\qquad \omega(r)\to0 .
$$
The nondecreasing modulus need have no power rate. Then full path
uniqueness holds. For example a uniform local scaled $L^{1+\epsilon}$
bound in the price variable on the conditional Fisher information
suffices by Hölder. This is still uniform over times.

## 1. The useful error is a positive excess

In the parent scaled variables write $g=\sqrt f$ at a fixed price.
The trace lemma of [local strip Fisher](LOCAL_STRIP_FISHER_ENTRANCE.md)
bounds $\|g\|_{H^{1/2}}$ uniformly. A shift by $r$ in scaled
price costs at most $C\sqrt{r\omega(Cr)}$ in $L^2$ for the
square roots by the fundamental theorem. The same bound holds
for a factor translation by $r$: select a nearby price slice
within distance $r$ with squared factor derivative norm at most
$C\omega(Cr)/r$, translate there, then return to the original
slice. These estimates are uniform in the fixed base units on
comparable dates. For either shift from $g$ to $\tilde g$,
the one-dimensional Sobolev embedding $H^{1/4}\subset L^4$
and interpolation yield
$$
 \|g-\tilde g\|_4^2\le C\|g-\tilde g\|_2
                         \|g-\tilde g\|_{H^{1/2}}=o(\sqrt r).
$$
Since $(g^2-2\tilde g^2)_+\le2(g-\tilde g)^2$, the density
comparison error in $L^2$ is $o(\sqrt r)$ **after allowing a
fixed factor two**. The ordinary density difference in $L^1$
tends to zero by Cauchy–Schwarz. The estimates apply to averages
by convexity and to common convolutions by positivity. For the
polynomial smoothing kernel of the parent note at width $r$, the
excess is still $o(\sqrt r)$ by dominated convergence after scaling:
a translation by $r u$ costs at most $C\sqrt{r|u|}$, using the
uniform $L^2$ density bound for large shifts.

The scalar lower-window argument in the finite-branch note still
gives a Gaussian probability tail beyond $C R$ in scaled factor
units, using the price $L^1$ modulus $O(\sqrt r)$. For the
squared density tail use interpolation between this tail mass
and the uniform $L^4$ density bound. This gives the same Gaussian
decay with a smaller exponent, hence all polynomial tail estimates
in the parent proof without a density supremum.

## 2. Work at the critical smoothing scale

Use $S=N+R$, time window length $At/S^2$ and now spatial convolution
width $h=M/S$ in scaled coordinates, with fixed $M\ge1$ and $N$
large after $M$. Keep the price test bump at radius $c_0\sqrt t/S$.
Let $G_s$ be the same normalized expectation of the factor kernel
and $g_s$ the factor convolution on the base price slice.

For every price in the bump, its convolved slice is bounded by
$2G_s$ plus a nonnegative error of $L^2$ norm $o(S^{-1/2})$:
compare with every other price in the bump and average. Thus the
absolute derivative estimate from the parent note becomes
$$
 |\partial_sG_s|\le C S^2/t\,(G_s+e_s),\qquad
 \|e_s\|_2=o(S^{-1/2}).
$$
Here the terms with absolute price bump derivatives use the same
comparison, integrated against measures of uniformly bounded mass
after scaling by doubling. Constants in front of $G_s$ are independent
of $M$ since $1/h\le S$. The signed $L^1$ estimate becomes
$$
 \|\partial_sG_s\|_1\le C S^2/t\,
       (S^{-1/2}+b(s)+M^{-1}).
$$
Indeed the spatial variation term now costs $O(S^{-1/2})$,
the mixed term $O(1/M)$ and the pure factor term $O(1/M^2)$
in these units.

For fixed $A,M$, integrate the first bound forward from any date
in the window. Undo terminal factor smoothing and bump averaging
using Section 1, and compare $G_s$ to the full price convolution
of $g_s$ using the same excess estimate. Each such comparison
costs a fixed multiplicative factor and $o(S^{-1/2})$ in $L^2$.
For the last comparison one can average pairwise over the bump
and full price kernel, using the finite square-root moment of the
scaled kernel. The elementary composition rule
$(u-ABv)_+\le(u-Aw)_++A(w-Bv)_+$ for $A,B>0$ and averaging
thus give for the normalized short-window profile $r_*$,
$$
 \|(f-C_A r_*)_+\|_2=o(S^{-1/2}),\qquad
 \|f-r_*\|_1\le o(1)+CA(M^{-1}+
              \operatorname*{ess\,sup}_{[t/2,t]}b).
$$
Here $C_A$ is independent of $M,N$ and stays bounded for bounded
$A$. The little-oh terms are uniform for $S\ge N$ as $N\to\infty$
with $A,M$ fixed. The floor cost on $|z|\le C'S$ is therefore
$O_\eta(S)o(S^{-1})=o(1)$. Outside use the squared density tails
of Section 1. This proves the same chi-square approximation as
in the direct variance argument.

## 3. Parameter order and exact closure

The past kernel and the polynomial floor are unchanged. Their
derivative estimates now give
$$
 t|\nabla\log w|^2\le C(1+S^2/M^2),\qquad
 t(\partial_t\log w)_+\le C(1+\lambda S^2).
$$
Indeed the new spatial scale is $M\sqrt t/S$, with relative
derivatives bounded by $C/\sqrt t,C/t$. For the absolute time
derivative on compact price strips one may use polynomial bounds
from the floor and kernel normalization, as in the parent proof.
The critical coefficient of $R^2$ is at most $C(\lambda+M^{-2})$.

Choose the floor mass small, then $\lambda$ small for the critical
threshold, then $A$ large to make the discarded temporal mass small.
Choose $M$ large enough for both the critical threshold and the
$C_A$-dependent approximation error. Finally choose $N$ large,
then the initial interval short using $b(t)\to0$. The rest is
the critical closure of the parent proof. On later strips take
$A$ small, $\lambda$ large, then $M,N$ large as before; the
coefficient of $R^2$ need only be finite there. This proves the
same path-law conclusion.

The vanishing modulus is a real restriction. A uniform $L^1$
bound over unit price windows alone does not imply it. Neither
the Fisher modulus nor multiplier dispersion is inferred here
from (H), (L), (C). No Lean check is claimed.

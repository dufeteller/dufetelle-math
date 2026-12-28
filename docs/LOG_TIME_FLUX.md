# Integrating the flux test over the price and the logarithmic clock

In the [reference flux test](REFERENCE_FLUX_GRID.md) remove the
conditional exponential moment of the factor weight. Replace its
section hypotheses as follows. Keep the bounded elliptic joint
setting, full (H), matched finite labels, mixed trace, scaled
density power and positive-strip hypotheses.

Write $w=y/\sqrt t$, $d_t(w)=\min_i|w-y_i/\sqrt t|$, and
choose $0<\beta<1/26$. Suppose $g=g(t,x,w)\ge1$ is uniformly
Lipschitz in $w$ with
$$
 g^2\le C(1+d_t^2),\qquad
 g^2\le C(1+t^{-2\beta})+k(t)d_t^2,\qquad 0\le k(t)\le C .
 \tag{1}
$$
Assume
$$
 \liminf_{s\downarrow0}\frac{1}{\log(t_*/s)}
        \int_s^{t_*}k(t)\frac{dt}{t}=0 . \tag{2}
$$
At every center $z$ take $h_z=1/g(t,x,z)$ and require the signed
cutoff bound (3) of the flux test at that radius. In particular
$t\mathcal B\le C g^2$ suffices by Lipschitz continuity.
Then the original one-time and trajectory laws agree.

For example $g^2=1+d_t^2/\log(e+d_t)$ works without any
conditional tail hypothesis. More generally one may use the full
$1+d_t^2$ on exceptional dates of zero upper logarithmic density
and the preceding smaller envelope otherwise. The cutoff test
is still required, including at the exceptional dates.

## Transfer without a conditional exponential moment

At a fixed section let $S=t|\nabla\log R|^2$ in the scaled
factor coordinate. The cutoff argument of the flux test gives
$\int_{z-h_z}^{z+h_z} S\,dw\le C_2/h_z$. Its tiling proof,
now with $A=1$, gives a partition with arbitrarily small
resistance cost $L_I\le\ell$ and $m_I\le C_\ell g(w)^2$ for
every $w\in I$. Stop the proof of
[conditional score averages](CONDITIONAL_SCORE_CELLS.md)
**before** using discrete entropy. For the competing section
$P$ and reference section $R$ this gives
$$
 P(S)\le 2 C_\ell P(g^2)+\ell I_P/2,\qquad
 R(S)\le C_\ell R(g^2), \tag{3}
$$
where $I_P=tP(|\partial_y\log(P/R)|^2)$. No probability tail
estimate has yet been used.

## The forward estimate

Let $n=R(V)$. By differentiation and boundedness,
$t|n_x|^2\le C(t+R(S))$. Under either joint law the bounded
factor characteristics and finite initial labels imply
$$
 \int q(P+R)(e^{c d_t^2})\,dx\le C
$$
for a fixed small $c>0$, by the exponential martingale inequality
applied to the displacement from the actual starting label.
Thus the first bound of (1), (3) and conditional Jensen give
$\int q\exp(c' t|n_x|^2)\,dx\le C'$ with some $c'>0$.
This is only an integrated price bound. The scalar Gaussian lower
bound and tail integration give (2) of
[local regularity](LOCAL_REFERENCE.md). Sections 1 through 4 of
[Gaussian tilting](LOCAL_GAUSSIAN_TILT.md) therefore yield
$y=1+\log(1/E)\ge c_0 t^{-1/13}$ near zero if entropy is
positive somewhere.

## The backward estimate

Use (3) in the production inequality of
[reference comparison](REFERENCE_SCORE_FORM.md). Since $H^2\le2$
and $I_P\le t\mathcal D^2/c_1$, take $\ell$ sufficiently small
to absorb the Fisher remainder there. The remaining score cost
apart from $CE/t$ is bounded by
$$
 \frac Ct\int qH^2(P+R)(g^2)\,dx .
$$
Use the joint subprobability
$q H^2(P+R)\,dx/(2E)$, since $\int qH^2\le E$.
Complete its mass at a dummy point with zero displacement.
Its exponential displacement moment is at most $1+C/E$ by
the unconditional estimate above and $H^2\le2$. Jensen bounds
its mean squared displacement by $C y$. The second bound in
(1) thus gives
$$
 -y'\le \frac Ct(1+t^{-2\beta}+k(t)y)
             +C b(t)(1+t^{1/4}y^{1/4})
$$
with $b$ integrable from the full scalar form. Divide by $y$.
All terms except $Ck(t)/t$ are integrable since $2\beta<1/13$.
Integration backwards gives
$$
 \log y(s)\le C'+C\int_s^{t_*}k(t)\,dt/t
$$
after shortening the fixed upper endpoint if needed. This
contradicts the forward estimate along the sequence in (2).
The retained strip argument then identifies the path laws.

This uses time averaging of a growth coefficient after the signed
cutoff estimate. It does not replace that estimate by the time
integral of the raw signed residual. Such an exchange would need
control of the time variation of the comparison weights. Neither
the cutoff estimate nor the bounded elliptic assumptions follow
here from general (H), (L), (C). This is an analytical argument
without Lean verification.

[Integrated residual moment](INTEGRATED_FLUX_MOMENT.md) replaces the local cutoff tests by one upper-tail integral under the reference law.

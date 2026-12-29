# Entropy entrance from a single factor score

In [weighted entropy entrance](WEIGHTED_ENTROPY_ENTRANCE.md)
remove both joint Gaussian bounds. Instead, near zero assume for
some finite integer $m\ge1$ the reference score estimate
$$
 \sqrt t\,|\partial_y\log p_2(t,x,y)|
 \le C(1+|X|^m+|Y|^m),\quad
 X=(x-x_0)/\sqrt t,\quad Y=(y-y_0)/\sqrt t .
$$
All other assumptions including the weighted exponential test and
positive-strip identities remain. No density estimate on the first
law is required at the initial endpoint. This is an alternative
input, not a consequence of Gaussian density bounds.

## 1. A logarithmic upper bound involving dissipation

Use rescaled joint coordinates and denote the common price law by
$Q$ and the conditional factor densities by $f_i(Y|X)$. Suppress time.
All polynomial moments of both rescaled joint laws are uniformly
bounded near zero by bounded drifts and diffusions and the joint
point start. Write
$$
 I_X=\int f_1|\partial_Y\log(f_1/f_2)|^2,\qquad I=\int I_X dQ .
$$
The score assumption and the moment bounds imply
$\int dQ\int f_1|\partial_Y\log f_1|^2\le 2I+C$.
At almost every price $\sup f_1\le\int|f_1'|$ is bounded by
the square root of its Fisher information. Thus for
$L_X=\log^+\sup f_1$ we have $\int e^{2L_X}dQ\le C+2I$.

To bound the negative reference log density, integrate the score
between $Y$ and $Z$ and average $Z$ under $f_2$. Since
$\int f_2\log f_2\ge-C-\int Z^2 f_2$ by comparison with the standard
normal, this gives
$$
 -\log f_2(Y|X)\le C(1+|X|^{m+1}+|Y|^{m+1}+M_X),
 \qquad M_X=\int |Z|^{m+1} f_2(Z|X)dZ .
$$
In particular $M_X$ has uniformly bounded moments of every finite
order under $Q$. Jensen now gives
$$
 E(t)\le C+\tfrac12\log(C+2I(t)).
$$

## 2. Boundedness is forced by backward integration

The parent estimate gives $E'+cI/t\le g(t)$ with $g\ge0$
integrable, since $s$ is bounded below and $d^2\le2$.
Let $U=E-\int_0^t g$. Then $U$ is nonincreasing.
If at some sufficiently early time $t_0$ it exceeds a fixed large
threshold, it remains that large at all earlier dates. There
$I\ge c_1 e^{2U}$ by the logarithmic upper bound, so
$(e^{-2U})'\ge c_2/t$. Integration from $s$ to $t_0$ contradicts
positivity as $s\downarrow0$. Thus $E$ is bounded and
$\int_0^{t_0} I(t)dt/t<\infty$. Choose regular dates with $I\to0$.

## 3. Conditional identification along the sequence

Fix a large $K$. Outside a price set of probability tending uniformly
to zero as $K\to\infty$, we have $|X|\le K$ and both conditional
second moments at most $K$, by Markov. On these good prices,
for any $A\ge2\sqrt K$ each conditional law puts at least
$1-K/A^2$ in $[-A,A]$. The score bound bounds the oscillation
of $\log f_2$ there by a constant depending only on $K,A$.
The mass bound thus gives uniform upper and positive lower bounds
for $f_2$ there. Apply interval Poincaré to $h=\sqrt{f_1/f_2}$,
using $\int f_2|h'|^2=I_X/4$. For its $f_2$-weighted interval
mean $a_X\ge0$ this yields
$\int_{-A}^A f_2(h-a_X)^2\le C_{K,A} I_X$.
By the reverse triangle inequality the interval norm of
$(a_X-1)\sqrt{f_2}$ is at most the square root of this error
plus the difference in absolute value of the square roots of the
two interval masses. The latter is at most $\sqrt K/A$.
Adding the outside error gives
$$
 \int(\sqrt{f_1}-\sqrt{f_2})^2
 \le C_{K,A}I_X+C K/A^2
$$
on good prices. Average, send the sequence index to infinity, then
$A$ and finally $K$ to infinity. The averaged Hellinger distance
vanishes, so $\log(f_1/f_2)\to0$ in first-law probability since
$\sqrt{f_2/f_1}\to1$ in first-law square mean.

The positive log ratio is bounded by $L_X$ plus the polynomial
majorant from Section 1. These have uniformly bounded second moments
along the sequence. Thus its positive part tends to zero in expectation,
and $0\le E\to0$. The same Osgood closure and linear restart give
path uniqueness. No estimate on the price derivative was used for
this trace argument itself. The weighted comparison inequality
still has its own score hypotheses. No Lean certification is claimed.

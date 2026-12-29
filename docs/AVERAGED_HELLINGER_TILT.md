# Constructing the initial profile from averaged square-root increments

Keep the classical assumptions of [explicit tilt](EXPLICIT_CONDITIONAL_TILT.md)
and the same base units. Replace its initial tests (1) by the
following averaged condition. We allow the scalar comparison date
to move slightly as well. Put $r=\sqrt d$, $J=[1-5d/4,1-d]$,
$D_0=\tau^{-\delta}/w$, $F_u(l,z)=\sqrt{f(u,l,z)}$.
Use the dyadic radii $b_n=2^{-n}r$ and write $y=(l,z)$.
Set
$$
 A_n(u)=\frac1w\int_{|l|\le12w}\int_{\mathbb R}
 \dashint_{[-2b_n,2b_n]^2}|F_u(y+v)-F_u(y)|^2\,dv\,dz\,dl .
$$
Here the dashed integral denotes the uniform average. Assume
$$
 \dashint_J\left\{d^{-1}\sum_{n\ge0} A_n(s)
 +\frac1d\int_s^1[(B(u)-B(s))^2]\,du\right\}ds\le K D_0. \tag{1}
$$
The brackets average on $|l|\le8w$. No pointwise gradient test
on the initial profile or exponential integrability of a score
is required. For example the first term suffices if the averaged
$A_n$ are bounded by $K dD_0\,2^{-n\eta}$ for any fixed $\eta>0$.
The prefactor at $n=0$ is still a substantive restriction.

Choose one date $s$ meeting the joint bound, and write $f_s=F_s^2$.
Work on $[s,1]$, whose length lies between $d$ and $5d/4$.
The parent proof applies with unchanged constants up to fixed
factors: $s\ge11/16$ so its global entropy smoothing from $1/2$
has a fixed positive buffer (replace $3/4$ by $11/16$ there).
The resulting dissipation controls the requested last interval
$[1-d,1]$ by positivity.

## 1. Smoothing at the parabolic scale

Use the positive probability kernel
$K_r(v)=c r^{-2}\exp(-\sqrt{1+|v/r|^2})$ in both variables.
The function $p=K_r*f_s$ is a probability density in the factor
at each price by Fubini. We have
$$
 |\nabla\log p|\le 1/r,\qquad
 \frac1w\int_{|l|\le9w}\int
 \left((\sqrt p-F_s)^2+r^2|\nabla\sqrt p|^2\right)dz\,dl
 \le C(A_0(s)+d). \tag{2}
$$
For details, the integrated mean square shift against $K_r$
on this region is at most $C(A_0+d)$. On shells
$(m-1)r\le |v|<mr$ with $mr\le 2w$, split $v$ into $m$
equal steps. Cauchy–Schwarz gives a factor $m$ and a sum of
$m$ terms. Translate the integration region for each step within
$|l|\le12w$, then change variables from $v$ to $v/m$.
The bound per shell is $C e^{-c m}m^4 A_0$.
Remaining shells have $|v|\ge w$ since $r\le w$ and cost
$C e^{-c w/r}$ by factor normalization. This is $O(d)$ since
$w/r=R\tau^{-(1/2-\alpha)}$ with $\alpha<1/2$.
The first term of (2) follows from the reverse triangle inequality
in kernel $L^2$. For the second, subtract $f_s(y)$ under
$\nabla K_r$, use $|\nabla K_r|\le K_r/r$ and factor the difference
of squares. If $F_s(y)^2\le4p(y)$ this gives the claim by
Cauchy–Schwarz. Otherwise the mean square shift is at least
$(F_s(y)-\sqrt p)^2\ge p$ and the log gradient bound suffices.

## 2. Paying for the entropy inside each cell

Tile the plane by half-open squares of side $r$, retaining all
cells meeting $|l|\le8w$. Write $c_Q$ for the mean of $f_s$ on
a cell. There $p\ge c\,c_Q$ by kernel positivity on the scaled
unit square. For $e(a,b)=a\log(a/b)-a+b$ this implies
$$
 e(f_s,p)\le C e(f_s,c_Q)+C(\sqrt p-\sqrt{c_Q})^2 .
$$
Indeed normalize $c_Q=1$. For $p\ge4$ and $f_s\le p$ use
$e(f_s,p)\le p$, and for $f_s>p\ge4$ use monotonicity in the
second variable. For $c\le p\le4$ use quadratic comparison on
bounded ranges (including the continuous endpoint at zero)
and $f_s\log f_s$ growth at infinity.
The second squared difference integrates to at most
$Cw(A_0+d)$ by (2) and the cellwise reverse triangle inequality
applied to $F_s$ against its values on the same cell.

For the first term subdivide dyadically. At level $n$ the increase
in the integral of $x\log x$ for the cell averages equals the sum
of child areas times $e(c_{\rm child},c_{\rm parent})$.
The ratio is at most four, so these are bounded by a constant
times the areas times the squared differences of the square roots.
Comparing the two root means by reverse triangle inequality on
the product of the child and parent probability spaces bounds the
level sum by $Cw A_n(s)$: both points lie in the same parent of
side $b_n$. The finite-level decomposition passes to the limit
by differentiation and Fatou for the nonnegative entropy remainders
relative to the original cells. Hence
$$
 [H(f_s\mid p)]\le C(d+\sum_n A_n(s))\le C dD_0 .
$$

## 3. Transfer of the score without an exponential moment

Use $p_0=(1-d)p+d\gamma$ with a smooth probability density
$\gamma(z)=c\exp(-\sqrt{1+z^2})$. The entropy increase is at
most $2d$. This floor still gives the Gaussian lower bound used
for the outer entropy in the parent proof. By convexity of Fisher
information and (2),
$$
 [\int p_0|\nabla\log p_0|^2]\le C D_0,\qquad
 |\nabla\log p_0|\le C/r.
$$
Construct the parent's instantaneous tilt from $p_0$ and the
price ratio relative to $s$. Its bounded tilt gives $h\asymp p_0$.
The derivative formulas in that proof, the global price score
bound and $R\le1/r$ imply
$$
 |\nabla\log h|\le C/r,\qquad
 \int h|\nabla\log h|^2\le C\left(1+|B(u)-B(s)|^2+
 \int p_0|\nabla\log p_0|^2\right).
$$
Use $f\le2h+2(\sqrt f-\sqrt h)^2$ and
$\int(\sqrt f-\sqrt h)^2\le H(f\mid h)$ to conclude
$$
 \int(f+h)|\nabla\log h|^2\le
 3\int h|\nabla\log h|^2+C d^{-1} H(f\mid h).
$$
The last term stays inside the weighted energy. Its integrated
Gronwall coefficient is bounded by $5C/4$, independently of
the radius and the price wing. The first term meets the averaged
test by (1). All remaining steps, including outer entropy control,
shrinking rectangles and the separate path restart, are as in
the parent proof.

This sufficient test is not derived from total dissipation.
In particular it retains the scalar increment test, the global
price score bound and the classical bounded elliptic assumptions.
No Lean certification is claimed.

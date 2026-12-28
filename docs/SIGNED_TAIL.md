# Signed logarithmic criterion for the ancient frozen equation

Use the notation of the [moving cutoff proof](TAIL_CUTOFF.md).
Choose one fixed scale for all sections, and write $V$ for the level
in those units. Let $F(v)=P(V\le v)$, $M=E_P V$, $G(v)=E_P[V1_{V\le v}]/M$.
Define the probability $R_P=\max(1,V)P/E_P\max(1,V)$ and its level
CDF $C_P$. It depends on the section and is not a common reference.

**Theorem.** Assume uniformly almost everywhere
$E_P[V^{-\alpha}+V^p]\le K$ with $\alpha>1/2$ and $p>7/4$.
Every ancient frozen solution is constant if, for some $\delta>0$,
$$
 \int_0^1 C_P(v)^2\,\frac{dv}{v}
 +\int_1^\infty(1-C_P(v))^2\,\frac{dv}{v}\le1-\delta .
$$
A simpler sufficient condition in the same fixed units is
$$
 F(v)\le Mv\quad(0<v<1),\qquad 3E_P V^2\le8M ,
$$
together with the moment assumption above. The theorem does not
require conditional densities. Its conditions are additional to HLC.

## A class with moving means

As an example suppose every conditional level law satisfies
$E[(V-v)_+]\le M P(V>v)$ for every $v\ge0$. This means the expected
remaining lifetime above any level is at most the initial mean.
It implies $M\le v+M(1-F(v))$ and, by integration, $E V^2\le2M^2$.
If all means lie in $[1,4/3]$, both sufficient inequalities follow.
In original units this requires a common positive lower bound on
the means and a ratio at most $4/3$ between their upper and lower bounds.

This includes gamma level laws of arbitrary shape $k\ge1$ in this
mean range. Indeed the residual density at threshold $v$ divided by
the original density at $x>0$ is proportional to $(1+v/x)^{k-1}$,
a decreasing function of $x$. Its covariance with $x$ is nonpositive
by the independent-copy covariance identity. This proves the residual
mean bound. The inverse moments for fixed $1/2<\alpha<1$ are uniform
even if the shapes vary. For unit mean the Laplace transform
$(1+t/k)^{-k}\le(1+t)^{-1}$ by Bernoulli's inequality. Integrate
against $t^{\alpha-1}/\Gamma(\alpha)$ and use $M\ge1$.
These are examples of admissible conditional sections. A gamma
factor marginal does not imply this property after conditioning on price.

## Proof of the simpler test

Set $a_0=E_P(1-V)_+$, $Z=E_P V^2$. The denominator of $R_P$ is
$M+a_0$. Multiplying the logarithmic test by its square gives the sum
$$
 L=\int_0^1 F(v)^2\,dv/v,\qquad
 U=\int_1^\infty [M(1-G(v))]^2\,dv/v .
$$
We have $L\le M a_0$. Since the tilted tail is at most one,
$$
 U\le M E_P[V\log\max(1,V)]
 \le 3M(Z+a_0)/8-M^2/100 .
$$
Indeed the tangent at $8/3$ gives $\log x\le3x/8-1/100$ since
$\log(8/3)<0.99$ (use the exponential series through degree four).
Also $V\max(1,V)\le V^2+(1-V)_+$. Thus
$L+U+M^2/100\le(M+a_0)^2$. Uniform bounds on $M$ and $1/M$
give the required strict margin.

## The exact sign at the limiting weights

For two sections take CDF difference $d$, tilted difference $e$ and
the primitives $J,U_{\rm tail}$, masses $l,u$ and sum $S=l+u$
from the moving cutoff proof. In all coefficients below use the second
law $P=P_2$. First use the formal endpoint weights $\lambda=2,q=0$.
In the lower and upper log coordinates $x\ge0$ put
$$
 j(x)=e^x J(e^{-x}),\quad r(x)=U_{\rm tail}(e^x),\quad
 g(x)=e^x G(e^{-x}),\quad k(x)=1-G(e^x).
$$
The traces are $j(0)=l,r(0)=u$. The two derivative variables for $d$
are $j-j'$ and $-r'$. Integration by parts in the exact flux identities
gives
$$
 M_1\int w d e\,dv
 = X+(l^2+u^2)/2+S(a l+T),\quad X=\int(j'^2+r'^2)\,dx ,
$$
where $h(x)=\int_x^\infty g(y)\,dy$, $a=h(0)=a_0/M$, and
$T=\int[(h-g)j'+k r']\,dx$. In fact the lower correction is
$\int(j-j')g=a l+\int(h-g)j'$. Tonelli gives
$h+g=F(e^{-x})/M$ almost everywhere, and $2\int hg=a^2$.
Consequently
$$
 T^2\le B X,\qquad B=\int[(h-g)^2+k^2]=(L+U)/M^2-2a^2 .
$$
This is where retaining the sign matters. The complete square is
$$
 X+ST+\left(l+\tfrac{a-1}{2}S\right)^2+
 \tfrac14((1+a)^2-2a^2)S^2 .
$$
By hypothesis $(1+a)^2-2a^2-B\ge\delta(1+a)^2$.
As $a,B$ are uniformly bounded, choose a uniform $0<\theta<1$ small
enough that $B/(1-\theta)\le B+\delta/2$. Absorb $ST$ against
$(1-\theta)X$ and retain $\theta X$, the displayed square and
$\delta S^2/8$. These dominate $X+l^2+u^2$ up to a uniform positive
constant, since $l$ is the square's linear argument minus $(a-1)S/2$
and $u=S-l$.

## Returning to admissible exponents

At the endpoints the derivative bound alone need not control the
weighted difference norm. Choose $\lambda=2+\eta,q=\eta$ with
$\eta>0$ small enough for $(\lambda-1)/2<\alpha$ and $7/4+q/2<p$.
Redefine $j=e^{\lambda x/2}J(e^{-x})$ and
$r=e^{q x/2}U_{\rm tail}(e^x)$. All integrations by parts have
vanishing terms at infinity by the moment bounds. The principal part
is now exactly
$$
 \int[j'^2+r'^2+\lambda(\lambda-2)j^2/4+q(q+2)r^2/4]\,dx
 +(\lambda-1)l^2/2+(q+1)u^2/2.
$$
The coefficient of $S$ becomes
$$
 \int[(\lambda j/2-j')e^{\eta x/2}g+
           (r'-qr/2)e^{\eta x/2}k]\,dx .
$$
It differs from $a l+T$ evaluated on the **new** $j,r$ by at most
$C\eta(\sqrt X+|l|+|u|)$. Indeed $g\le C e^{-\alpha x}$ and
$k\le C e^{-(p-1)x}$. Use $|j(x)|\le |l|+\sqrt{xX}$ and the
corresponding bound on $r$, Cauchy-Schwarz for derivatives, and
$e^{\eta x/2}-1\le(\eta x/2)e^{\eta x/2}$.
After multiplication by $S$ this error is absorbed by the uniform
gap. The positive bulk terms now control the missing $L^2$ norms
for fixed $\eta$. Therefore the pairing dominates
$\int wv d^2=\int[(\lambda j/2-j')^2+(qr/2-r')^2]\,dx$.

Only the secant coercivity step of the moving cutoff proof has changed.
All its auxiliary flux bounds use bounded weighted tails, which follow
here from exponential decay of $g,k$ and sufficiently small $\eta$.
The spatial tests, truncated time test and recovery of the full
factor kernel then apply unchanged.

The TailCDF lemmas log_tail_exchange, trace_square, signed_trace_gap
and moment_margin concern the algebra of the estimate. The integral
identities, perturbation, gamma application and PDE proof are analytic.
No deduction for the six original models or the price atom is claimed.

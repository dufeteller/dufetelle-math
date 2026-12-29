# Derivative-free contraction for the common second-moment balance

Use the notation and equation (1) of
[unbounded scale recovery](UNBOUNDED_SCALE_RECOVERY.md). On each
closed positive time strip assume
$$
 A\ge a_0>0,\quad Aw\in L^1\cap L^2,\quad C,G\in L^1,
 \quad |C|\le C_1\sqrt A|w|+C_2\sqrt{q|w|},
$$
with measurable finite coefficients, and $q$ a bounded probability
density in price on the strip. Assume $G=0$ where $w=0$.
Use distributional solutions with weak measure traces at the two
dates (Lebesgue dates suffice). No spatial derivative of $A$ or
$w$ is required. Then for almost all $s<t$ in the strip,
$$
 \|w(t)\|_1\le\|w(s)\|_1+
 \int_s^t\int (\operatorname{sgn}(w)G)_+ . \tag{1}
$$
The Osgood bound and initial trace in the linked note therefore
give $w=0$. This replaces its Sobolev hypotheses by global flux
integrability. It still requires the common normalized second moment.

## 1. Backward tests with an independent potential

Fix a terminal smooth compact test $f$ with $|f|\le1$ and a smooth
compact space-time function $V\ge0$. First keep $V$ fixed.
For smooth bounded approximations $a_0\le a\le N$, $|b|\le K$
solve backwards from $f$ with spatial operator
$$
 \tfrac12 a(\partial_{xx}-\partial_x)+b\partial_x-V .
$$
Take approximants smooth with bounded derivatives. The solution
$\phi$ has $|\phi|\le1$ by the maximum principle. Write $\tau$
for reverse time, $h=\phi_x$, $d=b-a/2$. Then
$$
 h_\tau=\tfrac12(ah)_{xx}+(dh)_x-(V\phi)_x .
$$
In particular $\sup_\tau\|h\|_1\le\|f'\|_1+\int\|V_x\|_1=:M$
by the forward absolute-value inequality, since the potential
term is $-Vh-V_x\phi$. This estimate does not differentiate
the limiting rough coefficients. For a direct justification use
smooth periodic problems on circles of length tending to infinity
with $f,V$ extended from their compact supports. The diffusion
sign inequality follows from $\operatorname{sgn}(ah)=\operatorname{sgn}h$
and the distributional inequality for $|ah|$. The drift sign
integrates to zero. Modify $a,b$ only outside increasing compact
sets to make them periodic, preserving bounds. Local parabolic
compactness for fixed smooth coefficients gives a whole-line
solution and the integral estimates below by lower semicontinuity.

## 2. Controlling the cost of the price drift

On these circles of length at least two let $P=(1-\partial_{xx})^{-1}h$.
The periodic kernel and its first derivative are bounded uniformly
by periodizing $\exp(-|x|)/2$. Thus $|P|+|P_x|\le C M$.
Since $P_{xx}=P-h$, differentiating the nonnegative energy gives
$$
 \tfrac12\partial_\tau\int hP
 =-\tfrac12\int a h^2+\tfrac12\int ahP-\int dhP_x+\int V\phi P_x .
$$
Consequently $\iint ah^2\le C_{f,V,s,t}(1+N+K)$.
This linear dependence on $N$ is important. Testing the backward
equation in reverse time by $-\phi_{xx}$ now gives by Young
$$
 \sup_\tau\int h^2+\iint a|\phi_{xx}|^2
 \le C_{f,V,s,t}(1+K^2)(1+N+K).
$$
Indeed $d^2/a\le C(a+K^2/a_0)$ and $\iint V^2/a$ is bounded.
In particular for fixed $K$ the norm of
$\sqrt a(\phi_{xx}-\phi_x)$ is $O_K(\sqrt N)$.

## 3. Approximation in the weak equation

Write $C=C^{(1)}+C^{(2)}$ by clipping $C$ first at
$C_1\sqrt A|w|$, so $|C^{(2)}|\le C_2\sqrt{q|w|}$.
The first component may have an unbounded drift ratio. To include
it in the preceding energy estimates use
$$
 a_N=\min(A,N),\quad
 b_{N,K}=1_{\{A\le N\}} C^{(1)}/w+
             \operatorname{clip}_{[-K,K]}(C^{(2)}/w)
$$
with zero ratios on $w=0$. Here $|b_{N,K}|\le C_1\sqrt{a_N}+K$.
Approximate the pair by common positive mollification after bounded
extension. Jensen preserves $|b|\le C_1\sqrt a+K$. The estimates
of section 2 still hold with constants depending on $C_1$: in
the resolvent estimate $|d|\le C(1+N+K)$ and in the gradient
estimate $d^2/a\le C(1+a+K^2/a_0)$.

Testing the weak equation gives the two endpoint pairings, source
$\iint (G+Vw)\phi$, and errors paired against
$(A-a)w(\phi_{xx}-\phi_x)/2$ and $(C-bw)\phi_x$.
Spatial cutoffs can be removed for fixed smooth approximants by
bounded derivatives and the strip integrability. For fixed $N,K$
the mollification errors vanish by dominated convergence in
$L^2(|w|^2dx\,dt)$ and the derivative estimates. For the unbounded
diffusion tail bound the integral by
$$
 C_K\sqrt{1+N+K}\,
 \left(\iint_{\{A>N\}}\frac{|Aw|^2}{a}\right)^{1/2}.
$$
First send the mollification radius to zero, giving denominator
$N$ there. Next send $N$ to infinity, obtaining zero by $Aw\in L^2$.
The discarded first drift component is bounded in $L^2$ by
$C_1\|Aw\,1_{A>N}\|_2/\sqrt N$ and hence also vanishes.
The second clipped drift remainder is bounded pointwise by
$C_2^2 q/K$ since on the clipped set $K|w|\le C_2\sqrt{q|w|}$.
Its paired cost is at most $C_2^2\|q\|_\infty(t-s)M/K$ by
the uniform variation estimate. Send $K$ to infinity last.
There is no need to pass to a limit of the test functions themselves.

We obtain $\int w(t)f\le\|w(s)\|_1+\iint |G+Vw|$.
Approximate $\min(j,(-G/w)_+)$ by smooth nonnegative compact
potentials in $L^1(|w|dx\,dt)$, then let $j$ increase. The source
norm tends to $\iint(\operatorname{sgn}(w)G)_+$ by dominated
convergence. The dependence of earlier bounds on each fixed
potential is harmless in this order of limits. Duality proves (1).

## 4. A check using unconditional moments

For either candidate write $n=E[U\mid X]$ and
$F_2=E[U^2\mid X]/n$. Conditional Cauchy-Schwarz gives
$F_2^2\le E[U^3\mid X]/n$. For conjugate exponents $r,r'>1$,
Jensen and Hölder give
$$
 \int q^2 F_2^2\,dx\le \|q\|_\infty
 (E U^{3r})^{1/r}(E U^{-r'})^{1/r'} .
$$
Uniform boundedness of these moments on each positive strip
suffices for both $L^2$ and $L^1$ flux integrability since
$|Aw|\le\|a_{\rm target}\|_\infty q(F_{2,1}+F_{2,2})$.
In fact for any $k>3$ use conditional interpolation between
orders one and $k$ instead. With $\theta=2/(k-1)$ this gives
$F_2^2\le(E[U^k\mid X]/n)^\theta$, and therefore
$
 \int q^2F_2^2\,dx\le\|q\|_\infty
 (E U^k)^\theta (E U^{-2/(k-3)})^{1-\theta}.
$
Here Hölder uses exponents $1/\theta,1/(1-\theta)$ and conditional
Jensen bounds the negative power of $n$. Thus when all positive
moments are available any strictly positive inverse moment order
suffices for this flux check. For $k=5$ only the first inverse
moment is needed. For the CIR-type and exponential OU cases of the linked note
the stated mixed flux bounds follow from its formulas, and the
source is integrable under these moment bounds. The product identity,
trace and common normalized moment conditions are still required.
This is an analytical argument without Lean verification.

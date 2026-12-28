# Ancient rigidity by a scalar entropy comparison

Consider the [frozen equation](BLOW_UP.md) on $s<0$, $x\in\mathbb R$,
$$
 P_s=H_{xx},\qquad H=VP/M,\qquad M=\int V\,dP .
$$
Here $P$ is a probability kernel on a standard Borel factor space,
$V$ is a fixed Borel function, $0<a\le V\le b<\infty$.
Set $l=a/b$, $u=b/a$, $\gamma=l/(2u)$.

[A one-scale excess estimate](FROZEN_EXCESS.md) removes the prescribed decay rate and density assumptions for a related rigidity test.

## Result

Let $R$ be a fixed reference probability, $H_R=VR/M_R$.
Write $F=D_{\rm KL}(P\Vert R)$ and $G=D_{\rm KL}(H\Vert H_R)$.
Suppose $F$ is essentially bounded and $F_s\le G_{xx}$
distributionally. Sufficient regularity for this inequality is proved
below. Suppose for some sequence of common Lebesgue times $-T_j$
tending to minus infinity
$$
 \int_{\mathbb R} \exp[-x^2/(8u T_j)] F(-T_j,x)\,dx
       =o(T_j^\gamma).
$$
Then $P=R$ almost everywhere. In particular a uniform finite spatial
entropy integral at those times suffices for every finite contrast.
The statement permits singular reference probabilities, including
arbitrarily separated finite collections of atoms. It is an ancient
rigidity test with an extra decay hypothesis, not a proof of
nonlinear LSV uniqueness.

## Entropy comparison without a small contrast assumption

For $p=dP/dR$ put $B(z,c)=z\log(z/c)-z+c$, with $0\log0=0$.
Then
$$
 M G=\inf_{c>0}\int V B(p,c)dR,\qquad
 F=\inf_{c>0}\int B(p,c)dR .
$$
Indeed the minimizers are $M/M_R$ and one. Since $B\ge0$,
$a F\le M G\le b F$, hence $l F\le G\le u F$.
Only the positivity and boundedness of the multiplier enter here.

## Deriving the subsolution inequality

One sufficient condition is $p$ bounded on the full domain with
$p_x\in L^2_{\rm loc}(ds\,dx;L^2(R))$. For finite factor spaces
and full-support $R$ this requires only local spatial energy of the
component probabilities. Then $h=dH/dR=Vp/M$ has the same local
Sobolev regularity and $p_s$ is locally in the spatial dual energy
space. Testing the equation with a compact nonnegative scalar
$\chi$ times $\log(p+\epsilon)$ is justified by time averaging
on a larger interval: the derivatives of the regularized entropy
are Lipschitz on the bounded range for fixed $\epsilon$, and
the averaged gradients converge strongly in local $L^2$.
Use the entropy integrand $B(p+\epsilon,1)$. Its flux derivative
and dissipation are
$$
 J_\epsilon=\int\log(p+\epsilon)h_x\,dR,\qquad
 I_\epsilon=\int\frac{p_x h_x}{p+\epsilon}\,dR .
$$
Thus the regularized entropy derivative is
$\partial_x J_\epsilon-I_\epsilon$. Since
$p_x=M h_x/V+p M_x/M$ and $\int h_x dR=0$,
$$
 I_\epsilon=\int\frac{M h_x^2}{V(p+\epsilon)}dR
 -\frac{M_x}M\int\frac{\epsilon h_x}{p+\epsilon}dR
 \ge -C\epsilon |M_x|^2
$$
by Young, retaining half the positive term if desired.

To identify the flux, put $U_\epsilon=\int V B(p+\epsilon,1)dR$.
Direct differentiation gives
$$
 J_\epsilon=\frac{\partial_x U_\epsilon}{M}
 -\frac{M_x}{M^2}\int V p\log(p+\epsilon)dR.
$$
Both undifferentiated integrals converge boundedly. The first
derivative is passed distributionally by integrating against the
test divided by $M$, whose spatial derivative is locally square
integrable. With $A=\int Vp\log p\,dR$ the limit is
$\partial_x[(A-M+M_R)/M]+(M_R-M)M_x/M^2$
$=\partial_x[A/M-\log(M/M_R)]=G_x$.
This proves the claim without strict positivity of $p$.
The use of Hilbert-valued tests follows by density from the weak
equation against bounded factor tests.

## A single backward test

For $r>0$ define
$$
 K(r,x)=r^{-\gamma}\exp(-x^2/(4ur)).
$$
For any $c\in[l,u]$,
$$
 (K_r-cK_{xx})/K
 =\frac{c-l}{2ur}+\frac{(u-c)x^2}{4u^2r^2}\ge0 .
$$
Fix a terminal Lebesgue time $\sigma<0$. Test from $-T_j$ to
$\sigma$ with $K(1+\sigma-s,x)$. The spatial cutoffs can be
removed for each finite interval by boundedness and Gaussian decay.
Time cutoffs give the endpoint traces for Lebesgue times. A common
full-measure time set suffices by separability of $L^1(dx)$ and
the uniform bound on $F$. Taking $c=G/F$ where $F>0$ and $l$
elsewhere gives
$$
 \int K(1,x) F(\sigma,x)dx
 \le \int K(1+\sigma+T_j,x) F(-T_j,x)dx .
$$
Eventually $T_j/2\le1+\sigma+T_j\le2T_j$. The hypothesis forces the
right side to zero. Strict positivity of $K$ finishes the proof.

The constant reference may even vary with $j$ if the subsolution
hypothesis and boundedness hold for each such reference and the
times are simultaneous Lebesgue times. The terminal integrals then
tend to zero for a.e. $\sigma$. Pinsker and Cauchy-Schwarz imply
that $P$ converges in the sense $\int K(1,x)\|P(\sigma,x)-R_j\|_{\rm TV}dx
\to0$. Fixing one such time makes $R_j$ Cauchy in total variation
by the triangle inequality. Its unique limit works at all those times.

The missing step is the decay rate at remote times. Bounded entropy
alone gives $O(\sqrt{T_j})$ for the weighted integral, which does not
meet the little-oh hypothesis. The scalar algebra is recorded in
BlowUp. The entropy chain rule and comparison are analytical.

# Explicit ancient rigidity through contrast 42

The [rank-one correction](LEVEL_CORRECTION.md) works for every
$0<L=\log(b/a)\le\log 42$ with $\epsilon=1/(z+L)$ and $z=127/20$.
Consequently every ancient probability kernel solution of the
[frozen equation](BLOW_UP.md) is constant for $b/a\le42$.
The case $a=b$ is the heat equation. The number 42 is a sufficient bound.

## Splitting a cut

Use the notation of the correction note. The two pieces have lengths
$r,s$ with $r+s=L$. Orient each from its outer endpoint towards the cut.
On a piece of length $l$ use $f$ from the logarithmic metric, reflected
on the upper piece, with $f(0)=0$. Write
$$
 Q_l(f)=\int_0^l(f'^2-f^2/4),\quad
 a_l(f)=\int_0^l e^{-x/2}(f'+f/2),\quad
 b_l(f)=\int_0^l e^{x/2}(f'-f/2).
$$
The global moments on the pair $(f,g)$ are
$$
 A=a_r(f)-e^{-L/2}b_s(g),\qquad B=b_r(f)-e^{L/2}a_s(g).
$$
Indeed on the reflected piece $k=-g'+g/2$ and $h=-g'-g/2$.
We need positivity of $Q_r+Q_s-\epsilon AB$. A zero-length piece
is omitted. The coordinate map from $k$ to the pair is a bounded
isomorphism for the derivative norms, by solving $f'+f/2=k$ and
$-g'+g/2=k_{\rm reflected}$ from zero initial data.

## The two-dimensional reduction

Write $Q_l(f,w)$ for the polarized form. When $\cos(l/2)\ne0$ the
representatives for $a_l,b_l$ under this form are respectively
$$
 u=2\cos(x/2)-2e^{-x/2}+2\tan(l/2)\sin(x/2),\quad
 v=2e^{x/2}-2\cos(x/2)-2\tan(l/2)\sin(x/2).
$$
For example $-u''-u/4=e^{-x/2}$ and $u'(l)=e^{-l/2}$.
For $v$ the right side is $-e^{x/2}$ and $v'(l)=e^{l/2}$.
Integration by parts gives the asserted representatives. Direct
integration yields the matrix of their pairings, divided by two,
$$
 \begin{pmatrix}
 \tan(l/2)&l-\tan(l/2)\\
 l-\tan(l/2)&\tan(l/2)
 \end{pmatrix}.
$$
In particular the exponential term in $u'+u/2$ cancels, as does
the exponential term in $v'-v/2$. For the diagonal integrals the
primitives are respectively $2e^{-x/2}(\sin(x/2)-\tan(l/2)\cos(x/2))$
and $2e^{x/2}(\sin(x/2)-\tan(l/2)\cos(x/2))$.
Set $t=\tan(r/2)$, $u_*=\tan(s/2)$, $D=e^L$,
$C=D+D^{-1}-2$. Combining the pieces gives the half matrix for
$A,B$ with entries
$$
 X=t+D^{-1}u_*,\quad
 Y=t+D u_*,\quad Z=L-t-u_*,
$$
where $X,Y$ are diagonal and $Z$ is off diagonal.
A null vector of the corrected bilinear form satisfies
$Q(\cdot,w)=\epsilon(B A(w)+A B(w))/2$ for every test pair $w$.
Evaluating both moments shows that its two-dimensional determinant
is $(1-\epsilon Z)^2-\epsilon^2 XY$.
Here $XY=Ctu_*+(t+u_*)^2$.

## Removing the poles

For clarity, the full finite system uses unknowns $A,B$ and one
homogeneous coefficient per nonempty piece. On each piece put
$(m,n)=\epsilon(B,A)/2$ on the lower piece and
$(m,n)=-\epsilon(e^{L/2}A,e^{-L/2}B)/2$ on the upper piece.
The forced equation with zero left trace has general solution
$$
 m(2\cos(x/2)-2e^{-x/2})+
 n(2e^{x/2}-2\cos(x/2))+2p\sin(x/2).
$$
Its remaining boundary condition is
$p\cos(l/2)=(m-n)\sin(l/2)$.
Use these rows first with the $p$ columns first, followed by the two
moment definitions with identity coefficients on the left. Eliminating
the $p$ columns away from poles gives the preceding two-dimensional
determinant multiplied by $\cos(r/2)\cos(s/2)$. All original rows are
continuous, so the resulting formula holds even at a pole by continuity.
For an empty piece an extra row $p=0$ has no effect.

After multiplying by $(z+L)^2$, the full determinant is
$$
 z^2\cos(L/2)+2z\sin(L/2)+(z^2-C)\sin(r/2)\sin(s/2).
$
It is positive. Indeed $C=(D-1)^2/D\le41^2/42<z^2$ by monotonicity
on $D\ge1$, and both piece sines are nonnegative. For $L\le\pi$
the first two terms suffice. Otherwise
$0<L/2-\pi/2<3/10$ using $\pi>3.14$ and $\log42<3.74$
(the exponential series through degree 14 at $187/50$ already exceeds
42). Hence $\cos(L/2)\ge-3/10$ and $\sin(L/2)\ge191/200$
by the elementary sine and cosine bounds. The first two terms sum
to at least $z(191/100-3z/10)=z/200>0$.

## From invertibility to a uniform gap

In the $k$ coordinates the symmetric operator of the corrected form
is identity plus compact operators, by the square-integrable kernel
and the two moment functionals. Transport it unitarily to the fixed
unit interval as in the correction note. It depends continuously in
operator norm on $(L,r/L)$, extending at $L=0$ to the identity.
Indeed the kernel is bounded by $L e^{L/2}$ and the moment weights
are $O(\sqrt L)$ there. For every fixed cut fraction the bottom of
the spectrum starts at one and varies continuously. Reaching zero
would give a nonzero null vector since the perturbation is compact.
The determinant excludes that possibility. Compactness of the parameter
rectangle now gives a common positive lower bound. This argument uses
invertibility of the polarized form, not merely a sign test on two modes.

Averaging cuts gives secant coercivity in the corrected norm as before.
The [weak difference estimates and heat argument](LEVEL_METRIC.md)
give the claim. This is a result for the frozen equation, with the
same additional assumptions as before for the interior rescaling
application. It does not settle the point start or unbounded levels.

The Lean statements in LevelCorrection cover the polynomial reduction,
pole removal identity and numerical sign estimate beyond the half turn.
The ODE reduction and operator argument are analytical proofs.

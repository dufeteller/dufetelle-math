# A rank-one correction crosses the optimal diagonal threshold

Keep the [double cumulative theorem](LOG_CONTRAST_DOUBLE_TAIL.md)
with a fixed correlation bound $r<1$. Put
$\lambda=1-r^2$, $L=\pi\lambda$, $R_0=e^L$.
There exists $\delta(r)>0$ such that nonlinear path uniqueness holds
for every measurable $0\le\theta(t,x)\le (1+\delta)(R_0-1)$.
In particular the [diagonal threshold](SHARP_DIAGONAL_FLUX_WEIGHT.md)
can be crossed. The gain here is existential.

## 1. The two exceptional directions

Freeze the weight $\omega$ and coordinate $u$ of the diagonal proof
at $R_0$, even when the actual contrast is larger. Work in
$X=L^2(\omega\,dy)$, equivalently $L^2(0,L;du)$ since
$\omega dy=e^{u-u/\lambda}du/(R_0-1)$. Put $B=e^u$.
For threshold $z\in[0,L]$ define
$$
 T_zD=f-J_z,\quad f=BD,\quad
 J_z(u)=\int_0^u f-1_{u\ge z}\int_0^L f .
$$
The operator $D\mapsto J_z$ is compact and norm-continuous in $z$
by its square-integrable kernel. The diagonal proof yields
$$
 Q_z(D)=(D,T_zD)_X-r^2(D,BD)_X\ge0.
$$
For interior thresholds equality requires $D=0$ since both
subintervals are shorter than $L$. At $z=L,0$ respectively the
null spaces are spanned by $D_i=e^{-u}J_i'$, where
$$
 J_1=e^{\alpha u}\sin(\alpha u),\quad
 J_2=e^{\alpha u}\cos(\alpha u),\quad \alpha=1/(2\lambda).
$$
This follows from equality in the reflected Dirichlet inequality.
Write $Z_i=J_i'-J_i$ for the corresponding fluxes.

## 2. One functional lifts both null spaces

The four functions $D_1,D_2,Z_1,Z_2$ are linearly independent.
The first pair spans the sine and cosine at frequency $\alpha$
times $e^{(\alpha-1)u}$ and the second spans them times
$e^{\alpha u}$ (the second coefficient determinant is
$(\alpha-1)^2+\alpha^2$). The four complex exponents are distinct.
Hence there is a real $\ell(D)=\int_0^L k(u)D(u)du$ with
$k\in C_c^\infty(0,L)$ such that
$\ell(D_i)=\ell(Z_i)=1$ for both indices. Explicitly invert the
Gram matrix of the four functions with any smooth nonnegative
compact cutoff positive on an open interval, and multiply the
resulting combination by that cutoff.

On the unit sphere, $Q_z(D)\to0$ along any sequence forces a
subsequence to converge strongly to a normalized null vector at an
endpoint. Indeed pass to a convergent threshold and weak limit of
the inputs. The compact term converges, whereas the positive part
$\lambda(D,BD)_X$ is weakly lower semicontinuous. Nonnegativity at
the limit forces convergence of these weighted norms, hence strong
convergence. Thus $\ell(D)\ell(T_zD)$ is uniformly strictly positive
for sufficiently small $Q_z(D)$ on the sphere. Elsewhere it is
uniformly bounded in absolute value and $Q_z$ has a positive lower
bound. Choosing $\epsilon>0$ sufficiently small gives
$$
 Q_z(D)+\epsilon\ell(D)\ell(T_zD)\ge c\|D\|_X^2
$$
uniformly, with $c>0$.

For $\beta=\theta/(R_0-1)$ the step flux without the scalar $a/n_1$
is $T_{\beta,z}=(1-\beta)I+\beta T_z$, with
$V_\beta=1-\beta+\beta B$. The corrected form with subtraction
$r^2(D,V_\beta D)_X$ is affine in $\beta$ and at zero dominates
$\lambda\|D\|_X^2$. It thus stays uniformly positive on $[0,1]$
and, by the uniform operator bounds, on $[0,1+\delta]$ for some
$\delta>0$. Averaging over the actual threshold distribution and
multiplying by $a/n_1$ preserves the strict gap.

## 3. No new leading factor terms

Replace the energy by
$$
 E_\epsilon=\int e^x(\|P\|_X^2+\epsilon|\ell(P)|^2)\,dx .
$$
This is equivalent to the old energy. In factor coordinates
$\ell(P)=\int \psi(y)P(y)dy$ with $\psi=k(u(y))u'(y)$ smooth and
compactly supported. The scalar price integration by parts therefore
contributes exactly $-\epsilon\ell(D)\ell(Z_c)$ inside the price
integral. It is justified by the same scalar strip chain rule.
For the other contributions, at each price,
$$
 |\ell(C)|\le K\|D\|_X,\qquad
 |\ell(\partial_y(A P_y)/2-bP_y)|\le K\|P_y\|_X.
$$
The first follows by moving the derivative of $D$ onto $\psi c$
and testing the probability term against $\psi$. The second moves
the outer derivative onto $\psi$. The parent regularity proof
requires no contrast condition to obtain $P_y$ in the weighted
space. Thus the new errors cost arbitrarily small fractions of
$\|D\|^2+\|P_y\|^2$ plus a constant times the energy.

The original mixed leading term is unchanged. Completing its square
with the factor dissipation costs at most $r^2(D,vD)_X$ with
$v=aV/n_1$. The strict gap above controls $D$, and the square
together with that gap controls $P_y$ by uniform ellipticity and
boundedness. Grönwall and the unchanged linear restart now give
path uniqueness.

This proof gives no arbitrary-contrast theorem. In particular the
strict gain need not be uniform as $r$ approaches one. General
multipliers and degenerate diffusions remain outside the argument.
No Lean verification is claimed.

# A three-value obstruction to every fixed common quadratic threshold energy

This answers the continuation question in
[the jump correction](THRESHOLD_JUMP_CORRECTION.md) negatively.
Write $T_pG=zG-\int_A^zG+\mathbf1_{z\ge p}\int_A^B G$.
If $B/A\ge9580/137$ (a threshold strictly below 70), no fixed real symmetric bilinear form $Q$ can satisfy
$$
 Q(G,T_pG)>0\qquad(G\ne0,\ p\in[A,B])
$$
on the full threshold space. It suffices to test a two-dimensional
space of step functions and three thresholds. Neither boundedness
nor a finite-rank restriction on the form is needed for this test.
This is not a counterexample to nonlinear uniqueness.

## 1. Exact rational certificate

Set $D=825316$ and define
$$
 O=\frac1{901}\begin{pmatrix}
 420&224&765\\675&360&-476\\424&-795&0
 \end{pmatrix},\qquad S=\operatorname{diag}(15/2,1,0),
$$
$$
 P_0=\frac1D\begin{pmatrix}
 51296&37680&93432\\37680&329760&-436016\\
 93432&-436016&1856961
 \end{pmatrix},\qquad
 K=\frac1{15D}\begin{pmatrix}
 0&1161240&776768\\-1161240&0&-10923300\\
 -776768&10923300&0
 \end{pmatrix}.
$$
Direct multiplication gives $OO^\top=I$, $K^\top=-K$ and
$S P_0-KS=O$. Also
$$
 (137/4000)I<P_0<(479/200)I .
$$
For reproducibility the leading principal minors of
$D(4000P_0-137I)$ are
$92115708$, $88372419310389264$, $1309129588854827691198912$.
Those of $D(479I-200P_0)$ are
$385067164$, $126774460943783696$, $15585316558950035790144$.
Thus Sylvester's criterion suffices without numerical eigenvectors.
The spectrum is simple, for example because the columns
$e_1,P_0e_1,P_0^2e_1$ are independent (the determinant after
scaling the last two columns by $D,D^2$ is $8563708913353344$).

Put $P=OP_0O^\top$, $Z=SO^\top$, $j=O e_3$.
Then
$$
 ZP-KZ=I,\qquad Zj=0,\qquad ZPj=j,\qquad \|j\|=1 .
$$
Let $p_i$ and $\Pi_i$ be the eigenvalues and orthogonal spectral
projections of $P$. These values lie strictly inside the displayed
interval of ratio $9580/137$. A common positive rescaling of all
thresholds rescales the operators by the same positive factor
under the coordinate change, so it suffices to work on any
interval containing these values.

## 2. Build the dual witness

Define the vector of three input functions in ordinary Euclidean
coordinates by
$$
 G(z)=-\sum_{p_i\le z} Z\Pi_i j .
$$
It vanishes below the lowest and above the highest eigenvalue.
Its integral is $-Z(BI-P)j=j$, hence at least one component is
nonzero. Its vector output is
$$
 zG(z)-\int_A^z G(v)dv+\sum_{p_i\le z}\Pi_i j
 =\sum_{p_i\le z}(I-p_i Z)\Pi_i j=K G(z).
$$
Choose an orthonormal eigenbasis $v_i$ of $P$ and set
$g_i=v_i^\top G$. Projecting the last equality gives
$T_{p_i}g_i=v_i^\top K G$. Thus for **every** symmetric form,
$$
 \sum_i Q(g_i,T_{p_i}g_i)
 =\sum_{i,k}(v_i^\top K v_k)\,Q(g_i,g_k)=0 .
$$
This contradicts strict positivity. All the inputs and outputs
are constant on the two gaps between consecutive eigenvalues and
zero elsewhere, up to null sets. The argument works also on any
larger interval by extension by zero.

## 3. Interpretation on the actual normalized flux

Consider the probability simplex on the three ordered levels
$p_i$ and the map $F(\pi)_i=p_i\pi_i/\sum p_k\pi_k$.
For a zero-sum tangent $d$, let $G_d(z)=\sum_{p_i\le z}d_i$.
This identifies the tangent space with the two-gap space above.
Writing $n=\sum p_i\pi_i$ and $T_{F(\pi)}$ for the probability
average of the three operators, direct differentiation gives
$$
 G_{DF(\pi)d}=n^{-1} T_{F(\pi)}G_d .
$$
Indeed the truncated first moment is $zG_d-\int_A^z G_d$ and
$\sum p_i d_i=-\int_A^B G_d$. If the flux derivative were
uniformly coercive for one fixed quadratic form on all interior
probabilities, the inequality would persist at the three vertices
by continuity. At vertex $i$ its operator is $T_{p_i}/p_i$.
Multiplying the three inequalities by $p_i$ contradicts Section 2.
The same argument excludes a uniform quadratic strong monotonicity
bound on differences by differentiation at interior points.

This finite-dimensional obstruction also applies to the unrestricted
instantaneous flux test for a smooth positive multiplier taking
these values on three disjoint plateaus. Use three fixed smooth
probability densities supported inside the plateaus; their span
is invariant under multiplication by $V$ and the normalized flux
reduces to the simplex calculation. One can choose $V$ constant
outside a compact factor interval by smooth interpolation.
This is an algebraic test on possible profiles. It does not
construct two solutions, or show that these profiles occur at
the same time and price in the stochastic equation.

## 4. Consequences for the proof strategy

The lower range obtained by the earlier metrics remains valid.
The exact best common-quadratic contrast is not determined here.
The strict continuation at smooth finite-rank boundary metrics
cannot yield all contrasts while maintaining common coercivity.
A proof at arbitrary contrast must avoid this particular uniform
test, for example by exploiting restrictions on the evolving
profiles or a genuinely law-dependent energy. No conclusion
against uniqueness under (H), (L), (C) follows. This is an
integer-checked analytic certificate, not a Lean verification.

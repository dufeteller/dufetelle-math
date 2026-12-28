# Removing the dispersion threshold by two representations of the mixed flux

[Reference transfer](REFERENCE_TRANSFER.md) replaces the pair score hypothesis by tests on the reference alone.

## Conditional theorem

In [ordinary entropy comparison](ORTHOGONAL_PRICE.md) delete the
first bullet (the smallness of conditional dispersion). Keep **all**
other assumptions, in particular the weighted reference score bound
$K^2\le A(t)(1+|x-x_0|^2/t)$, the initial trace assumptions and
positive-strip regularity. Then the original path laws still agree.

This permits arbitrary finite contrast in the uniformly positive
bounded spatially Lipschitz $V(t,x,y)$ and any strict correlation
bound $\kappa<1$ independently of that contrast. Constants can
depend on both. The score hypothesis can still require concentration
near the starting price atom. In particular removing a numerical
threshold does not prove that the score hypothesis is automatic.

## Two integrations by parts for the same term

Use the notation of the linked proof. Define
$$
 B=\frac{\langle(V-m)U\rangle}{m},\quad
 L=U-B,\quad
 D^2=\langle A_p L^2+dZ^2\rangle .
$$
Here $B$ is scalar in each price section. The centered derivative
calculation there gives
$\delta_x=(n/m)B+O(KH)$, with $\delta=1-n/m$.
Use $\gamma=1-\sqrt{n/m}$ and $G=\gamma c_r r$.
The mixed mismatch in $2E'$ is $-2\iint G f_{xy}$.
It equals both $2\iint G_x f_y$ and $2\iint G_y f_x$.
Take twice the first identity minus the second. This equality is
**integrated over price and factor**, not pointwise in price.
It follows directly by integrating smooth compactly supported tests,
then removing cutoffs using the positive-strip polynomial bounds.
In particular no derivative of order two of the coefficients occurs.

The resulting integrand after dividing by $p$ is
$$
 4 c_r\gamma_x Z
 +4\gamma((c_r)_x+c_r F_x)Z
 -2\gamma((c_r)_y+c_r F_y)U .
$$
Since $2\sqrt{n/m}\,\gamma_x=\delta_x$ and
$c_p=\sqrt{n/m}\,c_r$, the first coefficient is
$4 c_r\gamma_x=2 c_p B+O(KH)$. This identity does not divide
by $\rho$. The two remaining terms have conditional integral
bounded in absolute value by
$CKH\langle U^2+Z^2\rangle^{1/2}$ using
$|\gamma|\le C\sigma H$, $|n_x|\le C(1+\|F_x\|_*)$ and spatial
Lipschitz continuity. The price mismatch gives $A_p BU$ with
the same integrated error bound, as in the original proof.

## The marginal constraint controls the leftover scalar

After this replacement the principal production divided by $q$ is
$$
\begin{aligned}
 &\langle -A_p U^2-2c_p UZ-d Z^2+A_p BU+2c_p BZ\rangle\\
 &\quad=-\langle A_p L^2+2c_p LZ+dZ^2\rangle
         -aB\langle U\rangle .
\end{aligned}
$$
Indeed $\langle A_p L\rangle=a\langle U\rangle$ by definition
of $B$. The quadratic part is at most $-(1-\kappa)D^2$.
The two facts below control the last term without any smallness.

* Since $\langle V-m\rangle=0$, one has
  $mB=\langle(V-m)L\rangle$, hence $|B|\le C\sigma D$.
  Thus $\langle U^2+Z^2\rangle^{1/2}\le CD$ by boundedness
  of $\sigma$.
* Differentiating the common price marginal gives
  $\langle U\rangle=-\int(P-R)F_x\,dy$.
  Its magnitude is at most $\sqrt2 H\|F_x\|_*$.

Their product costs at most $CKHD$. Consequently
$$
 2E'\le -\tfrac12(1-\kappa)\int qD^2dx+C_\kappa\int qK^2H^2dx .
$$
Osgood and the [joint trace](MIXED_TRACE.md) yield equality of
one-time laws. On every positive strip the resulting common mean
is locally Lipschitz in price by assumption. Fixed-coefficient
uniqueness there followed by continuity at zero identifies the
trajectory laws, exactly as in the linked comparison proof.

## Scope of verification

The Lean lemmas cover scalar algebra of the signed combination,
normalization, quadratic form and absorption. The entropy chain rule,
trace and estimates on the weak laws remain analytical arguments.
In particular this does not establish the theorem under (H), (L),
(C) alone.

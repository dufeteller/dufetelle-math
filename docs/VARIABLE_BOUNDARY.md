# Variable inward ratio and noise down to zero

[Time-dependent factor coordinates](TIME_FACTOR_CHART.md) allow arbitrary slope contrast for a class of monotone multipliers.

## Statement

In [the nonlinear factor comparison](NONLINEAR_FACTOR.md) replace
the constant boundary coefficients by
$$
 d=y g(t,y),\quad 2b=\alpha(t,y)-2\theta(t)y+f(t,x,y),
 \quad \rho=\rho(t,x,y).
$$
Keep all other assumptions including the pairwise test, target (H),
point price, unconditional moments, profile size restriction, bounds on
$f$, positive lower bound on $g$ and uniform correlation gap. Suppose
$g,\alpha,\rho$ and their weak derivatives in $r=\log y$ are bounded.
For some $\nu_*>1$ assume $\alpha/g\ge\nu_*$ for all sufficiently
small levels, uniformly a.e., and with $D=\partial_r$ suppose
$$
 \omega(R)=\operatorname{ess\,sup}_{r<R,t,x}
 (|Dg|+|D\alpha|+|D\rho|)\longrightarrow0\quad(R\to-\infty).
$$
Then the path laws agree for sufficiently small profile size.
No boundary limits are needed. For example take
$u=\log(1+\log(1+1/y))$, $g=2+\sin u$,
$\alpha=g(2+\cos(u)/2)$ and $\rho=\sin u/2$.
Here $|Du|=1/((1+y)(1+\log(1+1/y)))\to0$.
This illustrates the coefficient hypotheses only.

## First energy

Use the notation of [the cutoff argument](CUTOFF_EULER.md).
In log coordinates the main factor operator after extracting $y^{-1}$
is $D(gD)-\alpha D$. The unweighted test gives the derivative
reserve with coefficient $g$ and a potential $(D\alpha)/2$ on the
right. In the lower conjugation by $y/B$ the operator becomes
$$
 D(gD)+(2g-\alpha)D+g-\alpha+Dg .
$$
Integrating the first derivative term against $Z_1$ leaves the
potential $g-\alpha+(D\alpha)/2$. The extra derivatives of the
test coefficient $1-W^{-1}$ cost arbitrarily small derivative
fractions plus $C E_1$ as before. Thus the original inward reserve
holds on $y<d_0$ for fixed sufficiently small $d_0<\inf B/2$.
On its complement the log mass costs $C_{d_0}E_1$. The unweighted
$V_1$ potential below $d_0$ can be absorbed by the weighted mass
using the reverse price identity at each level, since
$W^{-1}\le d_0^2/(\inf B)^2$ there. It follows that one can retain
a fixed multiple of the old $M$ up to $C_{d_0} E_1$.

Write $h=\rho\sqrt g$. The first mixed derivative now has an extra
term bounded by a constant times
$\sqrt{\mathcal Q}\| (Dh)T_0\|_2$ with the notation of the
[profile proof](CRITICAL_PROFILE.md). Below $R$ this costs
$C\omega(R)\sqrt{\mathcal Q}\sqrt{M+E_1}$ and above it costs
$C_R\sqrt{\mathcal Q E_1}$. These are admissible by Young.
The first derivative reserve uses $g(t,y)$ and contraction in
price still holds at every physical level.

## Exact transformed operator

Set $A_c=(D+c)^{-1}$ with past kernel, $T=I-p A_p$,
$p>1$, $G=TU$, $C=(p-1)g+\alpha$. Then
$$
 y T\{y^{-1}[D(gD)-\alpha D]U\}
 = D(g DG)-\alpha DG +p(Dg-g)G
       +p A_{p-1}((C-DC)G).
$$
Indeed $DU=(D+p)G$, $yTy^{-1}=I-pA_{p-1}$, and
$A_{p-1}(C(D+p)G)=CG+A_{p-1}((C-DC)G)$.
Only first derivatives of coefficients are involved. Conjugate
by $y^k$ with $k=1$ for the cutoff and $k>1$ at restart.
The scalar price weight commutes here. For $Z=y^{-k}G$ (including
that scalar weight when appropriate) the resulting operator is
$$
 D(g DZ)+(2kg-\alpha)DZ+
 [k(kg-\alpha)-pg+(p+k)Dg]Z+
 p A_c((C-DC)Z),\quad c=p-1+k .
$$
Integrating the drift leaves local potential
$k(kg-\alpha)-pg+pDg+(D\alpha)/2$, apart from derivatives
of the squared cutoff $L$ on its transition strip.

## Variable convolution bound

Use $L=1$ at restart. In the cutoff case $L$ is nonincreasing,
supported below $R$ for $R$ sufficiently negative. In that region
$C>0$. For a nonnegative Lipschitz coefficient $C$ and log input
$Z$ the bound $2ab\le a^2+b^2$ gives
$$
 \int L Z A_c(C Z)
 \le \frac12\int L Z^2[A_c C+C/c].
$$
Indeed the term with squared input at the earlier level uses
$L(r+s)\le L(r)$ for $s\ge0$. At restart use $|C|$ if needed.
Below $R$, $A_c|C|\le C/c+C_p\omega(R)/c^2$ by the past kernel.
Also $A_c|DC|\le C_p\omega(R)/c$ there. Above $R$ the bounded
coefficients of $Z^2$ cost $C_R$ times physical energy. Consequently
up to a log mass error $O_p(\omega(R))$ below $R$, the total
potential is at most
$$
 k(kg-\alpha)-pg+pC/c
 =-(\alpha-kg)(k-p/c).
$$
At $k=1$ this vanishes. The error costs
$C_p\omega(R)(M+E_1)$ by the first log bound and conjugation.
At restart choose $1<k$ as in the Euler proof with $2k<1+\nu_*$
and $2k<1+p_0$. Since $k-p/c\ge k-1$, this supplies at least
$g(k-1)(\nu_*-k)$ below $R$ before the error. One may use that
reserve everywhere at a cost $C_R$ times physical energy.
The strict gaps absorb the error. The log potential is a bounded
operator before gradients are estimated, as in the constant case.

## Exact mixed identity

For $H=TF$ the useful cancellation is
$$
 T(h DF)=h DH+p A_p((Dh)H).
$$
It follows from $DF=(D+p)H$ by a single integration by parts.
This avoids any inverse of $T$ at shift zero. In the cutoff case
the second term in the $L$ norm costs at most
$C\omega(R)\|\sqrt L H\|_2$ by past support. Differentiating $h$
in the principal test has the same small coefficient. Including
the price factors, both errors together cost at most
$C\omega(R) X\sqrt{M+E_1}$. The reference mixed correction uses
$T(h\mu)=D A_p(h\mu)$ and the same small left mass as before.
Profile error estimates are unchanged, since $h b_*$ for the
profile perturbation has small sup and small log derivative in
$L^2$ by boundedness of $Dh$ and smallness of $\|b_*\|_2$.

At restart conjugate by $y^{-(k-1)}$. The past kernel rate becomes
$p+k-1$. Below $R$ the same small coefficient works against the
restart log mass. Above $R$ the output log norm is bounded by the
full input norm times a constant, but the adjoint test on that
region costs $C_R$ times the square root of physical energy.
Finally the cross term in the squared derivative test is
$(k-1)\int(Dg) Z_*^2$. Split at $R$ in the same way. The mixed
principal norm therefore fits the factor reserve by
$(k-1)^2<(k-1)(\nu_*-k)$ and the strict correlation gap.

Choose the combination coefficient of the two nonlinear energies
using the fixed gaps. Then take the left cutoff sufficiently far
out and the profile perturbation sufficiently small. The extra
errors above are absorbed. The additional first-order terms are
bounded on the same localized test spaces, so the trace and exhaustion
steps of the cutoff and restart proofs apply. This identifies the
one-time laws followed by the path law. The argument still requires
the comparison and profile hypotheses beyond HLC. Only the scalar
algebra is formalized here.

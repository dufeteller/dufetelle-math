# Global continuation by an approximate conditional symmetrizer

Use the coefficient and joint point assumptions of
[one-sided entrance](ONE_SIDED_TUBE_ENTRANCE.md). Retain the
one-sided tube only near zero. On every closed positive strip up
to $T$ impose the following alternative to score or small dispersion
bounds. Write $\pi=\pi_2$ for the reference conditional factor law.
For a sufficiently small fixed $\epsilon>0$ there is a positive
probability density $r(t,x,y)$ in $y$ such that almost everywhere
$$
 \int (\pi-r)^2/r\,dy\le\epsilon^2 .
$$
With $w=1/r$ assume $w$ locally Lipschitz,
$$
 c\le w\le C(1+|x|+|y|)^N,\quad
 |\partial_t\log w|\le C(1+x^2),\quad
 |\nabla_{x,y}\log w|\le C(1+|x|).
$$
For the strip regularization below assume also that translations
by distance at most one in $(x,y)$ multiply $w$ by at most a strip
constant. Constants may depend on the strip. Smallness of $\epsilon$
depends only on coefficient bounds and the correlation gap.
Then the nonlinear path laws agree on the whole interval.

## 1. Why an approximation can suffice

A sufficient example is a bounded Lipschitz moving center $m$ (also
allow linear growth with bounded time and space derivatives), with
profiles $f(t,x,z)=\pi(t,x,z+m(t,x))$ such that
$(1+z^2)^2 f$ is bounded and uniformly continuous in all variables
on each strip. Smooth the translated profiles in time, price and
factor with a nonnegative compact probability kernel, extending in
time by constant endpoint values. Call the result $f_\delta$.
It preserves mass and converges uniformly with weight $(1+z^2)^2$
by uniform continuity and the uniform small-translation ratio of
the weight. Add a floor by taking
$(1-\eta)f_\delta+\eta g$ with $g$ proportional to $(1+z^2)^{-2}$,
then translate back. The weighted squared error divided by the new
density is at most $C(\|f-f_\delta\|_{\infty,weight}^2/\eta+\eta)$.
Choose $\eta$ first and then $\delta$. Derivatives of the smoothed
profile are bounded by constants times $g$ by kernel differentiation.
This verifies the assumptions even without differentiating $\pi$.
The width of this profile need not be small.

## 2. Strip regularity and bounded price cutoffs

Use the right tail $P$, difference $d=p_1-p_2$, and fluxes $Z,C_0$
of [dissipative entrance](DISSIPATIVE_TUBE_ENTRANCE.md).
First the strip density recovery of the one-sided note applies
with weight one: $\int\pi^2\le c^{-1}(1+\epsilon^2)$ and the
scalar price density is square integrable. Thus $d,P_y$ and the
fluxes are unweighted square integrable. The factor fourth-moment
density bound and outward-tail argument in that note give on any
positive strip, for every fixed polynomial weight $W$,
$$
 \int W(x,y) P(t,x,y)^2dy\le C_W e^{-c_W |x|^2}
$$
for nonnegative $W$ of polynomial growth, using bounded SDE moments.
For rigor on bounded price regions apply the same mollified density
recovery with weight $w$ times a smooth price cutoff squared.
The reference term is integrable since $\int w\pi^2\le1+\epsilon^2$.
For fixed cutoff the commutator bound follows from the translation
assumption; cutoff derivatives cost only a constant times
$\int wP^2$ on the enlarged support by Young. This supplies local
in price weighted square integrability of $d,P_y$. In passing
to the identity use a slightly larger cutoff for strong convergence.
The argument below uses cutoffs $\chi_R(x)=\chi(x/R)$ equal to one
on $[-R,R]$, vanishing outside $[-2R,2R]$, $R\ge1$, with
$0\le\chi\le1$. Terms with $(\chi_R^2)'$ cost an arbitrarily small
fraction of the cutoff dissipation and $C\int wP^2|\chi_R'|^2$.

## 3. Centering with a freely chosen probability density

At fixed price and time put $a_1=a/n_1$, $v=a_1 V$,
$J=\int Vd$, $n_r=\int Vr$ and $D=d-rJ/n_r$.
Since $\int d=0$ and $\int VD=0$,
$$
 \|d\|_w\le 2\|D\|_w,\qquad
 |J|\le \|V\|_\infty\|d\|_w,
$$
where these norms integrate in $y$ only. Indeed $J/n_r=-\int D$.
The exact diffusion flux is $Z=v(d-\pi J/n_2)$, so
$$
 \int w d Z\ge\int w v D^2-C\epsilon\|d\|_w^2 .
$$
This uses $\|\pi-r\|_w\le\epsilon$, $|n_2-n_r|\le C\epsilon$
and the vanishing cross term $\int VD=0$.
The exact mixed flux is
$$
 C_0=\rho s\sqrt v\left(d-\frac{\pi J}{\sqrt{n_2}
                 (\sqrt{n_1}+\sqrt{n_2})}\right).
$$
Replace the parenthesis by $D+rJ k$ up to weighted norm error
$C\epsilon\|d\|_w$, where
$k=1/n_r-1/(\sqrt{n_2}(\sqrt{n_1}+\sqrt{n_2}))$ is bounded.
The $D$ term pairs with $P_y$ at cost at most the correlation
fraction of $\int w(vD^2+s^2P_y^2)$. In the other term $wr=1$.
It suffices to estimate $J\int s\sqrt V P_y$.
The factor function $s\sqrt V$ is uniformly bounded Hölder in $y$.
Approximate it uniformly within $\delta$ by convolution in $y$,
with derivative bounded by $C_\delta$. Since $\int 1/w=1$,
integration by parts gives
$$
 |J\int s\sqrt V P_y|
 \le C\|d\|_w(\delta\|P_y\|_w+C_\delta\|P\|_w).
$$
This is valid by cutoff since $P,P_y$ are integrable in the factor.
Choose $\delta,\epsilon$ small compared with the fixed gap. Young
then leaves a strictly positive multiple of
$\|d\|_w^2+\|P_y\|_w^2$ up to $C\|P\|_w^2$.

## 4. Closing on the full price line

Both flux norms are at most $C\|d\|_w$. The right-tail energy
identity with cutoff and the log derivative bounds now yield
$$
 E_R'+c\iint\chi_R^2 w(d^2+P_y^2)
 \le C\iint [\chi_R^2(1+x^2)+|\chi_R'|^2]wP^2,
 \quad E_R=\iint\chi_R^2 wP^2 .
$$
Starting from matching state laws at a positive date the initial
tail vanishes in the strip trace by testing against compact functions.
Integrate and let $R\to\infty$ by the Gaussian price tail estimate
of Section 2. With $E=\iint wP^2$, splitting at $|x|=M$ bounds
$\iint(1+x^2)wP^2$ by $(1+M^2)E+C e^{-c'M^2}$.
Take $M^2=1+(1/c')\log^+(1/E)$ and use the integral Osgood
inequality from zero. Thus the joint laws agree throughout the
strip by weak continuity. Starting inside the one-sided entrance
interval gives equality through $T$.

For path laws use the fixed-mean cylinder restart of the entrance
note. With fixed means the fluxes are just $vd,\rho s\sqrt v d$,
so the unweighted strip identity suffices with the same correlation
gap and no conditional centering. The weighted state measures are
dominated by the originals and their factor marginals agree by
autonomy. This proves equality on continuous path space.

The new condition is a uniform approximation requirement in price
on positive strips. It and the initial tube have not been derived
from (H), (L), (C). The argument assumes bounded contrast and
uniform ellipticity and has not been checked in Lean.

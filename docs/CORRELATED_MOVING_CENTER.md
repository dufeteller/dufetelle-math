# Moving centers and correlated noise in negative Sobolev comparison

## Result and scope

Take the bounded real-factor setting of
[two negative energies](TWO_NEGATIVE_ENERGIES.md), with (H),
a deterministic joint start, unit factor diffusion, bounded Borel
factor drift and $v_-\le V\le v_+$ with $v_->0$.
Allow instantaneous correlation $\rho(t,x,y)$ with
$|\rho|\le\kappa<1$. Require $V,\rho$ uniformly Lipschitz in $y$.
Let $c(t,x)$ be a deterministic center with $c(0,x_0)=y_0$,
of class $C^{1,2}$ with bounded $c_t,c_x,c_{xx}$. Put
$z=y-c(t,x)$, $h=(1+z^2)^{-1}$. On an initial interval assume
only the following reference section bounds:
$$
 \operatorname{ess\,sup}_x\|R(t,x,\cdot)\|_2\le C t^{-1/4},
 \qquad \operatorname{ess\,sup}_x\|zR(t,x,\cdot)\|_2=o(1).
 \tag{1}
$$
Then every calibrated weak competitor agrees with the reference
at each date on a common initial interval, for arbitrary finite
contrast and any strict uniform correlation gap. No competitor
density hypothesis or positive-strip derivative assumption on
$R$ is needed for this local conclusion.

For the whole horizon assume also that $R/h$ and its first time
and first and second spatial derivatives are bounded and continuous
on each closed positive strip. One sufficient extra condition is
$$
 \kappa^2\left[1+\frac{D}{(1+\sqrt D)^2}
                  \frac{(D-1)^2}{4D}\right]<1,
 \qquad D=v_+/v_- . \tag{2}
$$
Then equality holds at every date. On either horizon uniqueness
in law of the fixed reference dynamics from the given start
suffices for equality of path laws.

## 1. Mixed second derivatives

Use $d=p-r$, $m=P(V)$, $n=R(V)$ and $A=aV/m$, $A_r=aV/n$.
Write the two flux differences as
$$
 L=A d+H,\quad H=(A-A_r)r,\qquad
 J=\rho\sqrt A\,d+H_c,\quad H_c=\rho(\sqrt A-\sqrt{A_r})r .
$$
The equation for $2d_t$ gains $2\partial_{xy}J$.
For a scalar or vector unknown $v$ and fluxes $U,W$ in the
price and mixed slots let $G=(1-K\partial_{xx}-\partial_{yy})^{-1}$.
Plancherel gives
$$
 K^2\|\partial_{xx}Gv\|_2^2+
 2K\|\partial_{xy}Gv\|_2^2\le\|v\|_2^2 .
$$
Consequently the principal error in the negative energy identity
is bounded by
$$
 \|v\|_2\left(\|U-Kv\|_2^2/K^2+2\|W\|_2^2/K\right)^{1/2}.
$$
A strict contraction follows for sufficiently large fixed $K$
whenever $\|U\|\le M\|v\|$ and
$\langle U,v\rangle-\|W\|^2\ge c_0\|v\|^2$ with $c_0>0$.
Indeed the squared factor is at most
$(1-2c_0/K+M^2/K^2)\|v\|^2$. For the diagonal multiplications
$U=Av$, $W=\rho\sqrt A\,v$ the gap is at least
$(1-\kappa^2)\inf A$. Additive flux errors cost a constant
times their squared norms by Young's inequality.

## 2. Integrability and the moving center

Under either law $E[z^2]\le Ct$ by bounded characteristics of
both coordinates and the center bounds. Subtract $V(t,x,c(t,x))$
in the conditional mean difference. Thus (2) of two negative
energies holds for both $H$ and $H_c$, since the square root
is Lipschitz on the range of $A$. Convolve in $y$ alone as
there. Both principal multipliers are uniformly Lipschitz in $y$
and their commutator norms are bounded by
$C\sqrt\epsilon\|q_t\|_2$. Section 1 above absorbs the diagonal
terms. The factor drift interpolation and the unsmoothed second
estimate are unchanged, yielding
$$
 E(d(s))+\int_0^s\|d\|_2^2\,dt\le Cs,
 \qquad E(f)=\langle f,Gf\rangle .
$$

For any smooth multiplier $Z$, multiplying the equation by $Z$
gives fluxes $ZL,ZJ$ for $Zd$. The additional terms are
$$
\begin{aligned}
 &2Z_t d-2\partial_x(Z_x L)+Z_{xx}L-Z_x L\\
 &-2\partial_x(Z_yJ)-2\partial_y(Z_xJ)+2Z_{xy}J\\
 &-2\partial_y(Z_y d)+Z_{yy}d+2Z_y b d .
\end{aligned}
$$
Take $Z=z\chi(z/N)$ as in the two-energy proof. All derivatives
displayed are uniformly bounded. Thus these extra terms cost at
most a constant times $\|d\|^2+\|H\|^2+\|H_c\|^2$ besides the
energy of $Zd$. The additional principal forcing costs are bounded
by $C(\|zH\|^2+\|zH_c\|^2)$. Integrate, use Fatou and then
the exact equation for $z$ to get
$$
 E(zd(s))+\int_0^s\|zd\|_2^2\,dt\le Cs .
$$
These arguments require only (1) on the initial interval.
With the strip assumption they also give square integrability
of $d,zd$ up to the final horizon.

## 3. Initial closure without a contrast threshold

For a.e. price section set $l=\int Vd\,dy$ and
$\theta=\sqrt m/(\sqrt m+\sqrt n)$. The exact fluxes are
$$
 L=A(d-Rl/n),\qquad J=\rho\sqrt A(d-\theta Rl/n).
$$
Take $1/4<\alpha<1/2$, $v=(d,t^{-\alpha}zd)$ and form $U,W$
by the same multiplication of $L,J$. Centering $V$ at $c(t,x)$
in $l$ and translating the factor integral give exactly the estimate
of section 3 of two negative energies. In particular
$$
 \|U-Av\|+\|W-\rho\sqrt A v\|
 \le C(t^{\alpha-1/4}+\operatorname{ess\,sup}_x\|zR\|_2)\|v\|.
$$
Thus the strict gap of section 1 persists near zero.
For $Z=z$ all extra terms in section 2 after multiplication by
$t^{-\alpha}$ pair against the resolvent at cost at most
$Ct^{-\alpha}\|v\|\sqrt{\mathcal E}$, since $\|L\|+\|J\|
\le C\|v\|$ and $\mathcal E$ is the summed energy.
The derivative of the time multiplier contributes a nonpositive
term. As before $\mathcal E(s)=O(s^{1-2\alpha})$ and
$\mathcal E'\le C(1+t^{-2\alpha})\mathcal E$. This gives
the claimed local equality.

## 4. Global continuation with a sufficient gap

On the remaining strip use $s=R+\delta h$, $v=d/\sqrt s$,
$U=L/\sqrt s$, $W=J/\sqrt s$ and $f=d/s$. Relative derivatives
of the multiplier are bounded for fixed $\delta>0$.
The product rule in section 2 therefore costs only lower order
terms. All estimates below are in one price section. Put
$n_s=\int Vs$, $Q=\int Vs f^2-l^2/n_s$, so
$Q\ge v_-\int sf^2$ since $\int sf=0$.
Replacing $R/n$ by $s/n_s$ in both weighted fluxes costs
$O(\sqrt\delta)\|v\|$ in norm by
$\int h^2/s\le\pi/\delta$ and $|l|\le C\|v\|$.
For the replaced fluxes one has exactly
$$
 (m/a)\langle U,v\rangle=Q,\qquad
 (m/a)\|W\|^2\le\kappa^2[Q+(1-\theta)^2 l^2/n_s].
$$
Under probability $s/\int s$, Cauchy-Schwarz applied to
$f-l/n_s$ and $1/V$ in the $V$-weighted inner product gives
$l^2/n_s\le Q(E_s[V]E_s[1/V]-1)$ by projecting $1/V$
off constants. Indeed $\int Vs(f-l/n_s)=0$ and
$\int s(f-l/n_s)=-(l/n_s)\int s$.
The product of the two means is at most $(D+1)^2/(4D)$
by averaging $V+v_-v_+/V\le v_-+v_+$ and using AM–GM.
Finally $1-\theta\le\sqrt D/(1+\sqrt D)$.
Thus (2) leaves a strict gap for sufficiently small fixed $\delta$.
The fluxes are bounded operators by the same estimates.
Section 1 and the strip energy argument now prove equality.
Continuity and the fixed-law argument apply as before.

For a concrete check, with $V=1$, $a=1$, $b=0$ and constant
correlation, $R$ is Gaussian centered at
$y_0+\rho(x-x_0+t/2)$ with variance $(1-\rho^2)t$.
The moving bounds hold, whereas the fixed-center weighted norm
has infinite price supremum for nonzero correlation. This verifies
the relevance of the center but does not establish (1) for
general nonlinear data. The proof is analytical without Lean
verification and does not settle the six families under (H), (L), (C).

[Common projection of both fluxes](COMMON_MIXED_PROJECTION.md) removes condition (2) globally and weakens the strip regularity assumption.

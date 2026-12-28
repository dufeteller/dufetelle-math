# Global comparison at arbitrary bounded contrast and strict correlation

## Theorem

Use the model and initial assumption (1) of
[moving centers](CORRELATED_MOVING_CENTER.md). Delete condition
(2) there entirely. In particular $|\rho|\le\kappa<1$ and
$0<v_-\le V\le v_+$ are independent bounds. Keep (H), a common
point start, unit factor diffusion, bounded Borel factor drift
and uniform Lipschitz bounds in the factor for $V,\rho$.

The former positive-strip differentiability assumption can be
replaced as follows. In coordinates $z=y-c(t,x)$ let
$h_0(z)=(1+z^2)^{-1}$ and $R_c(t,x,z)=R(t,x,z+c(t,x))$.
On each closed positive time strip require uniform approximation
of $R_c$ in
$$
 L^\infty_{t,x} L^2_z(h_0^{-1}dz)
 \tag{1}
$$
by nonnegative smooth functions $S_c$ with $S_c/h_0$ and its
derivatives through first time and second spatial order bounded.
No bounds uniform in approximation accuracy are needed.
The original strip regularity suffices by mollifying the bounded
uniformly continuous ratio in moving coordinates.

Then all calibrated weak competitors have identical one-time joint
laws on the whole horizon. Fixed-reference uniqueness in law from
the given start implies equality of trajectory laws. No regularity
of a competing conditional density is assumed.

## A sufficient continuity test

It suffices that $(t,x)\mapsto R_c(t,x,\cdot)$ is bounded and
uniformly continuous in $L^2(h_0^{-1})$ and its range has compact
closure in that space on each strip. Indeed extend by clamping
time to the strip and convolve in $(t,x)$ with a positive mollifier.
In $z$ first cut off outside a large compact set and then convolve
with a positive smooth kernel of small support. The cutoff errors
tend uniformly to zero by compactness, as do the translation errors
because translations by at most one are uniformly bounded on the
weighted space and strongly continuous. These estimates persist
under averaging in $(t,x)$. The resulting compact factor support
and Cauchy-Schwarz for derivatives of the kernels give the required
bounds. A bounded uniformly continuous ratio $R_c/h_0$ also gives
the approximation directly by mollifying that ratio and multiplying
back by $h_0$.

## 1. Input from the atom

Sections 1 to 3 of moving centers already prove initial equality
without any contrast restriction. Their integrability argument
extends to the remaining strip using only boundedness in (1),
which implies uniform bounds on $\|R\|_2$ and $\|zR\|_2$ there.
In particular $d=p-r$ and $zd$ belong to space-time $L^2$.
Fix a strip starting at a positive date of equality and ending
at the desired horizon. Use the notation of that proof, in
particular $l=\int Vd\,dy$ and $\theta=\sqrt m/(\sqrt m+\sqrt n)$.

## 2. A common projection in both fluxes

For small $\delta>0$ take an approximant with error at most
$\delta$ in (1), put $S(t,x,y)=S_c(t,x,z)$,
$h=h_0(z)$, $s=S+\delta h$, $n_s=\int Vs\,dy$.
Then $s\ge\delta h$, $s\le C_\delta h$,
$\int s=1+O(\delta)$, $n_s=n+O(\delta)$ and
$$
 \|(R-s)/\sqrt s\|_2\le
 \delta^{-1/2}\|(R-s)/\sqrt h\|_2\le C\sqrt\delta .
$$
Here and in this section norms are in the factor at fixed price.
Write $v=d/\sqrt s$, $f=d/s$. Then $|l|\le C\|v\|_2$
and $\int sf=0$. Define the projected fluxes
$$
 L_0=A(d-sl/n_s),\qquad
 J_0=\rho\sqrt A(d-sl/n_s).
$$
The true fluxes are $L=A(d-Rl/n)$ and
$J=\rho\sqrt A(d-\theta Rl/n)$. Hence
$$
 L=L_0+E_1,\qquad J=J_0+E_2+J_1,\qquad
 J_1=(1-\theta)(l/n_s)\rho\sqrt A\,s ,
$$
where $\|E_i/\sqrt s\|_2\le C\sqrt\delta\|v\|_2$.
Indeed $E_1=A l(s/n_s-R/n)$ and
$E_2=\theta\rho\sqrt A\, l(s/n_s-R/n)$.

The essential point is that $J_1$ costs only **one** spatial
derivative in the equation. In distributions
$$
 2\partial_{xy}J_1=2\partial_x[(1-\theta)(l/n_s)
                                  \partial_y(\rho\sqrt A\,s)] .
$$
All three scalars $\theta,l,n_s$ are independent of $y$.
The factor Lipschitz bounds and $|s_y|\le C_\delta s$ give
$\|(\partial_y J_1)/\sqrt s\|_2\le C_\delta\|v\|_2$.
No price derivative of the competitor mean is taken. In the
equation multiplied by $w=s^{-1/2}$ the term becomes
$2\partial_x(w\partial_y J_1)-2w_x\partial_y J_1$.
Both coefficients inside and outside the divergence have the same
bound since $w_x/w$ is bounded. Constants here may depend on the
chosen approximation, unlike the principal gap.

## 3. Strict gap and continuation

For $U_0=L_0/\sqrt s$, $W_0=J_0/\sqrt s$, set
$Q=\int Vs(f-l/n_s)^2$. Directly,
$$
 \langle U_0,v\rangle=(a/m)Q,\qquad
 \|W_0\|_2^2\le\kappa^2(a/m)Q,\qquad
 Q\ge v_-\|v\|_2^2 .
$$
The last inequality follows by minimizing over constants in
$\int s(f-b)^2$ and using $\int sf=0$.
Both operators have norm bounded independently of $\delta$.
Therefore the actual principal pair
$U=U_0+E_1/\sqrt s$, $W=W_0+E_2/\sqrt s$ satisfies
$$
 \langle U,v\rangle-\|W\|_2^2
 \ge [(1-\kappa^2)a_{\min}v_-/v_+-C\sqrt\delta]\|v\|_2^2 .
$$
Choose $\delta$ once so that the bracket is positive.
Integrate in price and use the mixed resolvent estimate of
moving centers. All derivatives of the weight entering the
product rule are bounded relative to the weight on the strip
for this fixed approximation. All first and zeroth order terms,
including the term of section 2, cost at most
$C_\delta\|v\|_2\sqrt{E(v)}$ in the energy estimate. Young's
inequality and the strict gap give $E'\le C'_\delta E$.
Since the strip starts at equality, the energy vanishes throughout.
Weak continuity gives equality at every date. The occupation
argument in [negative Sobolev comparison](NEGATIVE_SOBOLEV_COMPARISON.md)
then gives the stated path conclusion.

## 4. Autonomous factor diffusion on an interval

The result also applies after a Lamperti change of coordinate.
For a factor staying in an open interval $I$ with diffusion
$\eta(y)>0$ of class $C^1$, suppose
$\Phi(y)=\int_{y_*}^y du/\eta(u)$ maps $I$ onto the line.
Apply the theorem in coordinate $\Phi(Y)$ if
$b/\eta-\eta'/2$ is bounded and the transformed $V,\rho$ and
reference sections satisfy the stated hypotheses. Indeed Itô's
formula after localization gives unit diffusion and that drift.
The price and conditional normalization are unchanged under
the bijection. The inverse coordinate recovers both conclusions.
This includes some diffusions vanishing at a boundary, for example
$\eta(y)=y$ on the positive half-line with bounded $b/y$.
The square-root diffusion on that interval does not meet the
onto requirement. This argument does not prove (1) or initial
concentration under (H), (L), (C), and does not handle general
unbounded multipliers. It is analytical without Lean verification.

[Finite-label negative energy](FINITE_LABEL_ENERGY.md) treats several initial sites with a fourth-power integral condition on the level differences.

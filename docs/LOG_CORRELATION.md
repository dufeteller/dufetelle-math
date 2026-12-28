# A correlation bound tied to the inward drift

This is an analytical refinement of the [price feedback argument](PRICE_FEEDBACK.md).
It keeps the signed square in the price pairing when estimating the
mixed derivative. It still needs the reference assumptions.

The [second boundary energy](EULER_BOUNDARY.md) gives the threshold one for a narrower factor class with an additional competing-mean bound.

## Statement

Take that theorem for $V=Y$ with all its hypotheses except smallness
of correlation. Assume instead $|\rho|\le\kappa<1$ and uniform
Lipschitz continuity of $\rho$ in $\log y$ with finite constant.
For $d=yg$ assume, uniformly in time and price, for some $y_0,c>0$,
$$
 2b/g\ge1+\kappa^2+c \quad(0<y<y_0),\qquad
 \operatorname*{ess\,sup}_{0<y<h}(|y g_y|+|y\rho_y|)
 \longrightarrow0\quad(h\downarrow0).
$$
Then the two calibrated solutions have identical path laws.
In the CIR factor example with constant correlation this requires
$\nu=2\kappa_0\theta/\sigma^2>1+\rho^2$ in addition to the reference
and moment hypotheses. Thus $\nu\ge2$ permits any fixed $|\rho|<1$
in this comparison. The drift parameter $\kappa_0$ is unrelated to
the correlation bound $\kappa$. No reference solution with the required
properties is constructed here.

The same conclusion holds for the [profile perturbations](PROFILE_PERTURBATION.md)
when their integral size is sufficiently small depending also on the
new gaps. We detail this at the end.

## Retaining the principal square

Use $k=1+\eta/2$ with $\eta>0$ small, $W(v)=\max(v^{-2k},1)$,
$v=y/B$, $z=\log v$. At a fixed time-price section write $d_0$
for the difference of CDFs of $v$, $S=n-m$ for the second minus
first normalized mean, $G$ for the second tilted CDF. Put
$$
 f=v\sqrt W d_0,\quad
 j(z)=v^{-k}\int_0^v d_0(r)\,dr\quad(z<0),\quad
 R_0=\begin{cases}j'&z<0,\\ f&z>0.\end{cases}
$$
Thus $f=j'+k j$ below the cut. Let $l=j(0-)$, $u=S-l$ and
$$
 H(z)=e^{-kz}G(e^z)\ (z<0),\quad A=k\int_{-\infty}^0 H,\qquad
 K(z)=\begin{cases}
 H(z)-k\int_{-\infty}^z H(r)\,dr &z<0,\\
 -(1-G(e^z)) &z>0 .
 \end{cases}
$$
Define $R_*=R_0+SK/2$. Integrals and norms in this section use $dz$.
For the price pairing $P=\int w FJ_{\rm pr}\,dy$ set
$P_0=a q^2 B/m$ where $q$ is the price density. Exact integration
of the lower and upper primitives gives
$$
 P/P_0=\|R_*\|^2+k(k-1)\|j\|^2+
 (k-1/2)l^2+u^2/2+S A l-S^2\|K\|^2/4 .
$$
Indeed the lower correction before completing the square is
$\int_{z<0}(j'+kj)H=A l+\int_{z<0}j'K$ by integration from zero.
On the upper side the tail primitive contributes $u^2/2$.
All formulas with $P_0$ are used only where $q>0$.

At $k=1$ the last four terms dominate $c_1(l^2+u^2)$ uniformly
by the [signed logarithmic test](SIGNED_TAIL.md). The reference
bounds imply uniform exponential decay of $H$ to the left and of
$1-G$ to the right for $k$ close to one. Hence $A,K$ converge
uniformly in scalar and $L^2$ norm respectively as $k\downarrow1$
by the exponential bounds, preserving a fixed positive trace reserve.
In particular $\|R_*\|^2$ has coefficient exactly one. Also $K$ has
uniformly bounded variation and sup norm, with exponentially small
variation and $L^1$ norm on $z<-N$. For the variation assertion use
$\int_{v<e^{-N}}v^{-k}dG\le C e^{-(\alpha+1-k)N}$
from the reference inverse moment. The constants controlling these
tails and the trace reserve are uniform as $k\downarrow1$.

## Logarithmic form of the mixed term

Use $r=\log y$ in physical coordinates, so $\partial_r=\partial_z$
at fixed time and price. Put $Z=\sqrt w U$,
$D=I-\lambda(\partial_x+\lambda)^{-1}$ and
$$
 T=w^{-1/2}D^\dagger(\sqrt w Z)
$$
where the adjoint uses $e^x dx$. In particular $T$ uses the
**physical** coordinate $r$ when integrating in price.
Let $h=\rho\sqrt g$ and $c_k=2k-1$ below the cut, $c_k=-1$ above.
The first mixed measure in the [mixed functional formula](MOVING_CORRELATION.md)
paired with the adjoint test, without the factor two, equals
$$
 \sqrt{P_0}\int hT\,v\sqrt W\,\partial_z d_0 .
$$
Here and below derivatives of CDFs are measures. Distributionally
$$
 v\sqrt W\,\partial_z d_0
 =R_*'+c_kR_*+1_{z<0}k(k-1)j
 -k l\,\delta_0-\tfrac S2(K'+c_k K).
$$
Indeed $f=R_0+1_{z<0}k j$ and differentiation of this last summand
gives the interface mass. After integration by parts the principal
term is
$$
 \sqrt{P_0}\int R_* h(-T_r+c_kT)\,dr .
$$
The other terms include $-\sqrt{P_0}\int R_* h_r T$.
The second mixed measure is bounded by
$C\sqrt{P_0}|S|\int |T|v\sqrt W\,dP_2$ by the square-root ratio
identity. This last finite measure has uniformly vanishing mass at
the left endpoint in $z$ by the same reference moment estimates.

## The principal norm and the lower-order terms

In the rest of the proof space norms integrate $e^x dx\,dr$ unless
specified. Use $\mathcal E=\int e^x Z^2\,dx\,dy$,
$\mathcal P=\int e^x P\,dx$. The factor reserve, up to $C\mathcal E$,
can be taken as
$$
 \mathcal D_0=\int e^x g\big[Z_r^2+
       \gamma 1_{y<d_*} Z^2\big]\,dx\,dr
$$
for $d_*>0$ small and some $\gamma>\kappa^2$ independent of $k$
close enough to one. Indeed $d_*<\inf B$ and the coefficient of
$gZ^2$ there is $k(2b/g-k)$. Outside that interval $Z^2$ in $dr$
costs at most $\mathcal E/d_*$. This reserve controls the full
logarithmic $H^1$ norm up to $C\mathcal E$.

For $\lambda$ sufficiently large the map
$T_0:w_0\mapsto w^{-1/2}D^\dagger(\sqrt w w_0)$ contracts in the
norm with density $e^x g\,dx$ at each $y$. Equivalently $D$ contracts
in density $e^x w/g$ by duality. To see the latter, expand the
weighted square of $u_x+\lambda u$, integrate the mixed term in
price and use the bounded logarithmic price derivative of this density.
Thus $T=T_0 Z$ and
$$
 T_r=T_0 Z_r+T_0(\theta Z)-\theta T_0 Z,\quad
 \theta=-k1_{y<B}.
$$
The commutator vanishes identically for $y<\inf B$, and elsewhere
its squared norm costs $C\mathcal E$. The map also bounds the
$L^2(e^x dx\,dy)$ norm by a constant using the two bounds on $g$.

Choose $\kappa^2<\tau<1$ so $\kappa^2<\tau\gamma$, then choose
$k$ close enough to one. For each time,
$$
 \int e^x h^2|-T_r+c_k T|^2 dx\,dr
 \le \tau\mathcal D_0+C\mathcal E .
$$
Indeed replace $h^2$ by $\kappa^2g$ **before** expanding the square.
The cross term integrates to $(gc_k)'T^2$ in $r$, including a
nonpositive jump $-2kgT^2$ at the cut. Near zero the remaining
coefficient is at most $\kappa^2[(2k-1)^2+o(1)]g$ by the log derivative
assumption, less than $\tau\gamma g$ with room to spare. Shrink
$d_*$ if needed. Elsewhere the potential costs $C\mathcal E$.
Use contraction for $T$ and for the principal part of $T_r$, allowing
an arbitrarily small Young loss on the commutator. Integration by
parts is valid by $H^1$ approximation. Therefore the twice principal
mixed term costs at most
$2\sqrt{\mathcal P}\sqrt{\tau\mathcal D_0+C\mathcal E}$.

For detail on the remaining terms, every measure of uniformly bounded
variation mass in $z$ listed above (including the atom and the density
$|K|$) has uniformly small mass for $y<d$ as $d\downarrow0$, since
$B$ has a positive lower bound. Pairing its absolute value with $|T|$
has price $L^2(e^x dx)$ norm at most
$$
 \epsilon\sqrt{\mathcal D_0}+C_\epsilon\sqrt{\mathcal E}
$$
for arbitrary $\epsilon>0$. On $y<d$ apply the global one-dimensional
$H^1(dr)$ sup bound times the small mass. On $y\ge d$ apply
$\sup |T|^2\le2\|T\|_2\|T_r\|_2$ on the right half-line
$r\ge\log d$, where $\|T\|_2$ costs $C_d\sqrt{\mathcal E}$ after
price integration. Young's inequality proves the claim. The same
estimate for $\|h_r T\|_2$ follows directly by smallness at zero
and boundedness elsewhere. Finally the term with $k(k-1)j$ costs
at most $C\sqrt{k(k-1)}\sqrt{\mathcal P}
(\sqrt{\mathcal D_0}+C_{d_*}\sqrt{\mathcal E})$ by the exact square.
The multiplier on the dissipation term is uniform for $k$ near one.
These estimates and Cauchy-Schwarz in price make all remaining terms
absorbable with arbitrarily small relative cost by taking $k$ close
to one and then the trace errors small.

The strict margin $1-\sqrt\tau$ is shared with the factor commutators
and price-weight errors. Take $\lambda$ sufficiently large and use
arbitrarily small Young fractions in the truncated price estimates.
The logarithmic closure in the price feedback proof is unchanged.
For rigor one can first obtain integrated finite dissipation by the
coarse mixed bound there with a large finite coefficient, spending
an arbitrary small fraction of factor dissipation and a large multiple
of the already finite full price integral. Pass cutoffs exactly as
in that proof before using the sharp mixed estimate.

## Linear comparison and perturbations

At a weighted restart take the lower formula on the whole line in
$r=\log y$, with $j=y^{-k}\int_0^y F$, $R_*=j'$ and prefactor
$\sqrt{a/M}$ instead of $\sqrt{P_0}$. There is no jump, trace block
or second mixed measure. The exact price square is
$(a/M)\int [j'^2+k(k-1)j^2]dr$. The principal estimate applies
with $c_k=2k-1$ everywhere. This proves the linear comparison and
the induction for path laws.

For the perturbation $\phi=v+u$ use the same decomposition with
$m_\phi$ in $P_0$ and multiply $h$ by $\sqrt{\phi/v}$. At fixed $k$
the [dual error estimate](PROFILE_PERTURBATION.md) loses an arbitrarily
small fraction of the full price reserve as the perturbation size
tends to zero. The same holds for the linear pairing. In the first
mixed term, treat the extra multiplier minus one as an error before
integration by parts. Its sup norm is small, and its log derivative
has small $L^2(dz)$ norm. Indeed $u(v)/v$ in $z$ is the convolution
of $p(e^z)$ with $e^{-z}1_{z>0}$, so both it and its derivative are
small in $L^2$. The new derivative term is bounded by its $L^2$ norm
times $\|f\|_2\|T\|_\infty$ in each section. The remaining errors
are bounded by its sup norm times $\|f\|_2\|T\|_{H^1}$. Here
$\|f\|_2$ is controlled by the unperturbed reserve at fixed $k$.
The second mixed measure still has coefficient bounded by a constant
times $\sqrt{P_0}(|S|+\delta\|f\|_2)$ and the same tail control.
Thus the strict gap persists for sufficiently small perturbations.

LogCorrelation records the scalar identities and inequalities.
The PDE, endpoint and path-law arguments are analytical. The reference
shape and moment hypotheses remain essential inputs of this proof.

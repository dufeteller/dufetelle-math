# Localizing the Euler transform removes the extra tail condition

[The pairwise criterion](SEGMENT_COMPARISON.md) allows a different convex mixture at each section.

## Statement and distinction

Use [the split theorem](SPLIT_PRICE.md) with **no conditional inverse
moment hypothesis**. Keep the signed test, the scale $B$ bounded below
with its stated regularity and price ratios, and the unconditional
moments of both solutions. For clarity the coefficient class here is
$V=y$ up to common scaling, $d=g(t)y$, $2b=g(t)\nu(t)-2\theta(t)y$,
with the bounds there, $\nu_*>1$, $|\rho(t,x)|\le\kappa<1$.
For target (H) and common initial law with point price, the two
continuous path laws coincide.

This does not follow by deducing the tail test in
[the logarithmic proof](LOG_EULER.md). With $B=1$ take conditional
sections having mass $1/(2\sqrt j)$ at $e^{-j}$ and the remainder
at one. The signed integral is $1/4$ but the squared tail integral
beyond $N<j$ is $(j-N)/(4j)$. Even the smoothed condition (2) fails
by integrating on $[-j,-j+1]$ for $j>2N+2$. These sections illustrate
a distinction between hypotheses only.

Instead retain the first factor potential. Use the second price
reserve to pay for just the undifferentiated lower primitive derivative
in the first mixed term. The second transform can then be cut off,
so the corrections require only vanishing conditional mass.

## Uniform small mass

Use physical $r=\log y$, reference conditional log law $\mu$, and
the notation of the [critical first weight](PHYSICAL_INVERSE.md).
In particular $n$ is bounded above and away from zero. Since
$B\ge b_*>0$, the signed test implies
$$
 \epsilon_N=\operatorname{ess\,sup}_{t,x}\mu((-\infty,-N])
 \le C/\sqrt{N+\log b_*}\longrightarrow0
$$
for large $N$, by monotonicity on $[e^{-N}/B,1]$.
Only sectionwise moments, provided a.e. by the unconditional bounds,
are used to integrate by parts.

## The first factor reserve

Write $W=\max(1,B^2/y^2)$, $Z_1=\sqrt W U_\lambda$,
$V_1=U_1$, using the two price primitives of the split proof.
All space integrals below use $e^x dx\,dr$ unless otherwise specified.
Put
$$
 D=\int g\left[|(V_1)_r|^2+(1-W^{-1})|(Z_1)_r|^2\right],
 \qquad M=\int_{y<b_*/2}g Z_1^2 .
$$
Thus the old $L_1\le C(M+E_1)$ by the reverse price identity at
fixed $y$ and $dy=y\,dr$. The old derivative norm is bounded by
$C(D+M+E_1)$, and conversely $D$ is finite by the preliminary
gradient estimate of the split proof at the critical first weight.

For every small $\xi>0$ the first factor contribution is at most
$$
 -(1-\xi)D-c M+C_\xi E_1,\qquad c>0 .
$$
Indeed the unweighted $V_1$ term gives the full derivative cost by
integration of the constant log drift. Below the interface the second
test in log coordinates is $(1-W^{-1})Z_1$ against
$g[D_r^2+(2-\nu)D_r+1-\nu]Z_1$, $D_r=\partial_r$.
This follows by conjugating by $y/B$. The test vanishes at the
interface. Differentiating $1-W^{-1}$ costs a product bounded by
$2g W^{-1}|Z_1 (Z_1)_r|$ there. Its integral is bounded by
$\xi D+C_\xi E_1$ since $W^{-1/2}(Z_1)_r=(U_\lambda)_r-U_\lambda$
below the cut, the unweighted derivative of $U_\lambda$ is controlled
by that of $V_1$ at fixed level, and $W^{-1}\le C y$ below the cut.
Integrate the drift against $Z_1^2/2$ with the same vanishing test
coefficient. The resulting $W^{-1}Z_1^2$ costs $C E_1$.
The potential gives at least $3(\nu_*-1)M/4$ in dissipation.
The linear drift costs $C E_1$ by integration in physical measure.

For the split adjoint test $T_0$ of the split proof one has
$$
 \|\sqrt g (T_0)_r\|_2\le\sqrt{1+\zeta}\sqrt D+C_\zeta\sqrt{E_1},
 \qquad \|\sqrt g T_0\|_2\le C_\zeta\sqrt{M+E_1}.
$$
Indeed in differentiating
$W^{-1/2}[D_{(1)}^\dagger V_1+
 D_\lambda^\dagger((W-1)W^{-1/2}Z_1)]$
the principal terms satisfy exactly the shifted dual estimate with
$Z_1$ differentiated. For $y<b_*$ the log slope of $\sqrt W$
is identically $-1$ across price. The two weight derivatives cancel
except for $W^{-1/2}D_{(1)}^\dagger V_1$ and
$-2W^{-1/2}D_\lambda^\dagger(W^{-1/2} Z_1)$.
Both cost $C\sqrt{E_1}$ by unweighted contraction and $W^{-1}\le C y$
there. Elsewhere the old lower-order bound suffices since $y\ge b_*$.
Choose $\zeta$ so $(1+\zeta)\kappa^2<1$.

## A bounded cutoff for the second energy

Use [the Euler identities](EULER_BOUNDARY.md) with $p>1$ large,
$1-1/(p+1)>\kappa$. In the notation of the logarithmic proof
replace $L$ by a smooth nonincreasing squared cutoff equal to one
for $r\le-N$ and zero for $r\ge-N+1$, with $|L'|^2\le C L$.
Keep $Z=B TU_\lambda/y$, $H=TF$, $E_2,X^2,D_2$ as there.
We claim
$$
 E_2'+c_2(X^2+D_2)
 \le (C\epsilon_{N-1}^2+\eta)\mathcal P+C_{N,\eta} E_1
 \qquad(\eta>0).
$$
All reserve constants are independent of $N$. Indeed the potential
convolution cancels at worst by the contraction of $pA_p$ in the
nonincreasing weight. Derivatives of $L$ in the factor drift and
diffusion cost $C_N E_1$ on the transition strip, since
$\int e^x Z^2 dx\,dy\le C E_1$ by conjugated convolution.
In the mixed term the derivative of $L$ costs an arbitrarily small
fraction of $X^2$ plus $C_N E_1$ by the squared cutoff bound.
The price and mixed reference corrections in that proof now use
$\|\sqrt L A_c\mu\|_2\le\epsilon_{N-1}/\sqrt{2c}$ for $c=1,p$,
by Minkowski and past support. The derivative of $L$ in the mixed
correction costs $C_N\epsilon_{N-1}\sqrt{\mathcal P E_1}$ and is
absorbed by Young. The remaining price errors use $L^2\le1$ in the
companion norm. These estimates give the claim.

## Coupling before estimating the undifferentiated term

In the exact log mixed identity of [the correlation proof](LOG_CORRELATION.md)
at $k_1=1$, integrate the derivative of $R_*$ by parts but recombine
the undifferentiated terms as $c_k R_0$, since
$R_*-SK/2=R_0$. The derivative term costs at most
$2\kappa\sqrt{\mathcal P}(\sqrt{1+\zeta}\sqrt D+C_\zeta\sqrt{E_1})$.
The remaining measure terms have uniformly bounded variation after
factoring out $C\sqrt P$. Below $r=-N$ their variation is at most
$C\epsilon_N$ since $v^{-1}dG=dP_2/n$ and
$\int_{z<z_0}G(e^z)e^{-z}dz\le P_2(v\le e^{z_0})/n$
for $z_0=-N-\log B$. Here $z=\log v$. The interface atom is outside.
Thus the low measure terms cost
$C\epsilon_N\sqrt{\mathcal P}\sqrt{D+M+E_1}$ by the global log
trace bound. Above $-N$ use the right half-line trace with
$\int_{r\ge-N} g T_0^2\le C_N E_1$, giving arbitrary small
fractions of $\mathcal P+D$ plus $C_N E_1$. The upper portion of
$c_k R_0$ obeys the same bound directly by Cauchy-Schwarz.

Below $-N$, $R_0=(I-A_1)d_0$ in physical log coordinates.
The crucial identity is
$$
 q R_0=(I+(p-1)A_1)H .
$$
It follows from $H=T(qd_0)$ and the resolvent identity, with only
past levels involved. Therefore
$\int_{r<-N} e^x P_0 R_0^2 dx\,dr\le p^2 X^2$
since $P_0=a q^2 B^2/M_1$. This costs $C X\sqrt{M+E_1}$
in the mixed pairing. Apply Young against a small fraction of the
**first** potential $cM$, leaving a fixed multiple of $X^2$.
All remaining first price and weight terms are as in the endpoint
proof. For sufficiently large $N$ we have obtained
$$
 E_1'+c_1(\mathcal P+D+M)\le C_0 X^2+C_N E_1
$$
with $C_0,c_1$ independent of $N$. The preliminary finite gradients
used here can first be obtained with the old $C L_1$ error, integrable
by the unconditional moments. The second cutoff estimate uses the
same localization as the logarithmic proof with bounded $L$.
Thus no improved reserve is used to establish its own finiteness.

Choose a fixed multiple of the second inequality to absorb $C_0 X^2$,
then $\eta$ small and $N$ large to absorb its pressure error.
The common initial trace and Gronwall identify all one-time laws.
The linear weighted restarts from the Euler proof identify path laws.

This remains an analytical argument in the affine class. The signed
test and regular scale have not been deduced from HLC. Lean covers
only scalar estimates.

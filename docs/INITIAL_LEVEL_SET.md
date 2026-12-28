# A comparison metric for noninjective initial profiles

[The frozen forward profile](FORWARD_CENTER.md) treats dispersed initial levels without inverse-moment VMO in a similarity class.

## Result and a necessary initial restriction

In [the full target comparison](FULL_TARGET_WINGS.md) remove initial
injectivity everywhere. Replace the deterministic factor start by
any common law of finite second moment. Keep the point price, full
target (H), bounded coefficients and regularity, compact localization
of the nonlinear region, uniform conditional second moment tails
and inverse conditional moment VMO up to the initial edge as in
[the original statement](INITIAL_WINGS.md). Then the continuous
path laws agree. Only one reference law needs these conditional
hypotheses.

There is an important qualification. These assumptions themselves
force $V(0,x_0,Y_0)$ to be deterministic. They allow several factor
values or a continuum on a common level, but do not cover a genuinely
dispersed initial multiplier. For example $V=2+\cos y$ at the initial
price gives the same level at $y=\pm1$. This illustrates the initial
restriction only, without constructing a reference solution.
If the initial price is outside the localization neighborhood and
the multiplier there is constant in the factor, the restriction is
automatic.

## What survives without injectivity

Write $P$ for the reference conditional probability, $M=P(V)$,
$N=P(1/V)$, $J=MN-1\ge0$. Inside the localization neighborhood:

1. $J$ and $M$ have uniformly vanishing small-box oscillation locally
   up to time zero.
2. For any continuous cutoff $\chi$ vanishing on a neighborhood of
   zero, $\chi(J)P(\phi)$ has the same property for every smooth
   compact factor test $\phi$.

To check these assertions, use the cases of the initial wings proof.
At interior points and on scales much smaller than the natural scale
$t/(\sqrt t+|x-x_0|)$ the entire limit has constant density prefactor.
The inverse moment argument makes the full kernel constant. On the
natural wing scale, the limiting price density decays at one end,
so $Q(1/M-n)$ is affine and zero as before. Hence $J$ converges in
box mean to zero. This statement does not need injectivity and extends
to larger wing boxes by exactly the disjoint covering argument there.

For the central scale take a sequence of positive times $t_j\downarrow0$
and space scale $\sqrt{t_j}$ at the initial price. Change clock to
$\int_0^t a(u,x_0)du/(2t_j)$. Use the density multiplied by
$\sqrt{t_j}$. On compact subsets of positive scaled time the
transition estimate in the full target proof gives the centered
heat density $Q(s,z)=g_{2s}(z)$ in the limit. The conditional
compactness proof applies there. Inverse moment VMO and bounded
clock distortion give one constant $n$ on the whole open positive
half-plane by exhaustion. Once again
$(Q(1/M-n))_{zz}=0$ gives $M=1/n$ and $J=0$ in the limit.
Arbitrarily short strips next to time zero can be discarded in box
averages by boundedness. This proves both assertions on central
boxes comparable to the central scale. Indeed whenever the mean
of $J$ tends to zero use $M=(1+J)/N$, the positive lower bound
on $N$ and the cutoff property. These alternatives exhaust all
sequences by subsequence extraction.

In this central limit the probability kernel is supported on
$V(0,x_0,\cdot)=1/n$ since $P((V-M)^2/V)=M J$. To recover the
initial restriction integrate the bounded continuous function
$(V(0,x_0,y)-1/n)^2$ against the rescaled joint laws over
$1<s<2$. The limit is zero by local convergence and the uniform
Gaussian upper bound for the discarded price tails. By path continuity
and bounded convergence the same integral tends to the expectation
under the initial factor law. This proves the restriction, also
when the initial factor law has atoms.

## A weight based on the multiplier instead of the conditional law

Use the notation of [the factor resolvent](FACTOR_RESOLVENT.md):
$W=1+y^2$, $f=K_l u$, $h=K_lP$, $l\ge1$ and
$m=\int V\,du/M$ where $u$ is the signed section per unit price
of competitor minus reference. Set
$$
 w_F=W(l^{-2}+(V-M)^2).
$$
For fixed $l$ this weight is comparable to $W$. Its ratio to $W$
is Lipschitz in $y$ and has vanishing parabolic oscillation in
time-price uniformly in $y$, by the first assertion and the assumed
sup-norm continuity of the profile. For shifts $r\ge0$,
$$
 \sqrt{w_F(y+r)/w_F(y)}\le C(1+r)(1+lr).
$$
This follows by the triangle inequality applied to $(1,y)$ and
$(1/l,V-M)$. Consequently $K_l$ has uniformly bounded operator norm
in this weight by integration against $l e^{-lr}dr$.

Two estimates hold with constants independent of $l$:
$$
 |m|\le C\|f\|_{w_F},\qquad
 \|h\|_{w_F}^2\le C\left[l^{-1}P(W)+l P(W(V-M)^2)\right].
$$
For the first use $u=f+\partial_y f/l$ and $\int f=0$, so that
the coefficient against $f$ is $(V-M-V_y/l)/M$ and apply
Cauchy-Schwarz with $\int 1/W<\infty$. For the second use
$h^2\le l h$ and average the shifted weight using the preceding
ratio bound. Uniform second moment tails and $P((V-M)^2)\le C J$
imply that $P(W(V-M)^2)$ tends uniformly to zero as $J\to0$.
Choose $l$ large and then $\delta>0$ small. On $J\le2\delta$
this makes $\|h\|_{w_F}$ arbitrarily small. For fixed $l$ the
weight remains strictly positive, including on an entire flat
interval of the profile.

With price variance $A$ and covariance $c$ of the competitor and
$z=\sqrt{M_1/M}$, the exact smoothed fluxes are
$$
 J_l=Af-mAh-B_l(A_y f)+m B_l(A_y h),\qquad
 Z_l=cf-\frac{m}{1+z}ch-B_l(c_y f)+\frac{m}{1+z}B_l(c_y h).
$$
Here $B_l=K_l/l$. Thus on this region one can directly use $f$
as the price unknown. Both errors relative to $Af,cf$ cost
$C(l^{-1}+\|h\|_{w_F})\|f\|_{w_F}$. The strict correlation gap
absorbs them with no choice of a particular point on the level set.

## Joining the two estimates

Take $0\le\chi\le1$ continuous, zero for $J\le\delta$, one for
$J\ge2\delta$. Wherever $\chi>0$ use the usual finite smooth proxy
$s$ approximating $h$ in weight $w_P=1/s$ as in
[the parabolic metric proof](PARABOLIC_METRIC.md). Its finite
partition coefficients only need VMO after multiplication by a
second cutoff equal to one for $J\ge\delta$ and zero below
$\delta/2$, by assertion 2. Fill missing mass with the fallback.
As usual give the proxy a fixed small fraction of the Cauchy density,
and choose the partition sufficiently fine after fixing $l$.
On $\chi>0$ one has the usual estimate with $G=f-ms$ and the
regular mixed correction $Z_0=mzc s/(1+z)$.

Use the weight $w=(1-\chi)w_F+\chi w_P$ in the parabolic argument.
A common mixed correction is needed because the differentiated
flux in that argument must be a single field. The following choice avoids comparing the two norms uniformly in the approximation parameters.

Choose a fixed smooth compactly supported unit mollifier in $y$
and let $h_\eta$ be the mollification of $h$. Use
$\widehat Z_0=m z c h_\eta/(1+z)$ everywhere in the nonlinear
region and zero elsewhere. For fixed $l$ and fixed proxy,
$\|h_\eta-h\|_{w_F}+\|h_\eta-h\|_{w_P}\to0$ uniformly by compactness
of the family of smoothed laws in $L^2(Wdy)$ and equivalence of
the two weights to $W$. In the proxy estimate the error relative
to $Z_0$ is bounded by $C|m|(\|h_\eta-h\|_{w_P}+\|h-s\|_{w_P})$,
and $|m|\le\|G\|_{w_P}$. In the level estimate the new correction
itself is small by the bound on $m$ and the small norm of $h_\eta$.
Its factor derivative has norm bounded by $C_{l,\eta,s}\|f\|_W$
because $c$ is factor Lipschitz, convolution controls the derivative
and $|m|\le C\|f\|_W$. No price or time derivative of $h_\eta$
is taken.

Each local coercivity estimate now uses the same flux. Multiply
the two pointwise principal estimates by their respective weights
$1-\chi,\chi$ and add before space integration. Equivalence with
$W$ gives a positive uniform reserve for the fixed choices. The
price resolvent commutators cost $O(1/\lambda)$ in the base weight
$W$ and are absorbed last. For global extension, blend the resulting
metric ratio $w/W$ with the constant one using a smooth time-price
cutoff supported in the neighborhood and equal to one on the
nonlinear rectangle. In the transition where $V$ is constant in
the factor, $m=0$ and the base metric has the same elementary
coercivity for large $l$. Reflect the ratio across time zero.
This gives the bounded positive VMO multiplier required by the
heat commutator. Its energy argument and the fixed-denominator
restarts identify the joint laws at every time and then path laws.

This is an analytical result. The accompanying Lean lemmas concern
the multiplier variance and scalar estimates, not the full PDE proof.

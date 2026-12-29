# A forward lag test and an obstruction in the limiting equation

Use [multiplier layer classification](MULTIPLIER_LAYER_CLASSIFICATION.md)
without its fourth moment condition. In particular this note uses
the **autonomous** smooth bounded positive multiplier separated from
zero, bounded ellipticity, joint point start, full (H), first mean
spatial bound with exponent below one half, and all retained score,
kernel, trace and strip inputs. This scope is narrower in time than
the direct frozen profile note.

Write $v(t,x)=\operatorname{Var}_{R(t,x)}V$, $l=|x-x_0|$ and
$h=t/(1+l)$. Fix any single $\tau>0$. On every window
$a_*\le l\le t^{-M}$ with $a_*>0$ and finite $M>0$,
$$
 \sup_x [v(t+\tau h^2,x)-v(t,x)]_+\longrightarrow0
$$
in measure on shrinking dyadic slabs, with the supremum restricted
to that window. Conversely the additional test
$$
 \sup_x [v(t,x)-v(t+\tau h^2,x)]_+\longrightarrow0 \tag{1}
$$
in the same sense suffices for equality at each date and then on
path space. It is enough to check (1) where $v(t,x)\ge d$ for
each fixed $d>0$. No temporal derivative is used.

## 1. Propagating a layer

Take good sequences of dates and centers of the linked classification,
in outward coordinates. Write $Q$ for the limiting initial density
ratio, $Q(0)=1$, $n_*$ for the constant limiting first mean and
$\mu_w$ for the limiting multiplier law at scaled position $w$.
After extraction let $A$ be the limit of
$\int_0^\tau a(t+h^2r,x)\,dr$, bounded below by $a_-\tau$.
Write $g_c$ for the centered Gaussian density of variance $c$.
Then at the initial center the future scalar density divided by
the starting scalar density tends to
$$
 Q_\tau(0)=\int g_A(w)Q(w)\,dw .
$$
For the future unnormalized squared deviation about $n_*$ divided
by the starting scalar density the corresponding limit is
$$
 \int_{\mathbb R} Q(w)\int (z-n_*)^2 g_{Az/n_*}(w)\,d\mu_w(z)\,dw
 =\int (z-n_*)^2\,d\mu_0(z)=v_*(0). \tag{2}
$$
The equality follows from the constant off-mean measure identity
of the linked note, Tonelli and normalization of each Gaussian.

Here are details of passage to these kernels. Freeze the spatial
argument of the transition covariance at each starting point for
the duration $\tau h^2$, as in [conditional translations](CONDITIONAL_TRANSLATIONS.md).
The scaled spatial Lipschitz constant is $O(ht^{-\kappa})$ and
the scaled drift is $O(h)$. The resulting Gaussian error integrated
in the terminal factor is bounded by $O(ht^{-\kappa})$ times
a wider normalized price Gaussian. On bounded starting displacements
the integrated scaled price variance is $Az/n_*+o(1)$ uniformly
in the starting factor, with $z$ its starting multiplier.
Indeed [time rigidity](FIRST_MOMENT_TIME_RIGIDITY.md) controls
the center mean over the entire forward interval and the spatial
bounds control the displacement. The final multiplier can be
replaced by the starting one at cost $O(h)$ after integration:
its difference is bounded by a constant times the price and
factor displacements, absorbed by a wider Gaussian. The scalar
kernel follows by the same freezing with price variance $A$.
All tail errors are uniform since the starting ratio is bounded
by $C\exp(C|w|+Ch^2w^2/t)$ and $h^2/t\to0$. Local weak convergence
of the sections now gives the displayed limits. The future mean
at the center tends to $n_*$ by time rigidity, so (2) gives
$$
 v_{\rm future}=\frac{v_*(0)}{Q_\tau(0)}.
$$

## 2. Strict decrease and localization

The positive log convex $Q$ is convex. Thus $Q_\tau(0)\ge1$,
strictly unless $Q$ is affine on the whole line by full support
of the Gaussian. A positive affine function on the line is constant.
Consequently a fixed positive increase is impossible on good
sequences, proving the first assertion by extraction. Under (1),
every profile with $v_*(0)>0$ has constant $Q$. In particular the
high-variance midpoint condition holds in slab measure. The identity
$Qv_*=v_*(0)$ then gives vanishing local variance oscillation,
also when $v_*(0)=0$. Section 3 of multiplier layer classification
applies unchanged, including treatment of the central and exterior
regions and the separate path law identification.

## 3. Why the limiting equation alone cannot prove (1)

In scaled time $r$ and space $w$, take frozen multiplier labels
$z=1-d,1,1+d$ with $0<d<1$. For any $c>0$ set
$$
 p_{1-d}=p_{1+d}=1/2,\qquad p_1=\exp(-cw+c^2r/2).
$$
These are positive smooth local densities for all real times.
The mean is identically one and each solves
$\partial_r p_z=(z/2)\partial_{ww}p_z$, the calibrated frozen
equation at unit target. The sum is log convex and decreasing
in space. The variance is
$$
 d^2/(1+\exp(-cw+c^2r/2)).
$$
It decreases strictly in time and its spatial second difference
at unit spacing takes both signs, by strict convexity to the left
of the inflection point and strict concavity to the right.
Thus even the full evolution of this frozen system allows both
signs and a strict forward loss. These profiles have infinite
price mass and no prescribed point start. They are not a
counterexample to uniqueness under (H), (L), (C). The note is
analytical and has not been checked in Lean.

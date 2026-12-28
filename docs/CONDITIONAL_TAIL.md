# Replacing conditional concentration by a condition on the multiplier

[Two growth estimates](TWO_GROWTH.md) remove the cone condition for small oscillation, including autonomous multipliers.

## Conditional theorem

Use [score lower bound](SCORE_LOWER.md) with its underlying bounded,
uniformly elliptic real-factor model, joint trace and positive-strip
assumptions on the two solutions. **Drop** the conditional exponential
moment test on $V$. Strengthen the time assumption on the reference
score only to
$$
 \sup_{0<s\le T/2}\frac1s\int_s^{2s}(1+h(t))^2dt<\infty,
 \qquad h=\log\iint r e^{\lambda t|\nabla\log r|^2}.
$$
Write $d_0(y)=\min_i|y-y_i|$ for the distance to the finite
initial support. For some $0<\alpha\le1/2$ and all sufficiently
small times suppose that for a scalar $v_*(t,x)$,
$$
 |V(t,x,y)-v_*(t,x)|\le C t^\alpha
 \quad\text{when}\quad d_0(y)\le L|x-x_0|.
$$
Here $L$ must be sufficiently large as quantified below. Then the
original path laws agree. In particular with a uniform joint
exponential score bound the concentration hypothesis has been
replaced without further strengthening the time assumption.

This is a sufficient condition for a restricted class. For example
with one initial site one may use
$V=b(t,x)+\epsilon\min(1,(|y-y_0|-L|x-x_0|)_+)$ for small times,
where $b$ is bounded, spatially Lipschitz, bounded away from zero
and continuous at the initial price and time, and $\epsilon>0$.
Check the slope requirement using bounds for this model.
The argument below uses the value bounds on $V$, not its Lipschitz
constant, to choose the slope. The remaining solution hypotheses
still have to be checked. For time-independent $V(y)$ alone the
condition forces constancy since price ranges over the whole line.

## A uniform conditional tail with a price penalty

Use scaled density $g(z,w)=t r(t,x_0+\sqrt t z,\sqrt t w)$
and $D(w)=d_0(\sqrt t w)/\sqrt t$. Bounded factor drift and
variance imply $\iint g e^{2b D^2}\le C$ for some $b>0$ by
the exponential martingale tail bound applied to the displacement
from the actual initial label. Define $G(z)=\int g(z,w)e^{bD^2}dw$.
Spatial differentiation in distributions and Cauchy-Schwarz give
$$
 \|G'\|_1\le(\iint g e^{2bD^2})^{1/2}
              (\iint g|\partial_z\log g|^2)^{1/2}
          \le C\sqrt h
$$
by Jensen. Truncate the weight first and pass by integrability.
Since $G\in W^{1,1}(\mathbb R)$, $\sup G\le C(1+\sqrt h)$.
Integrating the [spatial lower estimate](SCORE_LOWER.md) over
a unit factor interval around one scaled site gives
$\int g(z,w)dw\ge c\exp(-C_0(1+h+z^2))$.
Consequently under $R=r/q$ at fixed price,
$$
 R(e^{b D^2})\le C\exp(C_1(1+h)+C_0 z^2).
$$
Here $D$ in conditional expectations is evaluated at $w=y/\sqrt t$.
Choose $bL^2\ge C_0$. With $U=(D-L|z|)_+$ one has
$U^2\le D^2-L^2z^2$ on the exterior. Splitting off the interior
gives $R(e^{bU^2})\le C\exp(C_1(1+h))$.

## Scale of the conditional fluctuations

Project $y$ onto the closest interval centered at an initial site
of radius $L|x-x_0|$. Its displacement is $\sqrt t\,U$. Spatial
Lipschitz continuity therefore gives
$|V-v_*|\le Ct^\alpha+C\sqrt t\,U$. By concavity of the power
$1/(1+h)$ in the last exponential estimate, and then centering
at $n=R(V)$ using Jensen, for some $\lambda'>0$,
$$
 R\exp\left(\lambda'\frac{|V-n|^2}{t^{2\alpha}(1+h)}\right)\le C .
$$
For times bounded away from zero this follows from boundedness.

## Closing the comparison

Apply [reference transfer](REFERENCE_TRANSFER.md) with the conditional
scale $t^\alpha$ replaced by $t^\alpha\sqrt{1+h(t)}$. No scale
derivative is taken. In particular the error multiplier in that
proof becomes
$t^{\alpha-1/2}\sqrt{(1+h)F(J+F)}$. When bounding the norm of
the uncentered price gradient by the dissipation still use bounded
contrast, independently of this scale. The resulting Osgood
coefficient is bounded by
$$
 C t^{2\alpha-1}(1+h)(1+h+\log(1+N)).
$$
Here $F,J,N$ are the conditional entropy, logarithmic score moment
and exponential entropy moment in the linked proof. On a time slab,
the estimate on $N$ in [score lower bound](SCORE_LOWER.md) gives
$\log(1+N)\le C(1+h+\log(1+P_s))$, where $P_s$ has bounded
slab averages. Since $\log^2(1+u)\le C u$ for $u\ge0$, the
product after the time power has bounded averages by Cauchy-Schwarz.
Dyadic summation gives integrability. The good-time trace argument
is unchanged, hence one-time equality and then trajectory equality
follow. This does not derive score control or the multiplier condition
from (H), (L), (C).

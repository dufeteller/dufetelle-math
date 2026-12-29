# Replacing conditional transport by a scalar midpoint test

## Conditional theorem

In [averaged gradients](AVERAGED_CONDITIONAL_GRADIENTS.md) delete
ordinary Wasserstein Lipschitz continuity of the reference factor
sections. Keep the bounded uniformly elliptic joint point setting,
bounded drift, Lipschitz primitives, strip regularity, trace,
global exponential reference score and fixed-coefficient comparison
assumptions there. No ordering of the multiplier is needed.
Assume instead:

* The reference conditional multiplier mean $n$ has spatial Lipschitz
  constant at most $C t^{-\kappa}$ for some $0\le\kappa<1$.
* For the common scalar density $q$, with $h(t,x)=t/(1+|x-x_0|)$,
  at every fixed $K$,
$$
 \sup_{x,\,|z|\le Kh(t,x)}
 [\log q(t,x+z)+\log q(t,x-z)-2\log q(t,x)]_+\to0. \tag{1}
$$
  It suffices that (1) hold in measure on shrinking time slabs.

Then the joint laws at every date agree, followed by equality of
trajectory laws. The second test is scalar. It holds, for example,
for $a(t,x)=\alpha(t)\sigma(x)^2$ with measurable positive bounded
clock speed bounded away from zero and positive bounded $C^{1,1}$
profile with bounded derivatives and bounded inverse. The argument
below also covers a time-dependent family. We do not derive (1)
for arbitrary (H).

## 1. Conditional affinity from three scalar prices

At a good date of [conditional translations](CONDITIONAL_TRANSLATIONS.md)
fix a price $x$ and $u=A h(t,x)^2$, $A\ge1$ fixed. Use the same
mixture $m$ of starting-point Gaussian kernels from time $t-u$ at
all nearby prices. Write $\bar q(w)=\int m(w,y)\,dy$. Uniformly for
$|w-x|\le K h(t,x)$,
$$
 \int |m(w,y)-r(t,w,y)|\,dy\le o(1)q(t,w). \tag{2}
$$
Indeed on $[t/2,2t]$ the reference joint covariance has Lipschitz
constant $O(t^{-\kappa})$ by the scalar mean hypothesis. The
kernel freezing error from section 2 of conditional translations
becomes $O(t^{-\kappa}\sqrt u)$ relative to a wider Gaussian,
which tends to zero. To justify uniform kernel constants, rescale
the transition interval to length one and space by $\sqrt u$.
The scaled coefficient derivatives and the divergence-form drift
are uniformly bounded since $\sqrt u\,t^{-\kappa}=O_A(t^{1-\kappa})$.
The scalar normalization argument there applies at $w$ because
$h(t,w)$ and $h(t,x)$ are comparable.

For a Gaussian component $g$ of this mixture, with covariance
$\Sigma\ge c u\,{\rm Id}$, the geometric mean of its values at
$(x\pm z,y)$ equals
$$
 g(x,y)\exp(-z^2(\Sigma^{-1})_{11}/2).
$$
Cauchy-Schwarz in the mixing variable and then integration in $y$
therefore give
$$
 \int\sqrt{m(x+z,y)m(x-z,y)}\,dy
 \ge e^{-Cz^2/u}\bar q(x).
$$
Divide by $\sqrt{\bar q(x+z)\bar q(x-z)}$. By (1) and (2) the
affinity of the two normalized sections is at least
$\exp(-C K^2/A-o(1))$. The actual conditional sections have the
same lower bound up to $o(1)$ by (2) and the square-root inequality.
Let $A$ tend to infinity after taking the time limit. Hellinger
distance therefore tends to zero, hence also total variation.
Using the midpoint of any two prices separated by at most $Kh$
gives the price translation estimate. The factor translation
estimate uses only the Schur complement bound of the Gaussian
mixture as in the linked proof. Neither step transports the
conditional law in Wasserstein distance.

## 2. Interior gradients and entropy

The only other use of transport in averaged gradients is the
spatial regularity of the covariance. In its scaled boxes of
length $d\le C_*t$ the perturbation and divergence drift bounds
are now $O(d\,t^{-\kappa})$ instead of $O(d)$. The local kernel
upper bound used to sum over factor boxes again follows by first
scaling to a fixed-size time interval. The same cutoff and
Calderón-Zygmund argument thus gives the error gradient estimate
$C_p d\,t^{-\kappa}\sup|u_j|$ in each box.
On $[s,2s]$ use exceptional threshold $s^{(1-\kappa)/2}$ for
the summed gradient error. Each block loses fraction at most
$C_p s^{p(1-\kappa)/2}$. Choose $p$ so that
$p(1-\kappa)/2>2N+2$ for the polynomial grid exponent of that
proof. The union still has vanishing fraction. The difference
quotient and entropy absorption arguments are unchanged. This
proves the two assertions on laws under the retained hypotheses.

## 3. Checking the scalar midpoint test

Here is a sufficient nonseparable target condition. Suppose a
deterministic clock $s(t)\asymp t$ and an increasing coordinate
$z=\phi(t,x)$ with $\phi(t,x_0)=0$ transform the scalar diffusion
by Itô's formula to unit variance and drift $b(s,z)$. Require
$\phi_x$ uniformly bounded above and separated from zero and
uniformly Lipschitz in $x$. Suppose $b$ is bounded, spatially
Lipschitz and has a primitive $B(s,z)=\int_0^z b(s,v)\,dv$
absolutely continuous in time with
$|B_s(s,z)|\le C(1+|z|)$ and $B_s$ uniformly Lipschitz in space.
Use sufficient regularity for Itô's formula, or smooth approximation
with these bounds.

For a Brownian bridge $Z_v=(v/s)z+U_v$ from zero to $z$,
the log terminal density in the new coordinate is
$$
 \log g_s(z)+B(s,z)-B(0,0)+
 \log E\exp\left(-\int_0^s
 [B_s(v,Z_v)+(b_z+b^2)(v,Z_v)/2]\,dv\right),
$$
where $g_s$ is the centered Gaussian density. This follows by
Girsanov and Itô applied to $B$ under Brownian motion. The
expectation is finite by the Gaussian bridge supremum tail.
For two terminal values use the same centered bridge $U$.
The log expectation changes by at most $Cs(1+|z-z'|)$ by the
Lipschitz bound on $B_s$ and boundedness of the remaining terms.
After returning to price the log Jacobian and $B$ change by
$O(|\Delta x|)$. For the Gaussian term the absolute symmetric
second difference is bounded by
$C(1+|x-x_0|)|\Delta x|^2/t$ by Lipschitz continuity of $\phi_x$.
Together these prove (1) with error $O_K(t)$.

In the separated example take $s=\int_0^t\alpha$ and
$\phi=\int_{x_0}^x1/\sigma$. Then $b=-(\sigma+\sigma_x)/2$
evaluated at the inverse coordinate, independent of clock time.
For a nonseparable example take $s=t$ and
$\phi(t,x)=x-x_0+\epsilon\sin(t)\sin(x-x_0)$,
$0<\epsilon<1/2$, and $a=\phi_x^{-2}$. The drift is
$\phi_t+a(\phi_{xx}-\phi_x)/2$ at the inverse coordinate.
Its first time and space derivatives are bounded, as required.

The scalar midpoint condition and the growth bound on the mean
derivative remain extra assumptions. This is an analytical proof
without Lean verification.

[Midpoint obstruction](SCALAR_MIDPOINT_OBSTRUCTION.md) shows that the scalar test and uniform conditional transport can fail under (H).

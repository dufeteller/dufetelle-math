# A rank-one correction beyond logarithmic contrast pi

There exists $\delta>0$ such that the [ancient rigidity theorem](LEVEL_METRIC.md)
holds for $\log(b/a)<\pi+\delta$. This is an existence result for the
margin, without a numerical value. The [sharpness example](LOG_LEVEL.md)
applies to the uncorrected metric only.

The [explicit determinant calculation](LEVEL_DETERMINANT.md) now extends the contrast bound to 42.

## One common correction

Write $x=\log(v/a)$ and $L=\log(b/a)$. In logarithmic coordinates
replace the old scalar product by
$$
 \langle d,e\rangle_\epsilon
 =\int_0^L de\,dx-\epsilon\left(\int_0^L d\,dx\right)
                              \left(\int_0^L e\,dx\right).
$$
For $0<\epsilon<1/L$ this is equivalent to the original norm by
Cauchy-Schwarz. Write $k=\sqrt v\,d$ and for a cut at log level $r$
put $h=(vd-J+S1_{x\ge r})/\sqrt v$ using the previous notation.
Then $h=k+T_r k$, where
$$
 T_r k(x)=-\int_0^x e^{(y-x)/2} k(y)\,dy
            +1_{x\ge r}\int_0^L e^{(y-x)/2} k(y)\,dy.
$$
After multiplying the secant pairing by $M_1$ we average over cuts
the quantity
$$
 \|k\|_2^2+\langle k,T_r k\rangle+\epsilon g_r(k),\qquad
 g_r(k)=-\left(\int e^{-x/2}k\right)\left(\int e^{x/2}h\right).
$$

## The complete critical set

Take $L=\pi$. On each side of the cut the old form is
$\int(f'^2-f^2/4)$ with one zero endpoint, as in the previous note.
It is nonnegative by taking the subcritical frequency up to $1/2$.
On a shorter piece equality forces $f=0$. On a piece of length $\pi$,
a zero is a minimizer. Variation against all $H^1$ functions vanishing
at the prescribed end yields $f''=-f/4$ distributionally and zero
derivative at the free endpoint by integration by parts. Thus the
only nonzero null pairs $(k,h)$, up to scalar multiples, are
$$
 (A,B)\quad(r=\pi),\qquad (B,-A)\quad(r=0),\qquad
 A=\cos(x/2)+\sin(x/2),\quad B=\cos(x/2)-\sin(x/2).
$$
Indeed $k=f'+f/2$ and $h=f'-f/2$ for the functions $2\sin(x/2)$
and $2\cos(x/2)$ respectively. The four moments are
$$
 \int e^{-x/2}A=2,\quad \int e^{x/2}B=-2,\quad
 \int e^{-x/2}B=2e^{-\pi/2},\quad \int e^{x/2}A=2e^{\pi/2}.
$$
Hence $g_r=4t^2$ for either pair scaled by $t$.

## Uniformity

Use the compact product of $[0,\pi]$ with the weakly compact closed
unit ball of real $L^2(0,\pi)$. It is metrizable by separability.
On this product set
$q(r,k)=1+\langle k,T_r k\rangle$.
The constant one here is essential. The integral kernels of $T_r$
are square integrable and continuous in $r$ in Hilbert-Schmidt norm
by dominated convergence. Thus if $r_n\to r$ and $k_n$ converges
weakly to $k$, then $T_{r_n}k_n\to T_r k$ strongly. Both $q$ and
$g$ are continuous. We have $q\ge 1-\|k\|^2\ge0$, so every zero
has unit norm and is one of the critical pairs just computed.
Consequently $g$ is strictly positive on the zero set. On the compact
subset $g\le0$, if nonempty, $q$ has positive minimum and $g$ is
bounded. Choosing a sufficiently small fixed $\epsilon<1/(2\pi)$
gives a positive minimum of $q+\epsilon g$ on the whole product.
Restriction to the unit sphere and homogeneity give the required
coercivity at $\pi$.

For nearby $L$ transport $k$ unitarily to $[0,1]$ via
$\sqrt L k(Lu)$ and use cuts $r=L\theta$. The transported kernel is
$L e^{L(w-u)/2}(1_{u\ge\theta}-1_{w<u})$.
Its Hilbert-Schmidt norm difference from that at $\pi$ goes to zero
uniformly in $\theta$, and the two moment weights
$\sqrt L e^{\pm Lu/2}$ converge in norm. Thus the positive lower bound
persists on the unit sphere for all nearby lengths. Average in the
cut, use $M_1\le b$ and $\|k\|^2\ge a\|d\|_\epsilon^2$, and apply
the same difference estimates as before. For shorter lengths below
$\pi$ one can still use the old metric.

## Scope

LevelCorrection verifies the compact perturbation lemma and trigonometric
moment integrals. The critical-set classification,
weak topology argument, change of coordinates and PDE application
are paper proofs. This extension still needs bounded positive levels
and the additional interior hypotheses for the application to rescaled
LSV laws. It is not a proof of uniqueness under the existence assumptions.

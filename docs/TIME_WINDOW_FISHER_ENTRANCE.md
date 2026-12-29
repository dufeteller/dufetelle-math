# Recovering the conditional profiles from a time-integrated window bound

Use the bounded elliptic joint point setup and price doubling of
[local strip Fisher entrance](LOCAL_STRIP_FISHER_ENTRANCE.md).
Take centered conditional second moment at most $Ct$ uniformly.
Replace the uniform-in-time Fisher condition by the following
short-interval bound. Put $R=(1+(x-x_0)^2/t)^{1/2}$,
$\delta=1/50$, $I_\tau=[t-\tau t/R^2,t]$ and
$$
 A_{t,x}(s)=\sqrt t\int_{x-2\sqrt t}^{x+2\sqrt t}
 \int|\nabla_{l,y}\sqrt{\pi(s,l,y)}|^2dy\,dl .
$$
Assume the spatial weak derivatives exist at almost all dates and
$$
 \frac1{|I_\tau|}\int_{I_\tau} A_{t,x}(s)ds
 \le C\tau^{-\delta},\qquad 0<\tau\le1/4. \tag{1}
$$
This is a uniform Morrey-type condition over time and price windows,
allowing instantaneous blowup. It is stronger than plain time
integrability. Then the nonlinear path laws agree on the full horizon.

## 1. Good slices at all dyadic scales

Work at fixed $(t,x)$, in price and factor units $\sqrt t$, with
factor origin $y_0$. For $\tau_n=2^{-n-2}$ choose $s_n\in I_{\tau_n}$
with $A_{t,x}(s_n)\le 2C\tau_n^{-\delta}$. Use regular dates at
which the spatial Sobolev representative and the conditional
disintegration agree almost everywhere. At each such date let
$f_n(l,z)=\sqrt t\,\pi(s_n,l,y_0+\sqrt t z)$.
The trace calculation of the linked note, on the inner price window
$|l-x|\le\sqrt t$, gives
$$
 \|\sqrt{f_n(l,\cdot)}\|_{H^{1/2}}\le C\tau_n^{-\delta/2},
 \qquad \|f_n(l,\cdot)\|_8\le C\tau_n^{-\delta}.
$$
In $L^1$ both a scaled price shift of size $h$ and a factor
translation of size $h$ cost at most $C h^{1/2}\tau_n^{-\delta/2}$.
For price use the Hilbert-valued fundamental theorem; for factor
use the Fourier translation estimate on the square root and then
Cauchy–Schwarz. All estimates hold on the inner window with a fixed
buffer for sufficiently small shifts.

## 2. Compare adjacent dates before taking traces

Fix $|l-x|\le\sqrt t/2$. Let $h=c_0\tau_n^{2/5}$ with $c_0$ small.
Use the normalized price bump expectation from
[conditional clock](CONDITIONAL_FISHER_CLOCK.md), centered at $l$
with radius $h\sqrt t/R$. For the factor test use any function
bounded by one in scaled factor coordinates convolved with a smooth
compact probability kernel of radius $h$. Its first two physical
derivatives are bounded by $C/(h\sqrt t)$ and $C/(h^2 t)$.
For all intervening dates the scaled price radius parameter at
$l$ is comparable to $R$. Doubling controls the price bump
derivative ratios as in the linked proof. Bounded coefficients
and the quotient rule alone bound the absolute derivative of
the normalized expectation by $CR^2/(t h^2)$. No Fisher bound
at the intervening dates is used. The denominator stays positive
by price support and time continuity.

Integrate between $s_n$ and $s_{n+1}$. Undo both smoothings at
the two endpoints by Section 1 and take the supremum over tests.
This gives uniformly on the half-window
$$
 \|f_{n+1}(l,\cdot)-f_n(l,\cdot)\|_1
 \le C(h^{1/2}\tau_n^{-\delta/2}+\tau_n/h^2)
 \le C\tau_n^{19/100}.
$$
The same bound compares any good slices at adjacent or equal scales.
For simultaneous test identities take countable smooth dense tests
first and use continuity of the integral functionals.
Interpolation with the $L^8$ bound gives an $L^4$ difference
bounded by $C\tau_n^{(19/100-6\delta)/7}=C\tau_n^{1/100}$.
Both series converge uniformly.

## 3. Identify the limit and recover spatial continuity

The limit is the actual conditional law at $t$. Indeed for any
continuous compact price test inside the half-window and bounded
smooth factor test, uniform convergence of the conditional integrals
and weak continuity of the price marginal identify the limiting
joint integral. The limiting conditional integrals are continuous
in price by uniform convergence. Weak continuity of the joint SDE
law identifies the same integral at $t$. Full price support makes
the continuous versions consistent on overlaps. If necessary choose
the good dates from the full measure set of valid joint
disintegrations. Centered second moment bounds pass by tightness
and lower semicontinuity: a converging sequence of probability laws
with uniformly bounded centered variances has bounded means, hence
uniform integrability of first moments. At good slices the same
argument extends the bound from almost all prices by continuity.

The limiting densities have uniformly bounded scaled $L^4$ norm.
For a scaled price shift $0<d<1/4$, use the good slice with
$\tau_n$ comparable to $d$. The $L^1$ cost is at most
$C(d^{19/100}+d^{1/2-\delta/2})$, and likewise for translations
of the factor. Thus both moduli have exponent $\nu=19/100$.
The spatial chaining argument from the local strip note gives
$|m-y_0|\le C\sqrt t R$. Centered profiles are compact up to
closure in $H_p=L^2((1+z^2)^{p/2}dz)$ for $p=6/5$:
local $L^2$ compactness follows by translation continuity and
interpolation with $L^4$, and the uniform tail follows by Hölder
with second moment exponent $2/3$ and fourth-power exponent $1/3$,
giving decay $M^{p-4/3}$ outside radius $M$.

## 4. Return to the calibrated clock

The rough time scale $t/R^2$ was used only to reconstruct spatial
profiles. Now use calibration in the normalized price bump identity.
Choose $0<\alpha'<\min(\alpha,1/10)$, so that $p>1+2\alpha'$.
The spatial error at radius $\epsilon\sqrt t/R$ is now
$O((\epsilon/R)^\nu)$, and the centered covariance of $V$ costs
$O(t^{\alpha'/2})$. Thus the improved clock is
$L=R^{2-\nu}+t^{\alpha'/2}R^2$ in place of that in the local
strip proof. The mixed term of order $R$ is smaller.
The same compactness argument and averaging with the polynomial
floor of exponent $p$ give the metric derivative bounds
$t|\nabla\log w|^2\le C$ and $t|\partial_t\log w|\le CL$.
Indeed the second moment supplies decay of order two for the
smoothed profiles and kernel derivatives, and the clock still has
relative derivatives bounded by $C/\sqrt t,C/t$.
For every $\sigma>0$,
$R^{2-\nu}\le C t^{-\sigma}+C t^{\sigma\nu/(2-\nu)} R^2$.
Section 3 of the local strip proof therefore applies with the same
entrance and critical closure. This proves path equality.

For intuition, a bound on the window energy by
$C(1+|s-s_0|^{-\delta})$ near a fixed positive date on bounded
price regions is compatible with (1) there. No bound of type (1)
is inferred here from the global weighted dissipation in (H), (L),
(C). The proof has not been checked in Lean.

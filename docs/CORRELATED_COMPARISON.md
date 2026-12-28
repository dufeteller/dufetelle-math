# Correlated factor comparison

This extends the [Gaussian factor argument](SPECTRAL_COMPARISON.md).
The [Lean module](../LSV/Calibration/Comparison/ForcedEnergy.lean)
checks the scalar forced energy estimate and its integrated version,
the single-mode square-root correction and the finite spectrum
contraction given a signed pairing bound. The stochastic derivation
and spectral estimates below are analytical arguments outside Lean.

## Assumptions of the partial result

Keep the common initial law, calibrated price marginal and variance
profile of the Gaussian argument. The factor now solves

$$
dY=b(t,X,Y)\,dt+\eta(t,X,Y)\,dB,\qquad
d\langle W,B\rangle_t=\rho(t,X,Y)\,dt.
$$

Write $a_-\le a\le a_+$ with $a_->0$. Choose deterministic measurable
$0<d_-\le d(t)\le d_+$. Assume $\eta>0$ and $|\rho|\le r<1$.
Define the three functions

$$
G=\eta^2-d,\qquad H=\rho\eta\sqrt{V/d},\qquad b.
$$

Say a function has spectral bound $D$ if it can be written as
$\int e^{i\omega y}c(t,x,\omega)\,\sigma(d\omega)$ for a fixed positive
measure of mass at most $D$ and jointly measurable complex coefficients
of modulus at most one. A bounded function of time and price alone
uses a single atom at zero. Use the same scaled $V$ in all expressions.

Assume $V-1,G,H,b$ have respective spectral bounds $\delta,g,h,B$
with $\delta<1/2$. Suppose also $|\rho\eta/\sqrt d|\le R$.
Set

$$
P=(1+2\delta)\sqrt{\frac{a_+}{d_-(1-\delta)}},\quad
F=g\sqrt{\frac{1+\delta}{a_-d_-}},\quad
K=h+\frac{R\delta}{2\sqrt{1-\delta}}.
$$

**Sufficient condition.** Any two calibrated weak solutions have
the same path law if

$$
2\delta+(K+\sqrt{PF})^2<1.
$$

The result allows price dependence in the drift, diffusion and
correlation. It imposes additional restrictions on their dependence
on the factor. In particular this criterion is insufficient for
arbitrary unbounded variance profiles.

## Proof

Use the notation of the Gaussian argument with an extra discount.
Write $Q=e^{x/2-\gamma t/2}q_t(x)$, $dn=Q^2a\,dt\,dx/M_1$ and
$S=\sup_k\|u_k\|_{L^2(n)}$. Put $\Delta=\mu_1-\mu_2$ and
$\Delta_k(f)=\int e^{iky} f\,d\Delta$. Minkowski and the spectral
representation give $\|\Delta_k(f)\|_{L^2(n)}\le D S$ for every
function of spectral bound $D$. Fix $k$ and suppress it in the notation.

Define the spatial functions

$$
U=Qu,\quad J=Qa j,\quad G_0=Q\Delta_k(G),\quad B_0=Q\Delta_k(b),
$$

$$
H_0=Q\sqrt a\left(
\frac{\int e^{iky}H\,d\mu_1}{\sqrt{M_1}}
-\frac{\int e^{iky}H\,d\mu_2}{\sqrt{M_2}}\right).
$$

All subsequent unmarked norms are in space-time Lebesgue measure.
By the exact first-moment identity of the Gaussian argument,
$\|M_1j\|_{L^2(n)}\le(1+2\delta)S$. Consequently

$$
\|J/\sqrt d\|\le PS,\qquad
\|G_0/\sqrt d\|\le FS,\qquad
\|B_0\|\le B\sqrt{(1+\delta)/a_-}\,S.
$$

For the mixed term, the second raw integral is bounded by
$R\sqrt{M_2}$ by Cauchy–Schwarz. Multiply the parenthesis by
$\sqrt{M_1}$, subtract the raw integrals and use

$$
|\sqrt{M_1}-\sqrt{M_2}|
\le |M_1-M_2|/(2\sqrt{1-\delta}).
$$

Since $\|M_1-M_2\|_{L^2(n)}\le\delta S$, this gives $\|H_0\|\le KS$.

Write $z=1/2+i\xi$, $\lambda=|z|^2$, $L=\lambda+\epsilon k^2$
with $\epsilon>0$. Itô's formula gives

$$
2\partial_t\widehat U=-L\widehat J-(dk^2+\gamma)\widehat U
+\epsilon k^2\widehat J-k^2\widehat G_0
+2ikz\sqrt d\,\widehat H_0+2ik\widehat B_0.
$$

The extra terms come from the factor drift, variance and covariation.
The coefficients are bounded by the hypotheses, so the stochastic
integrals are square integrable as in the Gaussian case. The initial
difference vanishes. For $\gamma>0$ put

$$
v=iz\widehat H_0+\frac{k}{2\sqrt d}
(\epsilon\widehat J-\widehat G_0),\qquad
w=ik\widehat B_0/\sqrt\gamma .
$$

The last four terms are $2k\sqrt d\,v+2\sqrt\gamma\,w$.
Testing with $\overline{\widehat U}$, complete the two squares
$|k\sqrt d\,\widehat U-v|^2$ and
$|\sqrt\gamma\,\widehat U-w|^2$. Integrate in time and divide
by $L$. Dropping the terminal square and integrating over $\xi$ gives

$$
\operatorname{Re}\int \overline U J\,dt\,dx
\le \|v/\sqrt L\|^2+\|w/\sqrt L\|^2\le\kappa S^2,
$$

$$
\kappa=
\left(K+\frac{\sqrt\epsilon P+F/\sqrt\epsilon}{2}\right)^2
+\frac{B^2(1+\delta)}{\gamma\epsilon a_-}.
$$

Here $|z|/\sqrt L\le 1$, $|k|/\sqrt L\le 1/\sqrt\epsilon$.
These inequalities and Plancherel ensure integrability of the costs.
The left hand side equals $\operatorname{Re}\int \bar u M_1j\,dn$.
The same first-moment identity bounds it below by
$\|u\|_{L^2(n)}^2-2\delta S^2$. Taking the supremum gives
$S^2\le(2\delta+\kappa)S^2$.

Choose $\epsilon=F/P$ if $F>0$, or sufficiently small positive
$\epsilon$ when $F=0$. Then take $\gamma$ large enough.
The strict condition forces $S=0$. The rational-frequency and
continuity arguments identify the one-time laws. For the weighted
past tests in the path-law argument the denominator is already common.
The price loss decreases from $2\delta$ to $\delta$ and the mixed
normalization correction disappears. The same constants thus suffice
for induction on cylinder events.

## Correlation arbitrarily close to one

For $\eta=\sqrt d$ and $\rho=\rho(t,x)$ we may take $g=0$ and $R=r$.
The binomial series for $\sqrt{1+(V-1)}$ has absolute coefficient sum
$2-\sqrt{1-\delta}$ after weighting the degree by $\delta$. Each power
has a spectral representation by convolution, with bound $\delta^n$
at degree $n$. Thus $h=r(2-\sqrt{1-\delta})$ suffices. The resulting
condition is

$$
2\delta+r^2
\left(2-\sqrt{1-\delta}+\frac{\delta}{2\sqrt{1-\delta}}\right)^2<1.
$$

For each fixed $r<1$ it holds for all sufficiently small $\delta$.
There is no uniform positive contrast allowance as $r$ tends to one.

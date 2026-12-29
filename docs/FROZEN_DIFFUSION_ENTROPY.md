# Generating the diffusive entropy inequality from the frozen SDE

This supplies a sufficient coefficient test for the functional inequality
in [critical absorption](CRITICAL_SPIKE_ABSORPTION.md). Freeze the
second candidate's actual conditional mean. Its reference diffusion
starts from a joint point and has generator
$L_t=b\cdot\nabla+\tfrac12 A:D^2$, with bounded drift and
$\lambda I\le A\le\Lambda I$. In the LSV notation, putting
$v=aV/n_2$, the entries are $A_{11}=v$, $A_{22}=s^2$,
$A_{12}=\rho s\sqrt v$ and the price drift is $-v/2$.

Assume smooth coefficients with bounded derivatives on positive
strips sufficient for classical backward solutions and Itô testing
there (e.g. smooth with all derivatives bounded on each strip).
Suppose with nonnegative functions $d,k$,
$$
 \partial_t A\ge-d(t)A,\qquad
 K(t)=d(t)+C_{\lambda,\Lambda}
 (\|\nabla b\|_\infty+\|D^2 A\|_\infty+
 \|\nabla A\|_\infty^2+\|b\|_\infty\|\nabla A\|_\infty)
 \le \theta/t+k(t)
$$
where $0\le\theta<1$, $k\in L^1$ and the constant is sufficiently
large in dimension two. Then
$$
 \operatorname{Ent}_{p_2(t)}(g^2)
 \le \frac{2\Lambda e^{\|k\|_1}}{1-\theta}
 t\int |\nabla g|^2 p_2(t).
$$
An integrable lower-side cost suffices for time variation. These
are extra inputs on the frozen diffusion, including its conditional
mean. They are not claimed for arbitrary measurable time targets.

## 1. A backward calculation and the time sign

Fix a terminal function $f$ smooth bounded with bounded derivatives
and bounded away from zero. Let $u=P_{s,t} f$, $h=\log u$,
$G=\nabla h^\top A\nabla h$. Write $\mathcal L=\partial_s+L_s$.
Then $\mathcal L h=-G/2$ and
$$
 \mathcal L(uG)/u=\mathcal L G+(A\nabla h)\cdot\nabla G .
$$
For $p=\nabla h$, $H=D^2 h$, the terms from
$2(Ap)\cdot\mathcal L p$ involving $\nabla G$ cancel exactly.
The remaining expression in index notation (summed indices) is
$$
 p^\top(\mathcal L A)p+\operatorname{tr}(AHAH)
 +2 A_{kl}(\partial_k A_{ij}) H_{il}p_j
 -2(Ap)_i(\partial_i b_j)p_j
 -(Ap)_i(\partial_i A_{kl})H_{kl}.
$$
In particular the time derivative enters with a plus sign. The
positive trace dominates $\lambda^2|H|^2$. Young absorbs the two
terms linear in $H$ at cost $C\|\nabla A\|_\infty^2|p|^2$.
The remaining terms yield $\mathcal L(uG)\ge-KuG$.
Taking expectation along the reference process on positive strips gives
$$
 E[uG](s)\le e^{\int_s^t K} E[(\nabla f)^\top A_t\nabla f/f](t).
$$

## 2. No backwards regularity at zero required

For clarity one must check that the initial entropy of $u$ vanishes.
The previous estimate also holds from every deterministic state at
$s>0$, by the same strip calculation. Thus
$\|\nabla u(s)\|_\infty^2\le C_f e^{\|k\|_1}(t/s)^\theta$.
Since the reference state has expected squared displacement $O(s)$
from the joint point, the variance of $u(s)$ along the law is
$O_t(s^{1-\theta})$. Its expectation is constant by the backward
equation. Boundedness and positivity give vanishing entropy.
Now $\mathcal L(u\log u)=uG/2$. Integrate from zero using
$\int_0^t(t/s)^\theta ds=t/(1-\theta)$ and take
$f=g^2+\epsilon$ followed by $\epsilon\downarrow0$.
Cutoffs and truncations extend the inequality to the smooth finite
energy functions used in the entropy argument by lower semicontinuity.

## 3. Consequence for entrance

This same inequality applied to $g=\sqrt{p_1/p_2}$ gives
$E(t)\le C tD(t)$ in the parent notation by uniform ellipticity.
After the critical absorption step, $E'+cD\le j_0(t)$ for some
integrable $j_0$ by the remaining exponential test. Hence
$E'+\delta E/t\le j_0(t)$ for some $\delta>0$.
It is sufficient for entrance that $\liminf_{t\downarrow0}t^\delta
E(t)=0$, in particular any logarithmic entropy growth suffices.
Indeed integrate with factor $t^\delta$ along that sequence to get
$E(t)\le\int_0^t |j_0|$, then apply the original Osgood estimate
to conclude. This alternative still requires control on growth,
not an automatic trace for arbitrary laws.

The coefficient test addresses the functional inequality only.
The weighted potential and any inverse-density assumption used for
unbounded spikes must still be justified. No Lean check is claimed.

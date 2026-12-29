# Joint Hellinger estimate without conditional transport

Use the SDE, positive-strip justifications and notation of
[weighted entropy entrance](WEIGHTED_ENTROPY_ENTRANCE.md).
Use either its joint Gaussian trace or the factor score hypothesis of
[one-score entrance](ONE_SCORE_ENTROPY_TRACE.md). Replace the
exponential test on $W$ as follows. As in the
[spatial spike criterion](HELLINGER_SCORE_SPIKES.md), take
$W\le W_0+W_1$ nonnegative and
$A(t)=\sup_{n\in\mathbb Z}\int_n^{n+1} W_1(t,x)dx\in L^2(0,T)$.
There is no assumed conditional transport or scalar price score bound.
Instead require for positive $j\in L^1(0,T)$
$$
 M(t)=\iint p_2\exp((W_0+A|\partial_x\log p_2|)/j(t))<\infty,
 \qquad j\log M\in L^1(0,T).
$$
Then path uniqueness holds. Only the reference joint law appears
as the integrating measure in this test. The potential itself
still depends on both laws.

## 1. Differentiate before taking the price marginal

Put $R=p_1/p_2$, $f=p_2(\sqrt R-1)^2$, $b=\iint f$ and
$D=\int q(Z+F)dx$ in the weighted entrance notation. Thus
$q d^2\le2\int f\,dy$ and $b\le2$. The exact identity is
$$
 f_x=f\,\partial_x\log p_2+
 p_2(\sqrt R-1)\sqrt R\,\partial_x\log R .
$$
The second term has space integral in absolute value at most
$K\sqrt{bD}$ by ellipticity and Cauchy–Schwarz. Apply the
unit-interval supremum estimate in price at each factor value,
then integrate in the factor. For any $\epsilon>0$,
$$
 \int q Wd^2dx\le
 \epsilon D+C_\epsilon(A+A^2)b+
 2\iint f(W_0+A|\partial_x\log p_2|).
$$
Indeed the supremum of $f$ on a unit interval is bounded by
its integral plus the integral of $|f_x|$ there. Finiteness of
the first score term follows independently from the next step.

## 2. Charge the change of measure to the same entropy

For $g=(\sqrt R-1)^2$, $\Psi(R)=R\log R-R+1$, one has
$g\le\Psi(R)$ and $g\log^+g\le C\Psi(R)$.
The first follows from $u\log u-u+1\ge0$ at $u=\sqrt R$.
For the second, $g>1$ requires $R>4$, where $g\le R$ and
$R\log R\le C\Psi(R)$. Thus $b\le E$ and Jensen against
$f/b$ gives, when $b>0$,
$$
 \iint f(W_0+A|\partial_x\log p_2|)
 \le j\left[CE+b\log(M/b)\right].
$$
Indeed apply concavity of log to the exponential divided by $g$
on its positive set. The integral vanishes at $b=0$.
After absorption in the parent inequality this yields
$$
 E'+cD\le a(t) E+Cj(t)b\log(2e/b),
 \qquad a=C(A+A^2+j+j\log M)\in L^1 .
$$
This needs no exponential moment of the reference score under
the other law.

## 3. Initial endpoint and closure

The last term is bounded by $C'j$. For the Gaussian trace, $E$
is bounded near zero as before. For the alternative factor score
trace put $G=E\exp(-\int_0^t a)$. Then
$G'+c' I/t\le C'j$ with $I$ the rescaled relative factor Fisher
information in the one-score note. Since $G\le E$, the same
logarithmic upper bound $G\le C+\log(C+2I)/2$ holds. The backward
integration of that note bounds $G$, hence $E$. In either case
$D$ is integrable near zero and the corresponding trace proof
gives $E(t_n)\to0$. Since $b\le\min(E,2)$, the displayed derivative
bound is of Osgood type near zero, with integrable coefficients.
This gives equality at every date and the fixed-mean restart
gives path uniqueness.

## 4. A check using only the reference density for the new score

For a joint point start suppose
$$
 \sqrt t\,|\partial_x\log p_2|
 \le C(1+|x-x_0|/\sqrt t+|y-y_0|/\sqrt t).
$$
The bounded SDE coefficients give uniform exponential moments of
the absolute rescaled coordinates under $p_2$ by the exponential
martingale inequality. If $A/\sqrt t$ is integrable, enlarge the
time scale of an exponential test on $W_0$ by adding $A/\sqrt t$
and doubling the result. Cauchy–Schwarz verifies the combined
test when the original exponential moments are uniformly bounded.
For $W_0=0$ take $j=1+A/\sqrt t$ directly.
The displayed gradient bound is an additional hypothesis, not
inferred from Gaussian density bounds. The result does not address
degenerate diffusion or unbounded contrast. No Lean check is claimed.

# Nonlinear factor drift, level-dependent noise and price feedback

[The variable boundary theorem](VARIABLE_BOUNDARY.md) removes the flat interval at zero.

This extends [the critical profile result](CRITICAL_PROFILE.md),
including its pairwise criterion, point price, target (H), unconditional
moment hypotheses and small, possibly nonmonotone multiplier perturbations.
The conclusion is equality of continuous path laws. Retain all other
assumptions but allow
$$
 d=y g(t,y),\qquad 2b=g_0(t)\nu(t)-2\theta(t)y+f(t,x,y),
 \qquad \rho=\rho(t,x,y).
$$
Here $g$ is bounded above and bounded away from zero,
$|\rho|\le\kappa<1$, $D=y\partial_y$, and $Dg,D\rho$ are bounded
weak derivatives in log level. For some fixed $a_*>0$, on $y<a_*$
assume $g=g_0(t)$ and $\rho=\rho_0(t,x)$. Keep $\nu_*>1$.
Assume $f,f_x,Df,Df_x$ bounded in absolute value by $C\sqrt y$,
with locally Lipschitz representatives in the differentiated
variables and weak derivatives. No smallness is imposed on these
bounds. A simple example is $f=\sqrt y\,\sin x\cos(\log y)$.
The threshold for profile perturbations may depend on the data.
This concerns uniqueness among solutions satisfying the comparison
assumptions, without an existence assertion for the example.

## Drift in the price primitives

For $U_j=R_j F$ the extra drift in twice its evolution is
$-y^{-1}K_j DU_j$ with
$$
 K_j u=f u-R_j(f_x u),\qquad
 K_j DU_j=D(K_j U_j)-K_j^{[1]}U_j ,
$$
where the superscript replaces $f$ by $Df$. This follows by writing
$F=(\partial_x+j)U_j$. At each level both operators have price
norm at most $C\sqrt y$ in $e^x dx$, also with the weights $W$
and $B^2$ of the cutoff proof for $j=\lambda$, by the polynomial
scale ratios. No variable weight is needed for $j=1$.

Use the notation of [the cutoff argument](CUTOFF_EULER.md).
In the first energy, integrate the displayed divergence against
$U_1$ and $(W-1)U_\lambda$ in log coordinates. Since $|DW|\le2W$,
the error is bounded by
$$
 C\sqrt{E_1}\sqrt{D_1^{\rm cost}+M+E_1}.
$$
Indeed the $K$ terms in log norm have a factor $\sqrt y$ converting
the squared input norm to physical measure. The missing unweighted
derivative of $U_\lambda$ is controlled at each level by that of
$U_1$. Thus only arbitrarily small fractions of the reserves are
spent. This divergence form also works before gradient finiteness.

For either transformed test with $k=1$ and $C_*=B$ (second cutoff
energy), or $k>1$ and $C_*=1$ (linear restart), put
$G=TU_j$, $Z=C_* y^{-k}G$. Moving $y^{-1}$ past $T$ gives
$I-p A_{p-1}$ acting on the divergence and its remainder.
Conjugation by $y^{-k}$ changes $D$ to $D+k$ and the kernel rate
to $p-1+k$. The two inputs $C_* y^{-k} K_j^{[i]}U_j$, $i=0,1$,
have squared log norms at most $C E_1$ in the cutoff test and
$C\int e^x Z^2 dx\,dy$ at restart. For the latter use the inverse
of $T$ with shift $k-1/2>0$. Thus the cutoff cost is bounded by
$C\sqrt{E_1}\sqrt{D_2+M+E_1}$, and at restart by the square root
of the physical energy times the log first-order norm. These bounds
allow absorption by Young, also for localized tests.

## First comparison with varying noise

Write $g=g_0+\gamma$. In the cumulative equation the extra diffusion
is $y^{-1}D(\gamma DU_j)$. The density is the level derivative of the
cumulative, and integrating its second-order equation once gives
this divergence expression. In the first energy this replaces $g_0$ by
$g$ in the principal derivative cost. Indeed after integrating by
parts the new term is $-\int \gamma DU_j D(w_j U_j)$,
$w_1=1,w_\lambda=W-1$, with the exponential price measure understood.
In terms of $Z_1=\sqrt W U_\lambda$ the leading product has coefficient
$1-W^{-1}$. All other products contain an undifferentiated $Z_1$
and are supported on $y\ge a_*$. They cost an arbitrary derivative
fraction and $C E_1$ by the unweighted derivative comparison and
$dr\le dy/a_*$. The positive first potential from the constant part
is retained. Price contraction at each level is unchanged because
$g$ is price independent.

Use $\rho\sqrt g$ in the first mixed identity. The leading derivative
uses the new cost and the same correlation gap. Derivatives of this
coefficient are bounded and supported above $a_*$, where the test
has log norm bounded by $C\sqrt{E_1}$. Thus they cost an arbitrary
pressure fraction plus $C E_1$. The old profile derivative estimate
and measure bounds persist. Choose the second cutoff strictly below
$a_*$. All past convolutions in this test see the original noise
coefficients. The nonlinear comparison therefore closes as before.

## Linear restart with varying noise

Let $j=1$, $k>1$ as in the Euler proof, $s=k-1$, $Z=y^{-k}G$.
In the linear factor reserve replace only the coefficient of
$Z_r^2$ by $g$ and keep the potential $g_0(k-1)(\nu-k)$.
To verify this, use $DU_1=(D+p)G$. The added log operator on $Z$ is
$$
 (I-p A_{p-1+k})(D+k)[\gamma(D+k+p)Z].
$$
The local leading term paired with $Z$ is $-\int\gamma Z_r^2$.
All other terms cost an arbitrarily small derivative fraction plus
a multiple of physical energy. For the nonlocal part use
$A_{p-1+k}(D+k)=I+(1-p)A_{p-1+k}$ and past support above $a_*$.
For preliminary gradient bounds one can also write
$\gamma Z_r=D(\gamma Z)-(D\gamma)Z$ in the convolution and use
$A_c D=I-c A_c$. The local undifferentiated coefficient times
$Z_r$ can likewise be written in divergence form, leaving the full
uniformly elliptic local derivative term. This avoids any assumption
of global derivative integrability at this stage.

For the mixed term set $h=\rho\sqrt g$, $h_0=\rho_0\sqrt{g_0}$.
Then $T(h DF)=h DH+[T,h]DF$ with $H=TF$. The commutator is
$$
 -p\{p(h-h_0)A_pF-p A_p((h-h_0)F)-A_p((Dh)F)\}.
$$
This follows by integrating $A_p h DF$ once. After multiplication
by $y^{-s}$ its log norm is bounded by $C\|y^{-s}H\|_2$ using
the bounded inverse with shift $s$. It vanishes below $a_*$.
Consequently its pairing costs $C X_2$ times the square root of
physical energy, since the price adjoint test has that bound in
log norm above $a_*$. The derivative of $h$ in the principal
integration by parts has the same cost.

For the remaining principal term put $Z_*=\mathcal D_x^\dagger Z$.
Expand $\int g|-D Z_*+s Z_*|^2$. The derivative part contracts in
the new derivative norm, the cross term is $s\int(Dg) Z_*^2$,
and replacing $g$ by $g_0$ in the potential costs only physical
energy. Thus $s^2\le(k-1)(\nu-k)$ still gives the same principal
mixed estimate up to lower-order terms. For the multiplier perturbation
replace $b_*$ in the restart mixed error of the profile proof by
$h b_*$. Its sup norm and log derivative $L^2$ norm remain small
since $\|b_*\|_2\le C\varepsilon$ by convolution.
All errors therefore fit the strict gaps after choosing the profile
size small. The price comparison, initial trace and cylinder induction
are unchanged. This establishes path equality under the stated
additional assumptions, not under general HLC.

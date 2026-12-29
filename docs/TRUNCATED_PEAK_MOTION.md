# Truncated motion of variance peaks

Use the autonomous setting of [BV paths](VARIANCE_BV_PATHS.md).
Write $H=s/L$, $D=s/L^\alpha$ and $\theta=H^2/D^2$ on a dyadic
shell $[L,2L]$ with $L\ge1$, using the usual compact modification.
Assume the shells considered satisfy
$$
 s^{-\kappa}D=o(\theta),\qquad\text{equivalently}\qquad
 s^{1-\kappa}L^{2-3\alpha}=o(1). \tag{1}
$$
This holds on all fixed polynomial windows for $\alpha\ge2/3$.
Let $E$ be any measurable subset of good peak dates of height $d$
in the slab and $l(t)$ a choice of peak on these dates. Define
$$
 T_\delta=\sup_{t_1<\cdots<t_m,\ t_i\in E}
 \sum_{i<m}(|l(t_{i+1})-l(t_i)|-\delta)_+ .
$$
There is a constant $c_d>0$ such that for
$\delta=c_d s^\kappa\theta$,
$$
 |E|/s\le C_d s^{1-\kappa}L^{1-2\alpha}(1+T_\delta/L). \tag{2}
$$
This recovers the power of the inward path estimate with arbitrary
reversals, even when ordinary variation is infinite. The additional
range condition (1) is essential to the argument. The good dates
are common to the shells of each fixed polynomial window, outside
a vanishing slab fraction.

## 1. Transfer to a nearby fixed threshold

At a good peak $t$, short persistence from
[variance peak persistence](VARIANCE_PEAK_PERSISTENCE.md) gives
$v\ge c'_d$ at the peak threshold through the last half of
$[t,t+H^2]$. Only the starting equicontinuity and Gaussian bounds
are needed here. Since $k\ge c/D^2$, the integral of $kv$ there
is at least $c''_d\theta$. At every fixed threshold in the shell
on this interval, $k\le C/H^2$ by the starting scalar ratio
and short convolution bound. The sharper excess identities give
$$
 |N-n|\le C s^{-\kappa}D,\qquad
 |N_t-kv/n|\le C s^{-\kappa}Dk .
$$
Indeed $U\le CD$, $g/k\le CD$ by the scalar power tail and
$1/k\le CD^2$. Thus at the peak threshold $n$ increases by
at least $c'''_d\theta$ by (1). By spatial Lipschitz continuity
at both endpoints at least half this increase holds at every
threshold within $2\delta$ for sufficiently small fixed $c_d$.
Applying the excess estimates in reverse shows
$$
 \int_t^{t+H^2}k(u,z)v(u,z)\,du\ge c''''_d\theta
 \quad\text{if }|z-l(t)|\le2\delta
$$
for $z$ in the shell. No assertion about instantaneous variance
at this displaced threshold is needed.

## 2. Choosing intervals before constructing the staircase

Choose a maximal finite collection of dates in $E$ separated by
at least $H^2$. Such a collection exists by the finite packing
bound on the slab. If its size is $m$, then $|E|\le2mH^2$ and
the corresponding forward intervals have disjoint interiors.
Order the dates increasingly. Set the first staircase position
to the first selected price. At a subsequent selected date switch
to its price only if the distance from the current position exceeds
$2\delta$. Otherwise keep the position. Each jump has size at most
twice its contribution to truncated variation along the subsequence
of reset dates, including the first date. Hence the sum of jump
sizes is at most $2T_\delta$ and the jump count at most
$T_\delta/\delta$. The position is constant on every selected
forward interval up to endpoints. All resets are at good dates.

Extend the staircase from $s$ to $2s+H^2$. Section 2 of BV paths
applies on this slightly enlarged slab: the log excess jump cost
is at most $C T_\delta/H$ and $\int g\le C(L+T_\delta)$.
The reset cost for $U$ is at most $CD T_\delta/\delta$,
and for $N$ at most $Cs^{-\kappa}(T_\delta+D T_\delta/\delta)$.
By (1), $D/\delta=o(1)$. Including the endpoints gives
$$
 c_d' m\theta \le \int kv\le C_d s^{-\kappa}(L+T_\delta).
$$
Multiply by $2H^2/(s\theta)=2D^2/s$ to obtain (2).

## 3. Consequence

If a nonzero difference persists and $\alpha\ge2/3$, the selection
argument of BV paths gives a fixed height and polynomial window on
which every choice of peaks along the obstructed slabs satisfies
$$
 \sum_{\rm rays,shells} L^{-2\alpha} T_{\delta(L)}
 \ge c s^{-(1-\kappa)} .
$$
Here the no-jump terms are negligible by geometric summation.
Tiny oscillations below the tracking tolerance cannot by themselves
account for the obstruction. This is still a necessary condition
only. The model has not been shown to forbid repeated macroscopic
resets. This proof is analytical and has not been checked in Lean.

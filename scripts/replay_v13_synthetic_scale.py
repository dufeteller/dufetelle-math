#!/usr/bin/env python3
"""Replay the synthetic two-fixing refinement experiment of Recalibration LSV V13.

SciPy finds the candidate bases. Fractions check the upper certificates,
and python-flint reconstructs the primal bases over the rationals.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json

import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from flint import fmpq_mat

F = 4400
D = (Q(99, 100), Q(98, 100))
SPOTS = tuple(range(3600, 5201, 20))
SHOCKS = tuple(range(-400, 401, 20))
EPS = Q(1, 1_000_000)
TERMINAL_CAP = Q(4)

def quotes(refinement):
    strikes = [Q(3900) + Q(100, 2**refinement) * j for j in range(10 * 2**refinement + 1)]
    marginals = [Counter(SPOTS), Counter(x + dx for x, dx in product(SPOTS, SHOCKS))]
    bands = []
    for discount, marginal in zip(D, marginals):
        margin = Q(1, 4 * F) / discount
        count = sum(marginal.values())
        bands.append([
            (mid - margin, mid + margin)
            for k in strikes
            for mid in [sum(max(0, k - x) * mass for x, mass in marginal.items()) / (count * F)]
        ])
    return strikes, bands

def build(strikes, bands, physical):
    """Exact row data. Each row stores its two endpoints and sparse coefficients."""
    first = sorted({Q(0), Q(1), *(k / F for k in strikes)})
    last = sorted({Q(0), Q(9, 10), *(k / F for k in strikes)})
    G, J = len(first), len(last)
    rows = []
    cols = (
        [('mass', i) for i in range(G)] +
        [('moment', i) for i in range(G)] +
        [('last', j, b) for j, b in product(range(J), range(2))] +
        [('path', h, i, j, b) for h, i, j, b in product(range(2), range(G), range(J), range(2))]
    )
    idx = {c: i for i, c in enumerate(cols)}
    objective = [Q(0)] * len(cols)
    mass = {}
    moment = {}
    for j, b in product(range(J), range(2)):
        key = (j, b)
        mass[key] = 0 if (b and j == J - 1 and not physical) else 1
        moment[key] = (last[j] if b == 0 else
                       last[j + 1] - (EPS if physical else 0) if j < J - 1 else
                       TERMINAL_CAP if physical else 1)
    def row(key, entries, lo=None, hi=None):
        coeff = {idx[col]: Q(val) for col, val in entries.items() if val}
        rows.append((key, coeff, lo, hi))
    row(('normalize', 0), {('mass', i): 1 for i in range(G)}, Q(1), Q(1))
    row(('normalize', 1), {('moment', i): 1 for i in range(G)}, Q(1), Q(1))
    for i, lo in enumerate(first):
        row(('firstBox', i, 0), {('mass', i): lo, ('moment', i): -1}, hi=Q(0))
        if i < G - 1:
            hi = first[i + 1] - (EPS if physical else 0)
            row(('firstBox', i, 1), {('mass', i): -hi, ('moment', i): 1}, hi=Q(0))
    for k_idx, (k_raw, (lo, hi)) in enumerate(zip(strikes, bands[0])):
        k = k_raw / F
        terms = {('mass', i): k for i, x in enumerate(first) if x < k}
        terms.update({('moment', i): -1 for i, x in enumerate(first) if x < k})
        row(('put', 0, k_idx), terms, lo, hi)
    for k_idx, (k_raw, (lo, hi)) in enumerate(zip(strikes, bands[1])):
        k = k_raw / F
        terms = {('last', j, b): k * mass[j, b] - moment[j, b]
                 for j, b in product(range(J), range(2)) if last[j] < k}
        row(('put', 1, k_idx), terms, lo, hi)
    for h in range(2):
        for j, b in product(range(J), range(2)):
            a = {('path', h, i, j, b): 1 for i in range(G)}
            a['last', j, b] = -1
            row(('lastLink', h, j, b), a, Q(0), Q(0))
        for i, x in enumerate(first):
            for m, attr in ((0, mass), (1, moment)):
                a = {('path', h, i, j, b): attr[j, b] for j, b in product(range(J), range(2))}
                a['moment' if m else 'mass', i] = -1
                row(('firstLink', h, i, m), a, Q(0), Q(0))
            for j, b in product(range(J), range(2)):
                p = (Q(26, 25) * D[0] * mass[j, b] if x >= 1 else
                     Q(27, 25) * D[1] * mass[j, b] if last[j] >= Q(9, 10) else
                     D[1] * moment[j, b])
                objective[idx['path', h, i, j, b]] = -p if h else p
    return cols, rows, objective, moment

def solve_float(cols, rows, objective, method):
    eq, ub = [], []
    eqb, ubb = [], []
    eqids, ubids = [], []
    for k, (_, entries, lo, hi) in enumerate(rows):
        if lo == hi:
            eq.append(entries)
            eqb.append(lo)
            eqids.append(k)
        else:
            if hi is not None:
                ub.append(entries)
                ubb.append(hi)
                ubids.append((k, 1))
            if lo is not None:
                ub.append({i: -v for i, v in entries.items()})
                ubb.append(-lo)
                ubids.append((k, -1))
    def sparse(table):
        jj, vals, offsets = [], [], [0]
        for row in table:
            jj.extend(row)
            vals.extend(map(float, row.values()))
            offsets.append(len(jj))
        return csr_matrix((np.array(vals), np.array(jj), np.array(offsets)),
                          shape=(len(table), len(cols)))
    aeq, aub = sparse(eq), sparse(ub)
    result = linprog(-np.array(objective, dtype=float), A_ub=aub, b_ub=np.array(ubb, dtype=float),
                     A_eq=aeq, b_eq=np.array(eqb, dtype=float), method=method,
                     options={"dual_feasibility_tolerance": 1e-10, "primal_feasibility_tolerance": 1e-10})
    if not result.success:
        raise ValueError(result.message)
    return result, eqids, ubids, aeq, aub

def exact_upper(rows, objective, result, eqids, ubids):
    rounding = 10**12
    multipliers = [Q(0)] * len(rows)
    for i, v in zip(eqids, result.eqlin.marginals):
        multipliers[i] = Q(round(-v * rounding), rounding)
    for (i, sign), v in zip(ubids, result.ineqlin.marginals):
        multipliers[i] += max(Q(0), Q(round(-v * rounding), rounding)) * sign
    leftover = list(objective)
    cost = Q(0)
    for (_, entries, lo, hi), mu in zip(rows, multipliers):
        if mu:
            cap = hi if mu > 0 else lo
            if cap is None:
                raise ValueError("Invalid dual endpoint")
            cost += cap * mu
            for j, q in entries.items():
                leftover[j] -= mu * q
    residual = max(0, max(leftover))
    return cost + 8 * residual, residual, multipliers

def exact_primal(rows, objective, result, eqids, ubids, aeq, aub):
    support = np.flatnonzero(result.x > 1e-10).tolist()
    binding = [i for i, v in enumerate(result.ineqlin.residual) if abs(v) < 1e-11]
    blocks = np.concatenate([aeq[:, support].toarray(), aub[binding, :][:, support].toarray()])
    _, rank, piv = qr(blocks.T, mode="economic", pivoting=True)
    if np.min(abs(np.diag(rank))) < 1e-11:
        raise ValueError(f"Degenerate chosen basis {len(support)}, {np.min(abs(np.diag(rank)))}")
    active_rows = []
    targets = []
    for p in piv[:len(support)]:
        if p < len(eqids):
            k, sign = eqids[p], 1
        else:
            k, sign = ubids[binding[p - len(eqids)]]
        row = rows[k]
        active_rows.append(row[1])
        targets.append(row[3] if sign > 0 else row[2])
    left = fmpq_mat([[str(entries.get(j, 0)) for j in support] for entries in active_rows])
    right = fmpq_mat([[str(x)] for x in targets])
    basis = left.solve(right)
    primal = {j: Q(str(basis[i, 0])) for i, j in enumerate(support)}
    if any(x < 0 for x in primal.values()):
        raise ValueError("Reconstructed primal has a negative mass")
    for key, entries, lo, hi in rows:
        value = sum(q * primal.get(j, 0) for j, q in entries.items())
        if ((lo is not None and value < lo) or (hi is not None and value > hi)):
            raise ValueError(f"Infeasible reconstructed primal at {key}, {float(value)}, {lo}, {hi}")
    return sum(q * objective[i] for i, q in primal.items()), primal

def check_physical_prices(cols, primal, terminal):
    """Compute the direct path payoffs using the actual inclusive decisions."""
    amounts = {cols[i]: amount for i, amount in primal.items()}
    prices = [Q(0), Q(0)]
    for coordinate, mass in amounts.items():
        if coordinate[0] != "path" or not mass:
            continue
        _, model, i, j, side = coordinate
        first = amounts.get(("moment", i), 0) / amounts["mass", i]
        last = terminal[j, side]
        if first >= 1:
            payoff = Q(26, 25) * D[0]
        elif last >= Q(9, 10):
            payoff = Q(27, 25) * D[1]
        else:
            payoff = D[1] * last
        prices[model] += mass * payoff
    return prices[0] - prices[1]

def run(refinement, label):
    ks, bands = quotes(refinement)
    cols, rows, obj, _ = build(ks, bands, physical=False)
    methods = {"simplex": "highs-ds", "interior": "highs-ipm"}
    method = methods[label]
    result, eqids, ubids, _, _ = solve_float(cols, rows, obj, method)
    upper, residual, multipliers = exact_upper(rows, obj, result, eqids, ubids)
    print(f"{len(ks):2} {label:8} {len(cols):5}x{len(rows):3}  upper {float(upper)*1e4:.8f} bp", flush=True)
    colsI, rowsI, objI, moment = build(ks, bands, physical=True)
    while True:
        resultI, eqidsI, ubidsI, aeqI, aubI = solve_float(colsI, rowsI, objI, method)
        try:
            lower, primal = exact_primal(rowsI, objI, resultI, eqidsI, ubidsI, aeqI, aubI)
            break
        except (ValueError, ZeroDivisionError) as exc:
            if method == "highs-ds":
                raise
            print(f"Exact primal reconstruction rejected: {exc}. Trying simplex.", flush=True)
            method = "highs-ds"
    if check_physical_prices(colsI, primal, moment) != lower:
        raise ValueError("Physical threshold values disagree with the primal objective")
    gap = upper - lower
    print(f"lower {float(lower)*1e4:.8f} bp, gap {float(gap)*1e4:.8f} bp, support {len(primal)}", flush=True)
    if not 0 <= gap <= Q(1, 100_000):
        raise ValueError(f"Exact gap outside the stated target: {gap}")
    data = {
        "refinement": refinement,
        "algorithm": label,
        "primal_algorithm": next(name for name, solver in methods.items() if solver == method),
        "variables": len(cols),
        "rows": len(rows),
        "upper": str(upper),
        "lower": str(lower),
        "residual": str(residual),
        "dual": [[key, str(mu)] for (key, *_), mu in zip(rows, multipliers) if mu],
        "primal": [[colsI[i], str(v)] for i, v in primal.items() if v],
        "terminal": [[list(k), str(m)] for k, m in moment.items()],
    }
    return data

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refinement", type=int, choices=range(4), action="append",
                        help="0, 1, 2, 3 select 11, 21, 41, 81 strikes per fixing")
    parser.add_argument("--solver", choices=("simplex", "interior"), action="append")
    parser.add_argument("--output-dir", type=Path, help="Optional directory for exact JSON certificates")
    options = parser.parse_args()
    if options.output_dir is not None:
        options.output_dir.mkdir(parents=True, exist_ok=True)
    for r in options.refinement or range(4):
        for algorithm in options.solver or ("simplex", "interior"):
            data = run(r, algorithm)
            if options.output_dir is not None:
                output = options.output_dir / f"v13-synthetic-scale-{r}-{algorithm}.json"
                output.write_text(json.dumps(data, indent=2) + "\n")

if __name__ == "__main__":
    main()

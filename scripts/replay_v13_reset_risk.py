#!/usr/bin/env python3
"""Recompute the disclosed reference prices and risks in V13 §§49.2–49.3."""

import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
import json
from math import comb, factorial
from pathlib import Path

from flint import acb, acb_series, arb, arb_series

from replay_v13_surface_jets import (
    I, TAYLOR_ORDER, Y0, affine_log_and_load, certify_real_frequency_branches,
    derivative_majorant, dyadic, enclose_fibre_cell, exact, fibre_coefficients,
    fibre_derivative, horizon, kappa, nu, rho, theta, xi,
)

H = arb(1)/252
SHORT_RESET_ORDER = 6


def functional_jet(x, q):
    X = arb_series([x, 1], prec=SHORT_RESET_ORDER+1)
    weight = q[0]**2*q[2]/q[1]**2
    market = exact('0.045')*(1-exact('0.18')*(6*X).sin()+exact('0.08')*(10*X).cos())
    directions = (exact('0.006'), exact('0.008')*(6*X).sin(),
                  exact('0.006')*((8*X).cos()-1))
    curvature = [3*a*b*weight for a, b in combinations_with_replacement(directions, 2)]
    return [3*market**2*weight, *(6*market*d*weight for d in directions), *curvature]


def short_reset_cell(work):
    index, bounds = work
    node = Fraction(index, 100)
    coeffs = fibre_coefficients(exact(node), TAYLOR_ORDER)
    bounds = list(map(exact, bounds))
    left = max(Fraction(-12, 100), node-Fraction(1, 200))
    right = min(Fraction(12, 100), node+Fraction(1, 200))
    pending = [(left, right, 0)]
    integrals = [arb(0)]*10
    count = 0
    while pending:
        lo, hi, level = pending.pop()
        midpoint = (lo+hi)/2
        radius = exact((hi-lo)/2)
        offset = exact(midpoint-node)
        spread = arb(0, radius.upper())
        q_mid = [enclose_fibre_cell(c, offset, b, SHORT_RESET_ORDER)
                 for c, b in zip(coeffs, bounds, strict=True)]
        q_band = [enclose_fibre_cell(c, offset+spread, b, SHORT_RESET_ORDER)
                  for c, b in zip(coeffs, bounds, strict=True)]
        if q_mid[1][0] > 0 and q_band[1][0] > 0:
            centre = functional_jet(exact(midpoint), q_mid)
            enclosure = functional_jet(exact(midpoint)+spread, q_band)
            integral = [
                sum(2*radius**(k+1)*p[k]/(k+1) for k in (0, 2, 4))+2*radius**7*q[6]/7
                for p, q in zip(centre, enclosure, strict=True)
            ]
        else:
            integral = []
        if integral and all(v.is_finite() and v.rad() < exact('1e-11')*exact(hi-lo)*100 for v in integral):
            count += 1
            integrals = [prev+value for prev, value in zip(integrals, integral, strict=True)]
        elif level < 10:
            pending.extend(((lo, midpoint, level+1), (midpoint, hi, level+1)))
        else:
            raise ArithmeticError(f'Unresolved integration cell {lo}, {hi}')
    return count, [(dyadic(v.lower()), dyadic(v.upper())) for v in integrals]


def short_reset(workers, panels):
    subpanels = [(a+(b-a)*i/8, a+(b-a)*(i+1)/8) for a, b in panels for i in range(8)]
    bounds = [dyadic(derivative_majorant(j, TAYLOR_ORDER+1, subpanels)) for j in range(4)]
    total = [(Fraction(0), Fraction(0))]*10
    count = 0
    jobs = ((i, bounds) for i in range(-12, 13))
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for cells, data in pool.map(short_reset_cell, jobs):
            total = [(a+c, b+d) for (a, b), (c, d) in zip(total, data, strict=True)]
            count += cells
    values = [exact((a+b)/2)+arb(0, exact((b-a)/2).upper()) for a, b in total]
    expected = ('0.00893586', '0.00229431', '0.00042191', '-0.00031166')
    if not all(abs(v-exact(w)) < exact('5e-9') for v, w in zip(values[:4], expected, strict=True)):
        raise ArithmeticError('Could not verify the published short-reset price and risk rounding')
    print('Short-reset coefficient and directions:', *values[:4], flush=True)
    return {'cells': count, 'coefficient': str(values[0]), 'directional_risks': list(map(str, values[1:4])),
            'quadratic_matrix_upper_triangle': list(map(str, values[4:]))}


@lru_cache(maxsize=None)
def marked_moment(freq, j):
    log_phi, decay, divided, denominator = affine_log_and_load(I*freq, True)
    alpha = 4*decay/denominator**2
    beta = xi**2*divided/denominator
    derivatives = [factorial(i-1)*nu*beta**i+factorial(i)*Y0*alpha*beta**(i-1)
                   for i in range(1, j+1)]
    moments = [log_phi.exp()]
    for n in range(1, j+1):
        moments.append(sum(comb(n-1, k)*moments[n-1-k]*derivatives[k] for k in range(n)))
    return moments[-1]


@lru_cache(maxsize=None)
def variance_moment_budget(j):
    return variance_moment_budget(j-1)*(theta+(j-1)*xi**2/(2*kappa)) if j else arb(1)


def leverage_fourier(u, w, unit):
    first = {-1: (u+I*w)/2, 0: unit, 1: (u-I*w)/2}
    square = {d: sum(first[i]*first[d-i] for i in first if d-i in first) for d in range(-2, 3)}
    return first, square


def generator_step(current, freq, first, square):
    result = defaultdict(lambda: 0)
    for (m, j), weight in current.items():
        z = I*(freq+3*m)
        diagonal = (z*z-z)/2*weight
        mixed = j*rho*xi*z*weight
        for d, coefficient in square.items():
            result[m+d, j+1] += diagonal*coefficient
        if j:
            for d, coefficient in first.items():
                result[m+d, j] += mixed*coefficient
            result[m, j] -= j*kappa*weight
            result[m, j-1] += j*(kappa*theta+(j-1)*xi**2/2)*weight
    return result


def path_derivative_budget(u, w):
    amplitude = abs(u)+abs(w)
    lower, upper = 1-amplitude, 1+amplitude
    alpha = upper*6*amplitude
    denominator = 1-4*alpha*H*xi**2/(2*kappa)
    if not lower > 0 or not denominator > 0:
        raise ArithmeticError('The Lamperti variation budget has no positive denominator')
    exponential = denominator**(-nu/4)
    moment = H*variance_moment_budget(4)**(arb(1)/4)
    return upper*exponential*(upper/lower**2*(8*(H*variance_moment_budget(2).sqrt()).sqrt()
                                            +(upper+3*amplitude)*moment/2)+2*moment)


def dynkin(u, w, freq, order, direction=None):
    if direction:
        U = acb_series([acb(u), int(direction == 'u')], prec=2)
        W = acb_series([acb(w), int(direction == 'w')], prec=2)
        unit = acb_series([1], prec=2)
        variation = path_derivative_budget(u, w)
    else:
        U, W, unit = u, w, acb(1)
    first, square = leverage_fourier(U, W, unit)
    current = {(0, 0): unit}
    value = 0
    for degree in range(order):
        expectation = sum(weight*marked_moment(3*m, j) for (m, j), weight in current.items())
        value += H**degree/factorial(degree)*expectation
        current = generator_step(current, freq, first, square)
    if direction:
        source = sum(abs(weight[1])*variance_moment_budget(j) +
                     abs(weight[0])*abs(freq+3*m)*variance_moment_budget(2*j).sqrt()*variation
                     for (m, j), weight in current.items())
        value = value[1]
    else:
        source = sum(abs(weight)*variance_moment_budget(j) for (_, j), weight in current.items())
    remainder = (H**order/factorial(order)*source).upper()
    return value.real, remainder


def affine_reset(freq):
    z = I*freq
    log_value, _, divided, denominator = affine_log_and_load(z, True, duration=H)
    terminal_variance = z*(z-1)*divided/denominator
    a = log_value-Y0*terminal_variance
    alpha = (-kappa*horizon).exp()
    beta = (1-alpha)*xi**2/(2*kappa)
    return (a-nu*(1-beta*terminal_variance).log(analytic=True)+
            Y0*alpha*terminal_variance/(1-beta*terminal_variance)).exp().real


def from_market(variances, ratios):
    roots = [(a*r).sqrt() for a, r in zip(variances, ratios, strict=True)]
    c, s = exact('0.30').cos(), exact('0.30').sin()
    return (roots[0]+roots[1]-2)/(2*c), (roots[1]-roots[0])/(2*s), roots


def coupon(u, w, order, direction=None):
    first, first_error = dynkin(u, w, 8, order, direction)
    second, second_error = dynkin(u, w, 16, order, direction)
    base = arb(0) if direction else arb(3)/8
    error = (first_error/2+second_error/8).upper()
    return base-first/2+second/8+arb(0, error), error


def polynomial_absolute_bound(u, w, order):
    first, square = leverage_fourier(u, w, acb(1))
    # Both signs implement the holomorphic extension of the real coupon polynomial.
    weights = {8: -arb(1)/4, -8: -arb(1)/4, 16: arb(1)/16, -16: arb(1)/16}
    states = {f: {(0, 0): acb(1)} for f in weights}
    total = arb(0)
    for degree in range(1, order):
        combined = defaultdict(acb)
        for freq in weights:
            states[freq] = generator_step(states[freq], freq, first, square)
            for key, value in states[freq].items():
                combined[key] += weights[freq]*value
        total += H**degree/factorial(degree)*sum(
            abs(weight)*variance_moment_budget(j) for (_, j), weight in combined.items())
    return total.upper()


def central_difference(variances, ratios, direction, order):
    step = exact('0.0000005')
    radius = exact('0.003')
    if not step < radius or not radius < variances[direction]:
        raise ArithmeticError('The market square-root branch is not certified on the Cauchy disk')
    u, w, _ = from_market(variances, ratios)
    c, s = exact('0.30').cos(), exact('0.30').sin()
    shift = ratios[direction].sqrt()*radius/variances[direction].sqrt()
    ur, wr = (shift/(2*c)).upper(), (shift/(2*s)).upper()
    complex_u = acb(u+arb(0, ur), arb(0, ur))
    complex_w = acb(w+arb(0, wr), arb(0, wr))
    M = polynomial_absolute_bound(complex_u, complex_w, order)
    polynomial_bias = M*step**2/(radius**3*(1-(step/radius)**2))

    segment = list(variances)
    segment[direction] += arb(0, step.upper())
    u_segment, w_segment, roots = from_market(segment, ratios)
    _, remainder_u = coupon(u_segment, w_segment, order, 'u')
    _, remainder_w = coupon(u_segment, w_segment, order, 'w')
    remainder_bias = 2*ratios[direction]*(remainder_u/c+remainder_w/s)/(4*roots[direction])

    bumped_prices = []
    for sign in (1, -1):
        bumped = list(variances)
        bumped[direction] += sign*step
        u_bump, w_bump, _ = from_market(bumped, ratios)
        value, _ = coupon(u_bump, w_bump, 14)
        if not value.rad() < exact('1e-14'):
            raise ArithmeticError('The bumped price exceeds its error budget')
        bumped_prices.append(value)
    difference = (bumped_prices[0]-bumped_prices[1])/(2*step)
    result = difference+arb(0, (polynomial_bias+remainder_bias).upper())
    return result, bumped_prices


def positive_horizon_reset():
    ks = (exact('-0.1'), exact('0.1'))
    variances = list(map(exact, ('0.0694', '0.01915')))
    ratios = [fibre_derivative(x, 0, 0)/fibre_derivative(x, 1, 0) for x in ks]
    u, w, roots = from_market(variances, ratios)
    if not abs(u)+abs(w) < 1:
        raise ArithmeticError('The calibrated leverage leaves the positive region')
    price, _ = coupon(u, w, 10)
    if not abs(price-exact('0.00006530743')) < exact('5e-12'):
        raise ArithmeticError('Could not verify the published reset coupon rounding')
    affine = arb(3)/8-affine_reset(8)/2+affine_reset(16)/8
    baseline, _ = coupon(arb(0), arb(0), 10)
    if not affine.overlaps(baseline):
        raise ArithmeticError('The affine and generator reset enclosures disagree')

    c, s = exact('0.30').cos(), exact('0.30').sin()
    du, _ = coupon(u, w, 16, 'u')
    dw, _ = coupon(u, w, 16, 'w')
    risks = [r*(du/c+sign*dw/s)/(4*l) for r, l, sign in zip(ratios, roots, (-1, 1), strict=True)]
    shown = ('0.0021754727', '-0.0030165218')
    if not all(abs(v-exact(published)) < exact('5e-11') for v, published in zip(risks, shown, strict=True)):
        raise ArithmeticError('Could not verify the published reset risk rounding')

    differences = []
    for direction, risk in enumerate(risks):
        value, bumped = central_difference(variances, ratios, direction, 12)
        if not value.overlaps(risk) or not value.rad() < exact('1.6e-7'):
            raise ArithmeticError(f'Unverified central difference in direction {direction}')
        differences.append({'estimate': str(value.mid()), 'radius': str(value.rad()),
                            'bumped_prices': list(map(str, bumped))})
    print('Positive-horizon reset:', price, 'risks:', *risks, flush=True)
    return {'parameters': list(map(str, (u, w))), 'coupon': str(price), 'risks': list(map(str, risks)),
            'affine_baseline': str(affine), 'generator_baseline': str(baseline),
            'central_differences': differences}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--short-term', action='store_true', help='only verify the leading reset coefficient')
    modes.add_argument('--positive-horizon', action='store_true', help='only verify the positive-horizon reset')
    parser.add_argument('--workers', type=int, default=2, help='parallel workers for the short-term quadrature')
    parser.add_argument('--report', type=Path, help='save the certified enclosures as JSON')
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('--workers must be positive')
    panels = certify_real_frequency_branches()
    report = {}
    if not args.short_term:
        report['positive_horizon'] = positive_horizon_reset()
    if not args.positive_horizon:
        report['short_term'] = short_reset(args.workers, panels)
    if args.report is not None:
        args.report.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()

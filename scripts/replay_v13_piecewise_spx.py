#!/usr/bin/env python3
"""Verify independent affine witnesses for the V13 §47 SPX quote screen."""

import argparse
from dataclasses import dataclass
from datetime import date
from functools import lru_cache
from fractions import Fraction
import json
from pathlib import Path

from flint import acb, acb_series, arb, arb_mat, ctx
from replay_v13_cboe_quotes import TIMES, act365f, fit_parity, read_public_csv, quote_rows

ctx.prec = 105
ctx.cap = 2
I = acb(0, 1)
PI = arb.pi()
XI = arb(121)/100
RHO = -arb(78)/100
Y0 = arb(23)/1000
D = arb(76)/1000
ETA = arb(1)/8
NU = tuple(arb(n)/1000 for n in (90,90,25,25,210,210,1100,1100))
FEBRUARY_ACTIVE = (2, 4, 6, 7)
FEBRUARY_STRIKES = (3900, 4000, 4400, 4800)
BLOCK_ENDS = (date(2023, 10, 27), date(2023, 12, 1), date(2024, 1, 9), date(2024, 2, 16))
EARLIER_PUTS = ((date(2023, 10, 20), 4400, Fraction('78.4')),
                (date(2023, 12, 15), 4000, Fraction('32.5')))
HALO = arb(1)/2000


def exact(x):
    v = Fraction(x)
    return arb(v.numerator)/v.denominator


def branch(value, operation, analytic):
    if isinstance(value,acb_series):
        if not getattr(value[0],operation)(analytic=analytic).is_finite():
            raise ValueError('uncontrolled branch')
        return getattr(value,operation)()
    result = getattr(value,operation)(analytic=analytic)
    if not result.is_finite():
        raise ValueError('uncontrolled branch')
    return result


def propagate(pars, durations, z, reset, analytic):
    v, amplitude = acb(0), acb(0)
    for i in reversed(range(8)):
        c, h, nu = pars[i], durations[i], NU[i]
        if h.is_zero():
            continue
        if reset and i < 4:
            e = (-2*h).exp()
            scale = XI**2*(1-e)/4
            denominator = 1-scale*v
            amplitude -= nu*branch(denominator,'log',analytic)
            v = e*v/denominator
        else:
            q = RHO*XI*c*z-2
            delta = branch(q*q-XI**2*c*c*z*(z-1),'sqrt',analytic)
            m = (-h*delta).exp()
            ell = (1-m)/delta
            if isinstance(v, acb_series):
                center = acb_series([v[0].mid(),v[1].mid()],prec=2)
            else:
                center = v.mid()
            difference = v-center
            d0 = 1+m-(q+XI**2*center)*ell
            denominator = d0-XI**2*ell*difference
            amplitude -= nu*(h*(q+delta)/2+branch(denominator/2,'log',analytic))
            v0 = ((1+m+q*ell)*center+c*c*z*(z-1)*ell)/d0
            v = v0+4*m*difference/(d0*denominator)

    return (amplitude+Y0*v).exp()


def tail(pars, durations, strike, cut, damping):
    reset = strike is None
    inv = arb(arb(1)/(2*cut),arb(1)/(2*cut))
    t = I-damping*inv
    v, C, decay = acb(0), arb(1), arb(0)
    for i in reversed(range(4 if reset else 0,8)):
        c, h, nu = pars[i], durations[i], NU[i]
        if h.is_zero():
            continue
        q = RHO*XI*c*t-2*inv
        delta = branch(q*q-XI**2*c*c*t*(t-inv),'sqrt',True)
        if not delta.real > 0:
            raise ArithmeticError(f'tail discriminant {i}')
        radius = (-h*cut*delta.real.lower()).exp().upper()
        m = acb(arb(0,radius),arb(0,radius))
        aminus, aplus = (-q-delta)/XI**2, (-q+delta)/XI**2
        g = (v-aminus)/(v-aplus)
        denominator = (aminus - aplus) / (v - aplus)
        numerator = 1 - g*m
        quotient = numerator * (v - aplus) / (aminus - aplus)
        if not (denominator.real > 0 and numerator.real > 0 and quotient.real > 0):
            raise ArithmeticError(f'tail logarithm {i}, {denominator}, {numerator}, {quotient}')
        v = aminus+g*m*(aminus-aplus)/numerator
        C *= max(abs(quotient).lower(),quotient.real.lower())**(-nu)
        decay += nu*h*(q+delta).real.lower()/2
    if reset:
        if not v.real < 0:
            raise ArithmeticError('uncertified reset terminal load')
    else:
        C *= (strike-D)*(damping*((strike-D)/(1-D)).log()).exp()
        decay -= Y0*v.real.upper()
    decay = decay.lower()
    if not decay > 0:
        raise ArithmeticError('nonpositive Fourier tail rate')
    # Along the real frequency tail, the payoff's reciprocal denominator
    # is at most 1/u for the reset and 1/u² for a put.
    denominator_power = 1 if reset else 2
    return (C * (-decay * cut).exp() / (PI * decay * cut**denominator_power)).upper()


@lru_cache(maxsize=None)
def nodes(order):
    return tuple(arb.legendre_p_root(order,k,weight=True) for k in range(order))


def oracle_many(pars, durations, strikes, component=None, tol='1e-17', damping=ETA):
    reset = strikes == (None,)
    if component is not None and durations[component].is_zero():
        return [arb(0) for _ in strikes]
    if component is None:
        parameter_domain = list(map(acb,pars))
    else:
        parameter_domain = [acb(p+arb(0,HALO),arb(0,HALO)) for p in pars]
    for cut in (512,1024,2048,4096,8192):
        try:
            errors = [tail(parameter_domain,durations,K,cut,damping)/(HALO if component is not None else 1)
                      for K in strikes]
        except (ArithmeticError,ValueError):
            continue
        if all(e < arb(tol)/4 for e in errors):
            break
    else:
        raise ArithmeticError('No suitable tail cutoff')
    if component is None:
        cs = list(map(acb, pars))
    else:
        cs = [acb_series([acb(c), int(j == component)], prec=2)
              for j, c in enumerate(pars)]
    if not reset:
        weights = [K-D for K in strikes]
        log_strikes = [(weight/(1-D)).log() for weight in weights]

    def phi(z,analytic):
        try:
            value = propagate(cs,durations,z,reset,analytic)
            return (value if component is None else value[1])/PI
        except ValueError:
            return acb('nan')

    def payoffs(z):
        if reset:
            return [-1/z]
        base = (z*(z-1))**-1
        return [weight*(-z*log_strike).exp()*base for weight,log_strike in zip(weights,log_strikes,strict=True)]

    order = 30 if component is not None else 40
    queue = [(0,cut)]
    results = [arb(0)]*len(strikes)
    count = 0
    while queue:
        a,b = queue.pop()
        mid,width=(a+b)/2,(b-a)/2
        box = acb(arb(mid,2*width),arb(0,2*width))
        z_box = -damping+I*box
        envelope = phi(z_box,True)
        if envelope.is_finite():
            error = max(abs(envelope*payoff).upper() for payoff in payoffs(z_box))
            error *= arb(8*width)*arb(2)**(-2*order)
        else:
            error = arb('nan')
        if error.is_finite() and error < arb(tol)*(b-a)/cut:
            values = [arb(0)]*len(strikes)
            for y,w in nodes(order):
                z = -damping+I*(mid+width*y)
                factor = phi(z,False)
                if not factor.is_finite():
                    raise ArithmeticError(f'Nonfinite Fourier node on {a,b}')
                values = [previous+w*(factor*payoff).real
                          for previous,payoff in zip(values,payoffs(z),strict=True)]
            results = [previous+width*value+arb(0,error)
                       for previous,value in zip(results,values,strict=True)]
            count += 1
        elif width > 2**-12:
            middle = (a+b)/2
            queue.extend(((a,middle),(middle,b)))
        else:
            raise ArithmeticError(f'Failure to enclose subdivision {a,b}')
    print('phase',component,'puts/reset',len(strikes),'panels',count,'cutoff',cut,flush=True)
    return [result+arb(0,error) for result,error in zip(results,errors,strict=True)]


def oracle(pars, durations, strike=None, component=None, tol='1e-17', damping=ETA):
    return oracle_many(pars, durations, (strike,), component, tol, damping)[0]


@dataclass(frozen=True)
class FebruaryMarket:
    durations: tuple
    intercept: Fraction
    discount: Fraction
    strikes: dict
    targets: tuple
    quotes: dict


def cell_durations(clock, expiry):
    expiry_time = act365f(clock, expiry)
    starts = [0]
    for day in BLOCK_ENDS:
        endpoint = act365f(clock, day)
        starts.extend(((endpoint+starts[-1])/2, endpoint))
    return tuple(exact(max(0, min(right, expiry_time)-left))
                 for left, right in zip(starts, starts[1:]))


def expiry_quotes(raw, clock, expiry):
    return quote_rows(raw, expiration=f'{expiry.month}/{expiry.day}/{expiry.year}')[clock]


def february_market(raw, clock):
    quotes = expiry_quotes(raw, clock, BLOCK_ENDS[-1])
    durations = cell_durations(clock, BLOCK_ENDS[-1])
    intercept, discount = fit_parity(quotes)
    forward = intercept/discount
    strikes = {k: exact(k/forward) for k in range(3900, 4901, 50)}
    targets = tuple(exact(sum(quotes['P', k])/(2*intercept)) for k in FEBRUARY_STRIKES)
    return FebruaryMarket(tuple(durations), intercept, discount, strikes, targets, quotes)


def earlier_quotes(raw):
    report = []
    for expiry, strike, expected in EARLIER_PUTS:
        quotes = expiry_quotes(raw, '10:30', expiry)
        intercept, discount = fit_parity(quotes)
        price = sum(quotes['P', strike])/2
        if price != expected:
            raise ArithmeticError(f'Unexpected earlier SPX put midpoint for {expiry}')
        report.append({'expiry': expiry.isoformat(), 'strike': strike, 'midpoint': str(price),
                       'normalized_price': str(price/intercept),
                       'normalized_strike': str(strike*discount/intercept)})
    return report


def validate_highest_real_loading(pars):
    z = -arb(3)/20
    for i, c in enumerate(pars):
        q = RHO*XI*c*z-2
        vector_field = XI**2/8 + q/2 + c**2*z*(z-1)/2
        if not c > 0 or not vector_field < 0:
            raise ArithmeticError(f'Uncontrolled positive multiplier or exponential moment on cell {i+1}')


def calibration_groups(raw, clock, market, six_targets):
    yield market.durations, tuple(market.strikes[k] for k in FEBRUARY_STRIKES), market.targets
    if six_targets:
        for expiry, strike, _ in EARLIER_PUTS:
            quotes = expiry_quotes(raw, clock, expiry)
            intercept, discount = fit_parity(quotes)
            put = exact(sum(quotes['P', strike])/(2*intercept))
            yield cell_durations(clock, expiry), (exact(strike*discount/intercept),), (put,)


def certify_root(point, active, groups):
    radius = exact('1e-9')
    box = [x+arb(0, radius) if i in active else x for i, x in enumerate(point)]
    validate_highest_real_loading(box)
    size = len(active)
    columns = [[entry for durations, strikes, _ in groups
                for entry in oracle_many(box, durations, strikes, index, '1e-7')]
               for index in active]
    jacobian = arb_mat(list(map(list, zip(*columns, strict=True))))
    midpoint = arb_mat([[jacobian[i,j].mid() for j in range(size)] for i in range(size)])
    approx = midpoint.inv()
    B = arb_mat([[approx[i,j].mid() for j in range(size)] for i in range(size)])
    identity = arb_mat([[int(i == j) for j in range(size)] for i in range(size)])
    deviation = identity-B*jacobian
    gamma = max(sum(abs(deviation[i,j]) for j in range(size)).upper() for i in range(size))

    def preconditioned_residual(candidate):
        entries = [p-q for durations, strikes, targets in groups for p, q in zip(
            oracle_many(candidate, durations, strikes, tol='1e-18'), targets, strict=True)]
        return B*arb_mat(size, 1, entries)

    displacement = preconditioned_residual(point)
    center = max(abs(displacement[i,0]).upper() for i in range(size))
    if not gamma < 1 or not center < (1-gamma)*radius:
        raise ArithmeticError(f'Failed contraction: {gamma=}, {center=}')

    # A second centre inside the initial cube sharpens the posterior radius.
    refined = point.copy()
    for row, index in enumerate(active):
        refined[index] = (point[index]-displacement[row,0]).mid()
        if not abs(refined[index]-point[index]) < radius:
            raise ArithmeticError('Newton proposal is outside the certified cube')
    refined_defect = preconditioned_residual(refined)
    error = (max(abs(refined_defect[i,0]).upper() for i in range(size))/(1-gamma)).upper()
    enclosed = [x+arb(0, error) if i in active else x for i, x in enumerate(refined)]
    return enclosed, jacobian, gamma, error


def verify(raw, clock, seed, shown, precision, active):
    market = february_market(raw, clock)
    durations = market.durations
    groups = tuple(calibration_groups(raw, clock, market, len(active) == 6))
    enclosed, J, gamma, error = certify_root([exact(x) for x in seed], active, groups)
    coupon = oracle(enclosed, durations, tol='1e-12')
    if not abs(coupon-exact(shown)) < exact(precision):
        raise ArithmeticError(f'Coupon rounding could not be certified at {clock}: {coupon}')
    quotes = []
    price_enclosures = oracle_many(enclosed, durations, tuple(market.strikes.values()), tol='1e-9')
    for k, price in zip(market.strikes, price_enclosures, strict=True):
        value = exact(market.intercept)*price
        bid, ask = map(exact, market.quotes['P', k])
        if not bid < value or not value < ask:
            raise ArithmeticError(f'Failed quote {k} at {clock}: {bid}, {value}, {ask}')
        quotes.append({'strike': k, 'price': str(value), 'bid': str(bid), 'ask': str(ask)})
    report = {'time_et': clock, 'coupon': str(coupon), 'contraction': str(gamma),
              'active_cells': [i+1 for i in active], 'root_radius': str(error),
              'root_enclosure': [str(c) for c in enclosed], 'quotes': quotes}
    if clock == '10:30' and len(active) == 4:
        risk = quote_risk_3900(enclosed, durations, active, J)
        if not (risk < 0 if shown == '0.4131354110' else risk > 0):
            raise ArithmeticError(f'Could not certify the sign of the 3900 risk: {risk}')
        report['risk_3900'] = risk.str(20, more=True)
        converted = risk * 10000 * exact(market.discount/market.intercept)
        report['risk_3900_bp_per_index_point'] = converted.str(20, more=True)
    print(clock, coupon, 'certified puts', len(quotes), 'root radius', error, flush=True)
    return report


def quote_risk_3900(enclosure, durations, active, jacobian, damping=ETA):
    # Keep the derivatives in the coordinate basis to preserve the
    # cancellation inside each Fourier integral.
    gradient = arb_mat(len(active), 1, [
        oracle(enclosure, durations, component=index, tol='1e-8', damping=damping)
        for index in active
    ])
    return (jacobian.transpose().inv() * gradient)[0, 0]


def verify_second_contour(raw, baseline):
    damping = arb(1)/16
    market = february_market(raw, baseline['time_et'])
    durations = market.durations
    enclosure = [arb(value) for value in baseline['root_enclosure']]
    strikes = tuple(market.strikes[k] for k in FEBRUARY_STRIKES)
    prices = oracle_many(enclosure, durations, strikes, tol='1e-9', damping=damping)
    if not all(price.overlaps(target) for price, target in zip(prices, market.targets, strict=True)):
        raise ArithmeticError('Second contour did not recover the four exact put midpoints')
    coupon = oracle(enclosure, durations, tol='1e-11', damping=damping)
    if not coupon.overlaps(arb(baseline['coupon'])):
        raise ArithmeticError('Second contour did not overlap the coupon enclosure')

    columns = [oracle_many(enclosure, durations, strikes, component=index, tol='1e-7', damping=damping)
               for index in FEBRUARY_ACTIVE]
    jacobian = arb_mat(list(map(list, zip(*columns, strict=True))))
    risk = quote_risk_3900(enclosure, durations, FEBRUARY_ACTIVE, jacobian, damping)
    if not risk.overlaps(arb(baseline['risk_3900'])):
        raise ArithmeticError('Second contour did not overlap the 3900 risk enclosure')
    report = {'damping': '1/16', 'coupon': coupon.str(22, more=True),
              'midpoints': [price.str(22, more=True) for price in prices],
              'risk_3900': risk.str(22, more=True)}
    print('Second contour', report, flush=True)
    return report


def certify_opening_gaps(witnesses, six_targets):
    opening = [witness for witness in witnesses if witness['time_et'] == '10:30']
    if len(opening) != 2:
        return {}
    first, second = (arb(witness['coupon']) for witness in opening)
    coupon_gap = (5000*(second-first)).lower()
    if not coupon_gap > exact('13.36' if six_targets else '21.86'):
        raise ArithmeticError(f'Insufficient coupon separation: {coupon_gap}')
    report = {'coupon_half_gap_bp_lower': str(coupon_gap)}
    if not six_targets:
        first, second = (arb(witness['risk_3900_bp_per_index_point']) for witness in opening)
        risk_gap = ((second-first)/2).lower()
        if not risk_gap > exact('305.79'):
            raise ArithmeticError(f'Insufficient quote risk separation: {risk_gap}')
        report['risk_3900_half_gap_bp_per_index_point_lower'] = str(risk_gap)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path, help='public Option Quotes sample from Cboe DataShop')
    parser.add_argument('--time', choices=TIMES, help='only revalue witnesses at this New York time')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--earlier-quotes', action='store_true', help='only verify the two earlier contract midpoints')
    mode.add_argument('--six-targets', action='store_true', help='verify the three witnesses across three expirations')
    mode.add_argument('--check-second-contour', action='store_true',
                      help='repeat the first 10:30 four-target witness on the second Fourier contour')
    parser.add_argument('--report', type=Path, help='write the enclosures as JSON')
    args = parser.parse_args()
    if args.check_second_contour and args.time not in (None, '10:30'):
        parser.error('the second contour uses the first 10:30 four-target witness')
    raw = read_public_csv(args.archive)
    report = {'early_expirations': earlier_quotes(raw)}
    if not args.earlier_quotes:
        cases = SIX_TARGETS if args.six_targets else WITNESSES
        selected = [case for case in cases if args.time is None or case[0] == args.time]
        if not selected:
            parser.error('no proposed witness at the selected time')
        witnesses = [verify(raw, *case) for case in selected]
        report['witnesses'] = witnesses
        report.update(certify_opening_gaps(witnesses, args.six_targets))
        if args.check_second_contour:
            report['second_contour'] = verify_second_contour(raw, witnesses[0])
    else:
        for row in report['early_expirations']:
            print(row['expiry'], row['strike'], row['midpoint'], flush=True)
    if args.report is not None:
        args.report.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')


# These floating-point proposals were fitted independently to the four public
# midpoints and the displayed coupon. The opening pair was also selected
# to separate quote risks. Only the interval test certifies a witness.
WITNESSES = (
    (
        '10:30',
        ('1.2926983654485822', '1.3678662067168479', '0.634296315350955', '1.0612065072082817',
         '0.6048786833780926', '1.2491358289802705', '1.0636309322175956', '0.8573755764897131'),
        '0.4131354110', '5e-11', FEBRUARY_ACTIVE,
    ),
    (
        '10:30',
        ('1.1021118506355558', '1.0424496491420099', '1.1925575667072172', '0.9631807381787145',
         '1.2592926785053962', '0.6460598053625434', '0.8803743737727163', '1.0558598373793444'),
        '0.4175086116', '5e-11', FEBRUARY_ACTIVE,
    ),
    (
        '11:30',
        ('0.9119562792642818', '1.1530382465393025', '1.2911828411132655', '1.1062891238906603',
         '0.7184322649172756', '0.911246139037016', '0.9373735616939178', '1.066279490544185'),
        '0.41402165', '5e-9', FEBRUARY_ACTIVE,
    ),
    (
        '12:30',
        ('1.3646184834631128', '0.7695412448241492', '0.7244166824124777', '0.9098002292508498',
         '1.1575448713718746', '1.2190748133657328', '1.136480299673976', '0.8628763449254182'),
        '0.41428365', '5e-9', FEBRUARY_ACTIVE,
    ),
    (
        '13:30',
        ('1.5636125053405745', '0.8164196461025863', '0.8057431349945569', '0.9701883579979532',
         '1.1556501089803086', '1.1345641201856418', '0.9423415689280329', '0.849532423710636'),
        '0.41327884', '5e-9', FEBRUARY_ACTIVE,
    ),
    (
        '14:30',
        ('1.339774228709532', '0.9224547188497867', '0.8998237195171969', '0.9929048083117843',
         '1.0153861732479126', '1.1334116045845926', '1.0045224977447185', '0.9280493585979327'),
        '0.41380254', '5e-9', FEBRUARY_ACTIVE,
    ),
    (
        '15:30',
        ('1.4985323148416398', '1.1220755380659497', '1.0179452124508874', '0.9878367222483013',
         '0.9535926664552207', '1.0108572682288015', '0.9507368984940078', '0.9167195036879368'),
        '0.41331996', '5e-9', FEBRUARY_ACTIVE,
    ),
    (
        '16:15',
        ('1.650297396457672', '1.552939526060499', '1.1252984639686394', '0.7907067626420617',
         '0.6768583650471324', '0.7797356219332792', '0.8713232225042656', '0.9072207443791624'),
        '0.41198756', '5e-9', FEBRUARY_ACTIVE,
    ),
)

SIX_TARGETS = (
    (
        '10:30',
        ('1.238568661477055', '1.198255667299736', '0.7192610477414413', '1.4138014357838218',
         '0.6465788495526892', '1.0687183099244806', '0.8828693401025266', '0.9957720063686081'),
        '0.4132624308', '5e-11', (0, 1, 2, 3, 5, 7),
    ),
    (
        '10:30',
        ('1.1496835385654283', '1.4009797287153964', '0.8053196691718344', '0.7759141346846496',
         '1.2390157525721215', '1.0143758358157713', '0.7381739600078516', '1.0301691593678695'),
        '0.4159350284', '5e-11', (0, 1, 4, 5, 6, 7),
    ),
    (
        '11:30',
        ('1.2505184556668203', '1.2261299126615937', '1.4267315375657492', '0.6957581727500742',
         '0.39971682751608417', '1.199452841313257', '0.8518581504717156', '0.9736353449729689'),
        '0.4141160341', '5e-11', (0, 1, 2, 4, 5, 7),
    ),
)


if __name__ == '__main__':
    main()

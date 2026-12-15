#!/usr/bin/env python3
"""Certify the V13 §44 SPX three-put market and its out-of-sample comparisons."""

import argparse
from pathlib import Path
import json
from flint import acb, acb_series, arb, arb_mat, ctx
from replay_v13_cboe_quotes import read_public_csv, replay
from replay_v13_displaced_coupon import exact

ctx.prec = 110
ctx.cap = 2

I = acb(0,1)
KAPPA = 2
XI = arb(4)/5
Y0 = arb(1)/25
NU = arb(1)/4
DAMPING = arb(1)/4

def branch(value,operation,analytic):
    if isinstance(value,acb_series):
        if not getattr(value[0],operation)(analytic=analytic).is_finite():
            raise ValueError('analytic branch not certified')
        return getattr(value,operation)()
    return getattr(value,operation)(analytic=analytic)

def core(c,rho,z,duration,analytic):
    q=rho*XI*c*z-KAPPA
    delta=branch(q*q-XI*XI*c*c*z*(z-1),'sqrt',analytic)
    m=(-duration*delta).exp()
    g=(delta+q)/(delta-q)
    b=-(delta+q)*(1-m)/(XI*XI*(1+g*m))
    a=(-NU*((q+delta)*duration/2+branch(1+g*m,'log',analytic)-branch(1+g,'log',analytic))).exp()
    return a,b

def contour_value(pars,horizon,strike=None,reset=None,derivative=None,tol='1e-16'):
    if derivative is not None:
        c,d,rho=[acb_series([v,int(i==derivative)],prec=2) for i,v in enumerate(pars)]
    else:
        c,d,rho=map(acb,pars)
    if strike is not None:
        w=strike-d
        l=branch(w/(1-d),'log',True)
    if reset is not None:
        e=(-KAPPA*reset).exp()
        s=XI*XI*(1-e)/(2*KAPPA)
    duration=horizon if reset is None else horizon-reset
    cutoff=2048 if reset is None else 8192
    def integrand(u,analytic):
        try:
            total=0
            for sign in (1,-1):
                z=-DAMPING+sign*I*u
                a,b=core(c,rho,z,duration,analytic)
                if reset is None:
                    phi=a*(Y0*b).exp()
                    value=w*(-z*l).exp()*phi/(z*(z-1))
                else:
                    denom=1-s*b
                    phi=a*(Y0*e*b/denom-NU*branch(denom,'log',analytic)).exp()
                    value=-phi/z
                total+=value[1] if derivative is not None else value
            return total/(2*arb.pi())
        except ValueError:
            return acb('nan')
    width = 32 if arb(tol) < arb('1e-11') else cutoff
    value = sum(acb.integral(integrand, left, min(left+width, cutoff),
                             abs_tol=arb(tol), rel_tol=arb(tol))
                for left in range(0, cutoff, width)).real
    if not value.is_finite():
        raise ArithmeticError('non-finite contour')
    return value

def parameter_box(p,r):
    return acb(p+arb(0,r),arb(0,r))

def tail(pars,horizon,strike=None,reset=None):
    c,d,rho=pars
    duration=horizon if reset is None else horizon-reset
    cutoff=2048 if reset is None else 8192
    v=arb(0.5/cutoff,0.5/cutoff)
    t=I-DAMPING*v
    q=rho*XI*c*t-KAPPA*v
    D=(q*q-XI*XI*c*c*t*(t-v)).sqrt(analytic=True)
    if not D.real > 0 or not (q+D).real > 0:
        raise ArithmeticError('tail discriminant')
    radius=(-duration*cutoff*D.real.lower()).exp().upper()
    m=acb(arb(0,radius),arb(0,radius))
    g=(D+q)/(D-q)
    b=-(D+q)*(1-m)/(XI*XI*(1+g*m))
    if not b.real < 0 or not (1+g).real > 0 or not (1+g*m).real > 0:
        raise ArithmeticError('tail denominators')
    C=(abs(1+g).upper()/abs(1+g*m).lower())**NU
    decay=NU*duration*(D+q).real.lower()/2
    if reset is None:
        w=strike-d
        l=(w/(1-d)).log(analytic=True)
        C*=abs(w).upper()*(DAMPING*l.real.upper()).exp()
        decay-=Y0*b.real.upper()+abs(l.imag).upper()
    if not decay>0:
        raise ArithmeticError('tail decay')
    return (C*(-decay*cutoff).exp()/(arb.pi()*decay)).upper()

def oracle(pars,horizon,strike=None,reset=None,derivative=None,tol='1e-16'):
    radius=exact('0.0005')
    if derivative is None:
        bound=tail(list(map(acb,pars)),horizon,strike,reset)
    else:
        bound=tail([parameter_box(p,radius) for p in pars],horizon,strike,reset)/radius
    return contour_value(pars,horizon,strike,reset,derivative,tol)+arb(0,bound.upper())

def fit(seed, strikes, target, horizon, high_precision=False):
    pars = [p if isinstance(p, arb) else exact(p) for p in seed]
    tolerance = '1e-27' if high_precision else '1e-16'
    stop = exact('1e-24' if high_precision else '1e-13')
    for _ in range(18 if high_precision else 9):
        r = [oracle(pars, horizon, strike, tol=tolerance) - q for strike,q in zip(strikes,target,strict=True)]
        if all(abs(a) < stop for a in r):
            break
        J=arb_mat([[oracle(pars,horizon,k,derivative=j,tol='1e-8').mid()
                    for j in range(3)] for k in strikes])
        step=J.inv()*arb_mat(3,1,r)
        pars=[(p-step[i,0]).mid() for i,p in enumerate(pars)]
    radius=exact('0.00000001')
    box=[p+arb(0,radius) for p in pars]
    jac=arb_mat([[oracle(box,horizon,k,derivative=j,tol='1e-6')
                  for j in range(3)] for k in strikes])
    midpoint=arb_mat([[jac[i,j].mid() for j in range(3)] for i in range(3)])
    B=midpoint.inv()
    B=arb_mat([[B[i,j].mid() for j in range(3)] for i in range(3)])
    error=arb_mat([[int(i==j) for j in range(3)] for i in range(3)])-B*jac
    eta=max(sum(abs(error[i,j]) for j in range(3)).upper() for i in range(3))
    r = [oracle(pars, horizon, k, tol=tolerance)-q for k, q in zip(strikes, target, strict=True)]
    res=B*arb_mat(3,1,r)
    center=max(abs(res[i,0]).upper() for i in range(3))
    if not eta<1 or not center < (1-eta)*radius:
        raise ArithmeticError(f'failed contraction {eta=}, {center=}')
    root_error=(center/(1-eta)).upper()
    return pars,[p+arb(0,root_error) for p in pars],eta,root_error

def root_price(pars, box, radius, horizon, strike=None, reset=None):
    point = oracle(pars,horizon,strike=strike,reset=reset)
    changes = [oracle(box,horizon,strike=strike,reset=reset,derivative=j,tol='1e-8') for j in range(3)]
    error = (radius*sum(abs(d) for d in changes)).upper()
    return point+arb(0,error)


def coupon_quote_risk(box, strikes, horizon, reset):
    jac = arb_mat([[oracle(box, horizon, k, derivative=j, tol='1e-13')
                    for j in range(3)] for k in strikes])
    grad = arb_mat(3, 1, [oracle(box, horizon, reset=reset, derivative=j, tol='1e-13')
                          for j in range(3)])
    adjoint = jac.transpose().inv()*grad
    return [adjoint[j, 0] for j in range(3)]


def check_second_contour(archive, report):
    global DAMPING
    sample = replay(read_public_csv(archive))[0]
    _, reset, horizon = map(exact, sample['act365f'])
    strikes = [exact(k) for k, _, _ in sample['normalized_fit_puts']]
    target = [exact((bid+ask)/2) for _, bid, ask in sample['normalized_fit_puts']]
    seed = ('1.13812', '0.23534', '-0.72212')
    labels = ('put_low', 'put_atm', 'put_high', 'coupon', 'risk_low', 'risk_atm', 'risk_high')
    results = []
    previous_damping = DAMPING
    try:
        for damping in ('1/4', '1/8'):
            DAMPING = exact(damping)
            pars, box, _, radius = fit(seed, strikes, target, horizon, high_precision=True)
            values = [root_price(pars, box, radius, horizon, strike=k) for k in strikes]
            values.append(root_price(pars, box, radius, horizon, reset=reset))
            values.extend(coupon_quote_risk(box, strikes, horizon, reset))
            results.append(values)
    finally:
        DAMPING = previous_damping
    for label, first, second in zip(labels, *results, strict=True):
        if not first.overlaps(second):
            raise ArithmeticError(f'Contour enclosures disagree for {label}: {first} and {second}')
        print(label, first, second, flush=True)
    if report is not None:
        data = {label: {'damping_1/4': str(first), 'damping_1/8': str(second)}
                for label, first, second in zip(labels, *results, strict=True)}
        report.write_text(json.dumps(data, indent=2)+'\n', encoding='utf-8')


def run(archive, report):
    reports = replay(read_public_csv(archive))
    seeds=[('1.13812','0.23534','-0.72212'),('1.18840','0.26237','-0.72485'),
           ('1.18636','0.26549','-0.72524'),('1.13574','0.24479','-0.72678'),
           ('1.22818','0.29188','-0.73607'),('1.33094','0.33472','-0.74779'),
           ('1.44664','0.37625','-0.75578')]
    published_a = [exact(v)/100 for v in ('38.47445','38.49092','38.48012','38.37576','38.31646','38.22007','38.21850')]
    published_p = [exact(v)/100 for v in ('38.54377','38.56957','38.55826','38.44323','38.39973','38.32038','38.33951')]
    published_counts = (5,8,10,7,6,8,11)
    results = []
    max_gap = arb(0)
    outside_parity_strikes_inside = 0
    for sample,seed,shown_a,shown_p,shown_count in zip(reports,seeds,published_a,published_p,published_counts,strict=True):
        reset_b,reset_a,horizon=map(exact,sample['act365f'])
        strikes=[exact(k) for k,_,_ in sample['normalized_fit_puts']]
        target=[exact((b+a)/2) for _,b,a in sample['normalized_fit_puts']]
        c,box,eta,radius=fit(seed,strikes,target,horizon)
        coupon_a=root_price(c,box,radius,horizon,reset=reset_a)
        coupon_b=root_price(c,box,radius,horizon,reset=reset_b)
        portfolio=(3*coupon_a+2*coupon_b)/5
        if not abs(coupon_a-shown_a) < exact('0.00000005') or not abs(portfolio-shown_p) < exact('0.00000005'):
            raise ArithmeticError(f"Published rounding is outside the verified tolerance at {sample['time_et']}")
        count=0
        control=[]
        for strike,bid,ask in sample['control_puts']:
            k = exact(strike/sample['forward'])
            qbid,qask = exact(bid),exact(ask)
            value=exact(sample['intercept'])*oracle(box,horizon,k,tol='1e-9')
            # Recompute through the calibrated-root enclosure near a quote boundary
            # or near the maximum discrepancy quoted in the text.
            gap=max((qbid-value).upper(),(value-qask).upper())
            if (not (value>qbid and value<qask) and not (value<qbid or value>qask)) or gap>=exact('0.784'):
                value=exact(sample['intercept'])*root_price(c,box,radius,horizon,k)
            if value>qbid and value<qask:
                side='inside'
                count+=1
                if strike<4200 or strike>4600:
                    outside_parity_strikes_inside+=1
            elif value<qbid:
                side='below'
            elif value>qask:
                side='above'
            else:
                raise ArithmeticError(f'uncertain classification {sample["time_et"]}, {strike}, {value}')
            max_gap=max(max_gap,(qbid-value).upper(),(value-qask).upper())
            control.append({'strike':str(strike),'bid':str(bid),'ask':str(ask),'price':str(value),'class':side})
        if count != shown_count:
            raise ArithmeticError(f"Unexpected admitted count at {sample['time_et']}")
        row={'time_et':sample['time_et'],'parameters':[str(v) for v in box],
             'coupon_a':str(coupon_a),'portfolio':str(portfolio),'count_inside':count,
             'contraction':str(eta),'root_radius':str(radius),'control_puts':control}
        if sample['time_et'] == '10:30':
            # Tightening the root enclosure reduces the dependency loss in the adjoint.
            _, risk_box, _, _ = fit(c, strikes, target, horizon, high_precision=True)
            adjoint = coupon_quote_risk(risk_box, strikes, horizon, reset_a)
            row['coupon_quote_risk'] = list(map(str, adjoint))
            expected_risk = ('-2.29094', '-4.35315', '11.82280')
            row['coupon_quote_risk_rounding_verified'] = [
                abs(value-exact(shown)) < exact('0.000005')
                for value, shown in zip(adjoint, expected_risk, strict=True)
            ]
            if not all(row['coupon_quote_risk_rounding_verified']):
                raise ArithmeticError('The quote-risk enclosure does not verify the published rounding')
        results.append(row)
        print(sample['time_et'],coupon_a,portfolio,count,eta,radius,flush=True)
    if outside_parity_strikes_inside != 34 or not max_gap < exact('0.785'):
        raise ArithmeticError('Unexpected classification outside the parity grid or maximum quoted gap')
    print('Maximum price gap bound', max_gap, flush=True)
    if report is not None:
        report.write_text(json.dumps(results, indent=2)+'\n', encoding='utf-8')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path, help='public Option Quotes ZIP from Cboe DataShop')
    parser.add_argument('--report', type=Path, help='write all prices and classifications as JSON')
    parser.add_argument('--check-second-contour', action='store_true',
                        help='compare the 10:30 prices and risks on both damping lines')
    args = parser.parse_args()
    if args.check_second_contour:
        check_second_contour(args.archive, args.report)
    else:
        run(args.archive, args.report)


if __name__ == '__main__':
    main()

"""Fast tests of the piecewise SPX verifier's calibration and domain checks."""

import unittest
from unittest.mock import patch

from replay_v13_piecewise_spx import (
    EARLIER_PUTS,
    arb,
    cell_durations,
    certify_opening_gaps,
    certify_root,
    exact,
    oracle_many,
    validate_highest_real_loading,
)


class PiecewiseSPXTests(unittest.TestCase):
    def test_expired_cells_have_no_exposure(self):
        expiry, _, _ = EARLIER_PUTS[0]
        durations = cell_durations('10:30', expiry)
        self.assertTrue(all(duration > 0 for duration in durations[:2]))
        self.assertTrue(all(duration.is_zero() for duration in durations[2:]))
        self.assertEqual(
            oracle_many([arb(1)] * 8, durations, (arb(1),), component=2),
            [arb(0)],
        )

    def test_negative_multiplier_is_rejected(self):
        point = [arb(1)] * 8
        point[3] = arb(-1)
        with self.assertRaisesRegex(ArithmeticError, 'positive multiplier'):
            validate_highest_real_loading(point)

    @staticmethod
    def linear_quote(point, _durations, _strikes, component=None, tol=None):
        if component is None:
            return [point[0]]
        return [arb(int(component == 0))]

    @patch('replay_v13_piecewise_spx.oracle_many', side_effect=linear_quote)
    def test_contraction_accepts_and_refines_inexact_center(self, _oracle):
        target = arb(1)
        point = [arb(1) + exact('1e-11')] + [arb(1)] * 7
        groups = (((), (arb(1),), (target,)),)
        enclosed, _, gamma, radius = certify_root(point, (0,), groups)
        self.assertTrue(enclosed[0].contains(target))
        self.assertTrue(gamma < 1)
        self.assertTrue(radius < exact('1e-11'))

    @patch('replay_v13_piecewise_spx.oracle_many', side_effect=linear_quote)
    def test_contraction_rejects_target_outside_cube(self, _oracle):
        groups = (((), (arb(1),), (arb(2),)),)
        with self.assertRaisesRegex(ArithmeticError, 'Failed contraction'):
            certify_root([arb(1)] * 8, (0,), groups)

    def test_opening_pair_checks_both_separations(self):
        pair = [
            {'time_et': '10:30', 'coupon': '0.4131354110',
             'risk_3900_bp_per_index_point': '-322.6'},
            {'time_et': '10:30', 'coupon': '0.4175086116',
             'risk_3900_bp_per_index_point': '322.6'},
        ]
        result = certify_opening_gaps(pair, six_targets=False)
        self.assertTrue(arb(result['coupon_half_gap_bp_lower']) > exact('21.86'))
        self.assertTrue(arb(result['risk_3900_half_gap_bp_per_index_point_lower']) > exact('320'))
        pair[0]['risk_3900_bp_per_index_point'] = '-200'
        with self.assertRaisesRegex(ArithmeticError, 'Insufficient quote risk separation'):
            certify_opening_gaps(pair, six_targets=False)



if __name__ == '__main__':
    unittest.main()

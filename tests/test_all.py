import json
import pathlib
from fractions import Fraction
import pytest

from verify import verify_zero_float as vzf

REPO = pathlib.Path(__file__).resolve().parent.parent


def test_ast_zero_float_audit():
    audit = vzf.ast_audit(REPO / "verify" / "verify_zero_float.py")
    assert audit == (0, 0, 0)


def test_manifest_exists_and_matches():
    manifest = json.loads((REPO / "verify" / "manifest.json").read_text(encoding="utf-8"))
    assert manifest["ast_audit"] == [0, 0, 0]
    assert manifest["segre_bernstein"]["min_bernstein_coeff"] == "461/2646"
    assert manifest["segre_bernstein"]["common_denominator"] == 14999390784
    assert manifest["finite_grids"]["veronese_grid_checked"] == 58
    assert manifest["finite_grids"]["segre_grid_checked"] == 48


def test_veronese_hyperbola_boundary_sharpness():
    # Every positive boundary pair has b_N >= 0 for all N = 1..60
    pos_boundary = [(3, 2), (3, 7), (4, 2), (4, 3), (4, 4), (5, 2), (6, 2)]
    for n, c in pos_boundary:
        assert (n - 3) * (c - 1) <= 3
        h = vzf.h_veronese(n, c)
        C = vzf.codim_veronese(n, c)
        for N in range(1, 61):
            assert vzf.series_coeff_b(h, C, N) >= 0

    # Minimal obstructed pairs immediately outside the hyperbola
    min_obstructed = [(4, 5, 184), (5, 3, 65), (5, 4, 54), (7, 2, 36)]
    for n, c, expected_N0 in min_obstructed:
        assert (n - 3) * (c - 1) > 3
        h = vzf.h_veronese(n, c)
        C = vzf.codim_veronese(n, c)
        N0, bN0 = vzf.find_first_negative_index(h, C, n_max=300)
        assert N0 == expected_N0 and bN0 < 0


def test_veronese_sign_oscillation_cases_h_at_minus1_nonpositive():
    # Cases where h_{n,c}(-1) <= 0 yet Proposition 3.12 STILL fails!
    cases = [
        (6, 6, 0, 84),
        (6, 7, -521, 121),
        (7, 4, -160, 38),
        (8, 3, -85, 24),
        (10, 2, 0, 17),
    ]
    for n, c, expected_hm1, expected_N0 in cases:
        h = vzf.h_veronese(n, c)
        C = vzf.codim_veronese(n, c)
        hm1 = sum(((-1) ** j) * hj for j, hj in enumerate(h))
        assert hm1 == expected_hm1
        N0, bN0 = vzf.find_first_negative_index(h, C, n_max=300)
        assert N0 == expected_N0 and bN0 < 0


def test_segre_hyperbola_boundary_sharpness():
    pos_boundary = [(2, 2), (2, 8), (3, 3), (3, 4), (3, 5), (4, 4)]
    for m, n in pos_boundary:
        assert (m - 2) * (n - 3) <= 2
        h = vzf.h_segre(m, n)
        C = vzf.codim_segre(m, n)
        for N in range(1, 61):
            assert vzf.series_coeff_b(h, C, N) >= 0

    obstructed = [(3, 6, 1, 73), (4, 5, 3, 26), (4, 10, -2, 11), (6, 6, 0, 11), (7, 7, -20, 10)]
    for m, n, expected_hm1, expected_N0 in obstructed:
        assert (m - 2) * (n - 3) > 2
        h = vzf.h_segre(m, n)
        C = vzf.codim_segre(m, n)
        hm1 = sum(((-1) ** j) * hj for j, hj in enumerate(h))
        assert hm1 == expected_hm1
        N0, bN0 = vzf.find_first_negative_index(h, C, n_max=200)
        assert N0 == expected_N0 and bN0 < 0


def test_adversarial_negative_control_bernstein_y_perturbation():
    """
    Adversarial control: perturbing y = 10 to y = 2 (where 2*sqrt(2) lies between
    the first two positive zeros of J_0, giving J_0(2*sqrt(2)) < 0) MUST fail
    positivity at (0, 0) since S_7(0, 0; y=2) = sum (-1)^j 2^j/(j!)^2 < 0.
    """
    y_bad = Fraction(2)
    s00 = sum(((-1) ** j) * (y_bad ** j) / Fraction(vzf.factorial(j) ** 2) for j in range(8))
    assert s00 < 0

    # Adversarial control 2: at y = 10, C = 10 gives t = 1 so (1-t)^C = 0, while
    # for Segre (4, 4) (C = 9 < 10) we have t = 10/9 > 1, outside the convergence disk (0, 1)!
    assert vzf.codim_segre(4, 4) == 9 < 10
    assert vzf.codim_segre(4, 5) == 12 > 10


def test_adversarial_negative_control_positive_cubic_shift():
    """
    Adversarial control: breaking Gorenstein symmetry on h(z) = 1 + Cz + Cz^2 + z^3
    by increasing h_2 to C + 1 makes h(-1) = 1 > 0 and triggers a negative b_N!
    """
    h_bad = [1, 9, 10, 1]
    N0, bN0 = vzf.find_first_negative_index(h_bad, 9, n_max=500)
    assert N0 >= 2 and bN0 < 0


def test_adversarial_negative_control_wrong_k_bound_c2():
    """
    Adversarial control: our integer lemma 12*k >= n requires c >= 3.
    For c = 2, n = 15 has k = floor(15/8) = 1 and 12*1 = 12 < 15, confirming
    why c = 2 is handled separately by the exact two-term identity h_{n,2}(-tan^2 beta) = sec^n(beta).
    """
    n, c = 15, 2
    k = (n * (c - 1)) // (4 * c)
    assert k == 1 and 12 * k < n


def test_hp_summary_consistency():
    hp = json.loads((REPO / "verify" / "hp_summary.json").read_text(encoding="utf-8"))
    assert hp["dps"] == 50
    assert hp["veronese_checked"] == 299
    assert hp["segre_checked"] == 377
    assert hp["min_veronese_h_pair"] == [15, 2]

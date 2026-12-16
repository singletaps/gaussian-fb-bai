"""Check identities and certificates used in the proofs of Theorems 6–9.

These calculations support the manuscript. The stochastic reductions and
the passage to asymptotic exponents require the arguments in the notes.
"""
if not __debug__:
    raise RuntimeError("These checks need Python assertions. Remove -O and PYTHONOPTIMIZE.")

import json
import os
import time
from fractions import Fraction
import sympy as sp


# ============================================================================
# PART A: ZERO-FLOAT EXACT PROOF OF STRICT SEPARATION  E*(3) > 125/1152
# ============================================================================

def verify_k3_strict_separation():
    print("=" * 72)
    print("THEOREM 6 (K=3 STRICT SEPARATION): Exact checks for E*(3) > 125/1152")
    print("=" * 72)

    B_SINGLE = sp.Rational(125, 1152)

    # ------------------------------------------------------------------
    # A1. Phase-1 Stage-0 uniform pilot (alpha_0 = 3/100, m_0 = floor(t_1/100))
    #     zero-loss lemma + outer tail ||y||_inf > D + 6
    # ------------------------------------------------------------------
    t = sp.Symbol("t", real=True)
    # On Case B1' (p2 = 5/12, p1 = t in [5/12, 1/2]): p3 = 7/12 - t >= 1/12 > 1/100
    p1_b = t
    p2_b = sp.Rational(5, 12)
    p3_b = sp.Rational(7, 12) - t
    Q_b = p1_b**2 + p2_b**2 + p3_b**2
    d_b = sp.simplify(1 - p1_b - Q_b)
    assert sp.simplify(d_b - (35 + 12 * t - 144 * t**2) / 72) == 0
    # Concave quadratic (leading coeff -2 < 0) positive at both endpoints 5/12 and 1/2:
    assert sp.Poly(d_b, t).LC() < 0
    assert d_b.subs(t, sp.Rational(5, 12)) == sp.Rational(5, 24) > 0
    assert d_b.subs(t, sp.Rational(1, 2)) == sp.Rational(5, 72) > 0
    assert (sp.Rational(7, 12) - sp.Rational(1, 2)) == sp.Rational(1, 12) > sp.Rational(1, 100)
    # On Case A (p1 <= 5/12): p3 = 1 - p1 - p2 >= 1/6 > 1/100
    assert sp.Rational(1, 6) > sp.Rational(1, 100)
    # On Case B2' (p2 = 5/12, p1 > 1/2): lambda = (1/2, 1/2, 0), W_1 = W_2 = (1 - gamma)/2 >= 99/200
    cauchy_half = sp.Rational(99, 100) * (sp.Rational(1, 2) * sp.Rational(5, 12)) / (2 * (sp.Rational(1, 2) + sp.Rational(5, 12)))
    assert cauchy_half == sp.Rational(9, 80) > B_SINGLE
    # Outer tail ||y||_inf > D + 6: split (m_0/2)||y-th||^2 = (m_0/3)||y-th||^2 + (m_0/6)||y-th||^2
    # (m_0/3)*6^2 = 12*m_0 => rate 12/100 = 3/25 > 125/1152
    assert sp.Rational(3, 25) > B_SINGLE
    print(f"  [A1] PASS: Phase-1 Stage-0 uniform pilot (m0=floor(t1/100)) zero-loss verified "
          f"(Case B2' >= 9/80 = {float(cauchy_half):.6f}, tail rate = 3/25 = 0.12 > 125/1152).")

    # ------------------------------------------------------------------
    # A2. Exact SOS identity for (1/2) sum_j p_j Var_p(M_{.j})
    # ------------------------------------------------------------------
    p1s, p2s = sp.symbols("p1 p2", positive=True)
    p_sym = [p1s, p2s, 1 - p1s - p2s]
    Q_sym = sum(x**2 for x in p_sym)
    H_sym = [[(1 if i == j else 0) - p_sym[i] - p_sym[j] + Q_sym for j in range(3)] for i in range(3)]
    M_sym = [[sp.Symbol(f"M{i}{j}") for j in range(3)] for i in range(3)]
    Mbar = [sum(p_sym[i] * M_sym[i][j] for i in range(3)) for j in range(3)]

    lhs_sos = sp.Rational(1, 2) * sum(p_sym[j] * sum(p_sym[i] * (M_sym[i][j] - Mbar[j])**2 for i in range(3)) for j in range(3))
    H2_half_sym = sp.Rational(1, 2) * sum(p_sym[i] * p_sym[j] * H_sym[i][j]**2 for i in range(3) for j in range(3))
    sq_term = sp.Rational(1, 2) * sum(p_sym[i] * p_sym[j] * (M_sym[i][j] - Mbar[j] - H_sym[i][j])**2 for i in range(3) for j in range(3))
    gap_term = sum(p_sym[i] * p_sym[j] * (-H_sym[i][j]) * (M_sym[i][i] - M_sym[i][j] - 1)
                   for i in range(3) for j in range(3) if i != j)
    assert sp.expand(lhs_sos - (H2_half_sym + sq_term + gap_term)) == 0
    print("  [A2] PASS: Exact 3x3 SOS identity verified symbolically.")

    # ------------------------------------------------------------------
    # A3. Quantitative stability of 2-Cutoff Matrix Lemma (s_eta = 1/2000)
    # ------------------------------------------------------------------
    s_eta = sp.Rational(1, 2000)
    eta_0 = s_eta**2  # 1/4_000_000
    target_2c = (125 + eta_0) / sp.Integer(1152)

    # Case B2 (p2 = 5/12, p1 >= 23/50): 2-row Cauchy strictly exceeds (125 + eta_0)/1152
    t_split = sp.Rational(23, 50)
    cauchy_split = (t_split * sp.Rational(5, 12)) / (2 * (t_split + sp.Rational(5, 12)))
    assert cauchy_split == sp.Rational(115, 1052) > target_2c
    # On Case B1 (t in [5/12, 23/50]): D == 0 since d_b is concave and positive at 5/12 and 23/50
    assert d_b.subs(t, t_split) > 0
    # Verify exact B1 excess formula and sharp lower bound (12t-5)^2 / 1152
    H2_b1 = sp.Rational(1, 2) * (Q_b - 2 * (p1_b**3 + p2_b**3 + p3_b**3) + Q_b**2)
    assert sp.expand(H2_b1 - B_SINGLE - (6 * t - 1)**2 * (12 * t - 5)**2 / 2592) == 0
    # For t >= 5/12, (6t - 1)^2 >= (3/2)^2 = 9/4, and (9/4)/2592 = 1/1152 EXACTLY!
    assert sp.Rational(9, 4) / sp.Integer(2592) == sp.Rational(1, 1152)
    # Hence (12t - 5)^2 < s_eta^2 => 0 <= t - 5/12 < s_eta / 12 => ||p - p*||_1 < s_eta/6 < 3*s_eta/4!
    assert sp.Rational(1, 6) < sp.Rational(3, 4)

    # Case A (p3 <= p2 <= p1 <= 5/12): verify exact decomposition in w = v_max - v >= 0
    u, w = sp.symbols("u w", real=True)
    p2_a = (1 - p1s) / 2 + u
    p3_a = (1 - p1s) / 2 - u
    Q_a = p1s**2 + p2_a**2 + p3_a**2
    H2_a = sp.expand(sp.Rational(1, 2) * (Q_a - 2 * (p1s**3 + p2_a**3 + p3_a**3) + Q_a**2))
    v = sp.Symbol("v", real=True)
    H2_v = sp.collect(H2_a.subs(u**4, v**2).subs(u**2, v), v)
    assert sp.expand(H2_v.subs(v, u**2) - H2_a) == 0
    v_max = ((3 * p1s - 1) / 2)**2
    v_star = sp.solve(sp.diff(H2_v, v), v)[0]
    bdry_a = (12 * p1s - 5)**2 * ((12 * p1s - 1)**2 - 6) / 1152
    assert sp.expand(H2_v.subs(v, v_max - w) - B_SINGLE - (bdry_a + 4 * (v_star - v_max) * w + 2 * w**2)) == 0
    assert sp.simplify(v_star - v_max - p1s * (5 - 12 * p1s) / 4) == 0
    # Bound 1: (3/1152)*(5 - 12*p1)^2 <= bdry_a < s_eta^2 / 1152 => 5/12 - p1 < s_eta / (12*sqrt(3)) < s_eta / 20
    assert 12**2 * 3 == 432 > 400 == 20**2
    # Bound 2: 2*w^2 < s_eta^2 / 1152 => w < s_eta / 48 (exact: 2 * 1152 = 2304 = 48^2!)
    assert 2 * 1152 == 48**2
    # Lower bound on u_max = (3*p1 - 1)/2 > 1/8 - (3/2)*(s_eta/20) = 1/8 - 3*s_eta/40 > 1/10:
    assert sp.Rational(1, 8) - sp.Rational(3, 40) * s_eta > sp.Rational(1, 10)
    # Thus p1 - p2 = u_max - u <= w / u_max < (10/48)*s_eta = (5/24)*s_eta:
    c_p1 = sp.Rational(1, 20)
    c_p2 = c_p1 + sp.Rational(5, 24)        # 31/120
    c_p3 = c_p1 + c_p2                      # 37/120
    assert c_p1 + c_p2 + c_p3 == sp.Rational(37, 60) < sp.Rational(3, 4)
    assert max(c_p1, c_p2, c_p3) == sp.Rational(37, 120) < sp.Rational(3, 8)

    # Check Lipschitz bound on H(p) - H(p*): p_k + p*_k <= 23/50 + 5/12 = 263/300 < 1
    assert sp.Rational(23, 50) + sp.Rational(5, 12) == sp.Rational(263, 300) < 1
    # |H_{ij}(p) - H_{ij}(p*)| <= (3/4)*s_eta + (3/4)*s_eta = (3/2)*s_eta
    # Check min_i p_i >= 1/6 - (3/8)*s_eta > 1/7 => p_i*p_j > 1/49
    assert sp.Rational(1, 6) - sp.Rational(3, 8) * s_eta > sp.Rational(1, 7)
    # (1/2)*(1/49)*err^2 < s_eta^2 / 1152 => err^2 < (98/1152)*s_eta^2 = (7/24 * s_eta)^2!
    assert sp.Rational(98, 1152) == sp.Rational(7, 24)**2
    delta_M = (sp.Rational(7, 24) + sp.Rational(3, 2)) * s_eta  # (43/24) * s_eta
    assert delta_M == sp.Rational(43, 24) * s_eta

    # Verify H(p*) matches M* up to column shifts!
    p_star = [sp.Rational(5, 12), sp.Rational(5, 12), sp.Rational(1, 6)]
    Q_star = sum(x**2 for x in p_star)
    H_star = [[(1 if i == j else 0) - p_star[i] - p_star[j] + Q_star for j in range(3)] for i in range(3)]
    M_star = [
        [sp.Integer(1), sp.Integer(0), sp.Integer(0)],
        [sp.Integer(0), sp.Integer(1), sp.Integer(0)],
        [sp.Rational(1, 4), sp.Rational(1, 4), sp.Rational(5, 4)],
    ]
    for i in range(3):
        for j in range(3):
            assert H_star[i][j] + p_star[j] + sp.Rational(1, 24) == M_star[i][j]
    print(f"  [A3] PASS: Quantitative stability verified (||p-p*||_1 < 3/4*s_eta, "
          f"|M_ij - c_j - M*_ij| < 43/24*s_eta = {float(delta_M):.6e}).")

    # ------------------------------------------------------------------
    # A4. Exact lower bound on S_1(37/100) for M* and perturbed M
    # ------------------------------------------------------------------
    c_cut = sp.Rational(37, 100)
    B_star_37 = sp.Rational(629, 5760)  # 125.8 / 1152

    def half_var_col(q_vec, col_j):
        col = [M_star[i][col_j] for i in range(3)]
        mean = sum(q_vec[i] * col[i] for i in range(3))
        return sp.Rational(1, 2) * sum(q_vec[i] * (col[i] - mean)**2 for i in range(3))

    # Popoviciu variance bound: range of every column of M* is <= 5/4 => Var_q(M*_{.j}) <= (5/8)^2
    for j in range(3):
        col = [M_star[i][j] for i in range(3)]
        assert max(col) - min(col) <= sp.Rational(5, 4)

    # Piece 0 (Interior: max q_i <= 37/100 => q_3 in [26/100, 37/100]): Col 3 = (25/32)*q_3*(1-q_3)
    q3_s = sp.Symbol("q3", real=True)
    v3_expr = sp.simplify(half_var_col([sp.Symbol("q1"), 1 - sp.Symbol("q1") - q3_s, q3_s], 2))
    assert sp.simplify(v3_expr - sp.Rational(25, 32) * q3_s * (1 - q3_s)) == 0
    assert sp.Poly(v3_expr, q3_s).LC() < 0  # strictly concave quadratic!
    assert v3_expr.subs(q3_s, sp.Rational(26, 100)) > B_star_37
    assert v3_expr.subs(q3_s, c_cut) > B_star_37  # also covers Piece 1 (Slice 3: q_3 = 37/100)!

    # Piece 2 (Slice 1: q_1 = 37/100, q_2 = 63/100 - q_3, q_3 in [0, 63/100])
    # (Piece 3, q_2 = 37/100, is identical by 1 <-> 2 symmetry of M*!)
    q_split = sp.Rational(1681, 10000)
    # Sub-interval 2a: q_3 in [1681/10000, 63/100] -> Col 3 (concave quadratic)
    assert v3_expr.subs(q3_s, q_split) > B_star_37
    assert v3_expr.subs(q3_s, 1 - c_cut) > B_star_37
    # Sub-interval 2b: q_3 in [0, 1681/10000] -> Col 2 (concave quadratic in q_3!)
    v2_s1 = sp.expand(half_var_col([c_cut, 1 - c_cut - q3_s, q3_s], 1))
    assert sp.Poly(v2_s1, q3_s).LC() < 0  # strictly concave quadratic!
    assert v2_s1.subs(q3_s, 0) > B_star_37
    assert v2_s1.subs(q3_s, q_split) > B_star_37

    # Perturbed M on S_1(37/100): >= B_star_37 - (5/8)*delta_M > (125 + eta_0)/1152!
    perturbed_lb = B_star_37 - sp.Rational(5, 8) * delta_M
    assert perturbed_lb == sp.Rational(25031, 230400)
    assert perturbed_lb > target_2c
    print(f"  [A4] PASS: 2-Cutoff Matrix Lemma verified! On S_1(37/100): "
          f"M* >= 629/5760 ({float(B_star_37):.8f}), perturbed M >= 25031/230400 ({float(perturbed_lb):.8f}) "
          f"> (125+eta_0)/1152 ({float(target_2c):.8f}).")

    # ------------------------------------------------------------------
    # A5. Assemble exact rational Phase-2 & Box-reduction parameters
    #     and prove ALL 4 error exponents + box-removed exponent > 125/1152!
    # ------------------------------------------------------------------
    eps = eta_0 / sp.Integer(2304)                   # 1 / 9_216_000_000
    E2 = target_2c - eps                             # 125/1152 + eta_0/2304
    assert E2 == B_SINGLE + eta_0 / sp.Integer(2304)
    assert sp.Rational(1, 2) * (1 - eps)**2 > E2     # Case 1 of L2 triangle inequality

    delta_2 = eps**2 / sp.Integer(500)
    r = eps**2 / sp.Integer(1000)
    assert 0 < r < sp.Rational(1, 10)

    exp_tail = (1 - r) / sp.Integer(2)
    exp_rule1 = (1 - r) * B_SINGLE + sp.Rational(5, 12) * delta_2
    exp_rule2a = (1 - r) * B_SINGLE + ((1 - r) / sp.Integer(200)) * eps**2 - delta_2
    exp_rule2b = (1 - r) * B_SINGLE + r * E2

    assert exp_tail > B_SINGLE
    assert exp_rule1 > B_SINGLE
    assert exp_rule2a > B_SINGLE
    assert exp_rule2b > B_SINGLE
    E_box = min(exp_tail, exp_rule1, exp_rule2a, exp_rule2b)
    assert E_box == exp_rule2b > B_SINGLE

    delta_box = (E_box - B_SINGLE) / sp.Integer(2)   # E_box < 1 => (1 - delta_box)*E_box > E_box - delta_box
    assert E_box < 1
    E_final = (1 - delta_box) * E_box
    assert E_final > B_SINGLE
    gain = E_final - B_SINGLE
    print(f"  [A5] PASS: Full-space exponent E_final - 125/1152 = {float(gain):.4e} > 0 (EXACT RATIONAL > 0)!")
    print("  PASS — deterministic checks for Theorem 6")


# ============================================================================
# PART B: ZERO-FLOAT EXACT PROOF OF SHARP CONVERSE  E*(3) <= 543/5000 = 0.1086
# ============================================================================

def p2f(pair):
    return Fraction(pair[0], pair[1])


def verify_k3_sharp_converse():
    print("=" * 72)
    print("THEOREM 7 (K=3 SHARP CONVERSE): Exact checks for E*(3) <= 543/5000")
    print("=" * 72)

    t0 = time.time()
    mu_s = [sp.Rational(-1, 4), sp.Integer(0), sp.Integer(0)]
    th0_s = [
        [sp.Rational(19, 24), sp.Rational(-5, 24), sp.Rational(-5, 24)],
        [sp.Rational(-11, 24), sp.Rational(13, 24), sp.Rational(-11, 24)],
        [sp.Rational(-11, 24), sp.Rational(-11, 24), sp.Rational(13, 24)],
    ]
    # 1. Verify unit-gap property of base instances
    for k in range(3):
        for j in range(3):
            if j != k:
                assert th0_s[k][k] - th0_s[k][j] == 1

    C_s = [[sp.Rational(1, 2) * (th0_s[k][j] - mu_s[j])**2 for j in range(3)] for k in range(3)]
    B_SINGLE = sp.Rational(125, 1152)

    # ------------------------------------------------------------------
    # B1. Analytic verification of ALL 5 boundary faces (<= 125/1152)
    #     On every analytic face, AT LEAST TWO of {th0[0], th0[1], th0[2]}
    #     simultaneously satisfy L_k(a, h*e_m) <= 125/1152 for ALL m in {1,2,3},
    #     and ||nu||_inf <= 1!
    # ------------------------------------------------------------------

    # Face 0: Terminal Face (h = 0, a1+a2+a3 = 1, 5a2+3a3 <= 10/3, 3a2+5a3 <= 10/3)
    a2_s, a3_s = sp.symbols("a2 a3", real=True)
    a1_s = 1 - a2_s - a3_s
    L2_term = sp.expand(a1_s * C_s[1][0] + a2_s * C_s[1][1] + a3_s * C_s[1][2])
    L3_term = sp.expand(a1_s * C_s[2][0] + a2_s * C_s[2][1] + a3_s * C_s[2][2])
    # Exact positive linear combinations of (10/3 - 5a2 - 3a3) and (10/3 - 3a2 - 5a3):
    assert sp.expand(B_SINGLE - L2_term - (sp.Rational(3, 128) * (sp.Rational(10, 3) - 5 * a2_s - 3 * a3_s)
                                           + sp.Rational(1, 384) * (sp.Rational(10, 3) - 3 * a2_s - 5 * a3_s))) == 0
    assert sp.expand(B_SINGLE - L3_term - (sp.Rational(1, 384) * (sp.Rational(10, 3) - 5 * a2_s - 3 * a3_s)
                                           + sp.Rational(3, 128) * (sp.Rational(10, 3) - 3 * a2_s - 5 * a3_s))) == 0

    # Face 3B: a1 = 1/6 + h/4 + e, a2 - a3 = 2*(h/4 + e), e >= 0, h >= 0
    h_s, e_s, s_s, u_s = sp.symbols("h e s u", real=True)
    d3b = h_s / 4 + e_s
    a_3b = [sp.Rational(1, 6) + d3b, (1 - h_s - (sp.Rational(1, 6) + d3b) + 2 * d3b) / 2,
            (1 - h_s - (sp.Rational(1, 6) + d3b) - 2 * d3b) / 2]
    assert sp.simplify(sum(a_3b) - (1 - h_s)) == 0
    nu_3b = [sp.Rational(-11, 24), sp.Rational(1, 24), sp.Rational(1, 24)]
    assert all(abs(x) <= 1 for x in nu_3b)
    for k in (1, 2):
        Ak = sum(a_3b[j] * C_s[k][j] for j in range(3))
        for m in range(3):
            diff = sp.expand(Ak + h_s * sp.Rational(1, 2) * (th0_s[k][m] - nu_3b[m])**2 - B_SINGLE)
            poly_he = sp.Poly(diff, h_s, e_s)
            assert poly_he.total_degree() == 1 and poly_he.coeff_monomial(1) == 0
            assert poly_he.coeff_monomial(h_s) < 0 and poly_he.coeff_monomial(e_s) < 0

    # Face 3A: a1 = 1/6 + h/4, a2 - a3 = s*h, s in [1/2, 5]
    # Verify 5*a2 + 3*a3 <= 10/3 <=> s <= 5 identically!
    a_3a = [sp.Rational(1, 6) + h_s / 4, (1 - h_s - (sp.Rational(1, 6) + h_s / 4) + s_s * h_s) / 2,
            (1 - h_s - (sp.Rational(1, 6) + h_s / 4) - s_s * h_s) / 2]
    assert sp.simplify(sum(a_3a) - (1 - h_s)) == 0
    assert sp.simplify(5 * a_3a[1] + 3 * a_3a[2] - (sp.Rational(10, 3) + (s_s - 5) * h_s)) == 0
    nu_3a = [sp.Rational(-11, 24), sp.Rational(1, 24) + s_s / 24, sp.Rational(1, 24) - s_s / 24]
    # Bound |nu_3a| <= 1 on s in [1/2, 5]
    for expr in nu_3a:
        for s_ep in (sp.Rational(1, 2), sp.Integer(5)):
            assert abs(expr.subs(s_s, s_ep)) <= 1
    for k in (1, 2):
        Ak = sum(a_3a[j] * C_s[k][j] for j in range(3))
        for m in range(3):
            coeff_h = sp.simplify((Ak + h_s * sp.Rational(1, 2) * (th0_s[k][m] - nu_3a[m])**2 - B_SINGLE) / h_s)
            p_s = sp.Poly(sp.expand(coeff_h), s_s)
            assert p_s.degree() <= 2 and p_s.LC() >= 0 if p_s.degree() == 2 else True
            # Convex (or linear) in s => max on [1/2, 5] attained at endpoints!
            assert coeff_h.subs(s_s, sp.Rational(1, 2)) < 0
            assert coeff_h.subs(s_s, sp.Integer(5)) < 0

    # Face 2 parameterization: a = (1/6 + (u-1)*h, 5/12 + 3u*h/2, 5/12 - 5u*h/2)
    a_f2 = [sp.Rational(1, 6) + (u_s - 1) * h_s, sp.Rational(5, 12) + sp.Rational(3, 2) * u_s * h_s,
            sp.Rational(5, 12) - sp.Rational(5, 2) * u_s * h_s]
    assert sp.simplify(sum(a_f2) - (1 - h_s)) == 0
    assert sp.simplify(5 * a_f2[1] + 3 * a_f2[2] - sp.Rational(10, 3)) == 0
    # Verify a not in F_+ on Face 2 (with d = u*h > 0) <=> u <= 5/4:
    assert sp.simplify((a_f2[0] - sp.Rational(1, 6)) - sp.Rational(1, 4) * h_s - (u_s - sp.Rational(5, 4)) * h_s) == 0
    assert sp.simplify((a_f2[1] - a_f2[2]) - 2 * (a_f2[0] - sp.Rational(1, 6)) - (2 * u_s + 2) * h_s) == 0

    # Face 2 low: u in [0, 1/3], pair (th0[0], th0[2])
    nu_low = [sp.Rational(-1, 4) + sp.Rational(3, 5) * u_s, sp.Rational(-9, 20), sp.Rational(9, 20)]
    for expr in nu_low:
        for u_ep in (sp.Integer(0), sp.Rational(1, 3)):
            assert abs(expr.subs(u_s, u_ep)) <= 1
    for k in (0, 2):
        Ak = sum(a_f2[j] * C_s[k][j] for j in range(3))
        for m in range(3):
            coeff_h = sp.simplify((Ak + h_s * sp.Rational(1, 2) * (th0_s[k][m] - nu_low[m])**2 - B_SINGLE) / h_s)
            p_u = sp.Poly(sp.expand(coeff_h), u_s)
            assert p_u.degree() <= 2
            if p_u.degree() == 2:
                assert p_u.LC() > 0  # convex => max at endpoints!
            assert coeff_h.subs(u_s, sp.Integer(0)) <= 0
            assert coeff_h.subs(u_s, sp.Rational(1, 3)) < 0

    # Face 2 high: u in [6/5, 5/4], pair (th0[1], th0[2])
    nu_hi = [sp.Rational(-11, 24), sp.Rational(1, 24) + u_s / 6, sp.Rational(1, 24) - u_s / 6]
    for expr in nu_hi:
        for u_ep in (sp.Rational(6, 5), sp.Rational(5, 4)):
            assert abs(expr.subs(u_s, u_ep)) <= 1
    for k in (1, 2):
        Ak = sum(a_f2[j] * C_s[k][j] for j in range(3))
        for m in range(3):
            coeff_h = sp.simplify((Ak + h_s * sp.Rational(1, 2) * (th0_s[k][m] - nu_hi[m])**2 - B_SINGLE) / h_s)
            p_u = sp.Poly(sp.expand(coeff_h), u_s)
            assert p_u.degree() <= 2
            if p_u.degree() == 2:
                assert p_u.LC() > 0  # convex => max at endpoints!
            assert coeff_h.subs(u_s, sp.Rational(6, 5)) < 0
            assert coeff_h.subs(u_s, sp.Rational(5, 4)) < 0

    print("  [B1] PASS: All 5 analytic boundary faces (Terminal, 3B, 3A, Face 2 [0,1/3], Face 2 [6/5,5/4]) "
          "verified <= 125/1152 in exact SymPy with ||nu||_inf <= 1.")

    # ------------------------------------------------------------------
    # B2. Pure-Fraction verification of k3_converse_certificate.json
    #     covering the entire middle wedge u in [1/3, 6/5] of Face 2!
    # ------------------------------------------------------------------
    cert_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "k3_converse_certificate.json")
    with open(cert_path, "r", encoding="utf-8") as fp:
        cert = json.load(fp)

    target_q = p2f(cert["target"])
    assert target_q == Fraction(543, 5000)

    h_rings = [p2f(x) for x in cert["h_rings"]]
    u_rays = [p2f(x) for x in cert["u_rays"]]

    # Verify exact partition geometry of the middle wedge u in [1/3, 6/5]:
    assert u_rays[0] == Fraction(1, 3) and u_rays[-1] == Fraction(6, 5)
    assert Fraction(1, 2) in u_rays  # ensures outer boundary segment in every sector is an exact straight line!
    for idx in range(len(u_rays) - 1):
        assert u_rays[idx] < u_rays[idx + 1]
    assert h_rings[0] > 0
    for idx in range(len(h_rings) - 1):
        assert h_rings[idx] < h_rings[idx + 1]

    def ray_hmax(uq):
        return Fraction(1, 6) / (1 - uq) if uq <= Fraction(1, 2) else Fraction(1, 6) / uq

    # Confirm outermost ring lies strictly inside the outer boundary on all rays:
    for uq in u_rays:
        assert h_rings[-1] < ray_hmax(uq)

    MU_Q = [Fraction(-1, 4), Fraction(0), Fraction(0)]
    TH0_Q = [
        [Fraction(19, 24), Fraction(-5, 24), Fraction(-5, 24)],
        [Fraction(-11, 24), Fraction(13, 24), Fraction(-11, 24)],
        [Fraction(-11, 24), Fraction(-11, 24), Fraction(13, 24)],
    ]

    leaf_count = 0
    distinct_instances = set(tuple(row) for row in TH0_Q)
    max_abs_nu = Fraction(1)
    max_abs_th = max(abs(x) for row in TH0_Q for x in row)
    worst_val = Fraction(0)

    def check_tree(node, verts_q):
        nonlocal leaf_count, max_abs_nu, max_abs_th, worst_val
        # Every vertex must lie in the valid Face 2 triangle (d >= 0, h >= 0, a_j >= 0)
        for (dq, hq) in verts_q:
            assert dq >= 0 and hq >= 0
            a1q = Fraction(1, 6) + dq - hq
            a2q = Fraction(5, 12) + Fraction(3, 2) * dq
            a3q = Fraction(5, 12) - Fraction(5, 2) * dq
            assert a1q >= 0 and a2q >= 0 and a3q >= 0
            assert a1q + a2q + a3q + hq == 1
            assert 5 * a2q + 3 * a3q == Fraction(10, 3)

        tag = node[0]
        if tag == "S":
            _, bi, bj, left, right = node
            assert bi in (0, 1, 2) and bj in (0, 1, 2) and bi != bj
            mid_q = ((verts_q[bi][0] + verts_q[bj][0]) / 2, (verts_q[bi][1] + verts_q[bj][1]) / 2)
            v1 = list(verts_q); v1[bj] = mid_q
            v2 = list(verts_q); v2[bi] = mid_q
            check_tree(left, v1)
            check_tree(right, v2)
            return

        assert tag == "L"
        _, nu_raw, sh_raw, ts_raw = node
        nu_q = [p2f(x) for x in nu_raw]
        sh_q = [p2f(x) for x in sh_raw]
        ts_q = [p2f(x) for x in ts_raw]
        assert len(nu_q) == 3 and len(sh_q) == 3 and len(ts_q) == 3

        th_q = [[TH0_Q[k][j] + sh_q[k] for j in range(3)] for k in range(3)]
        for k in range(3):
            for j in range(3):
                if j != k:
                    assert th_q[k][k] - th_q[k][j] == 1
            distinct_instances.add(tuple(th_q[k]))
            for val in th_q[k]:
                if abs(val) > max_abs_th:
                    max_abs_th = abs(val)
        for val in nu_q:
            if abs(val) > max_abs_nu:
                max_abs_nu = abs(val)

        # Because L_k(a(d,h), h*e_m) is EXACTLY AFFINE in (d, h), checking all 3 vertices
        # and all 3 basis Phase-2 pulls e_m proves the bound for every (d,h) in the triangle
        # and every b in h*Delta_3!
        for (dq, hq) in verts_q:
            a_q = [Fraction(1, 6) + dq - hq, Fraction(5, 12) + Fraction(3, 2) * dq, Fraction(5, 12) - Fraction(5, 2) * dq]
            A_q = [Fraction(1, 2) * sum(a_q[j] * (th_q[k][j] - MU_Q[j])**2 for j in range(3)) for k in range(3)]
            L_q = [[A_q[k] + Fraction(1, 2) * hq * (th_q[k][m] - nu_q[m])**2 for m in range(3)] for k in range(3)]
            for idx_p, (i, j) in enumerate([(0, 1), (0, 2), (1, 2)]):
                tq = ts_q[idx_p]
                assert 0 <= tq <= 1
                for m in range(3):
                    val = tq * L_q[i][m] + (1 - tq) * L_q[j][m]
                    assert val <= target_q, f"Leaf {leaf_count} failed: {val} > {target_q}"
                    if val > worst_val:
                        worst_val = val
        leaf_count += 1

    O = (Fraction(0), Fraction(0))
    sectors = cert["sectors"]
    assert len(sectors) == len(u_rays) - 1
    for k, sec in enumerate(sectors):
        assert sec["k"] == k
        u1, u2 = p2f(sec["u1"]), p2f(sec["u2"])
        assert u1 == u_rays[k] and u2 == u_rays[k + 1]
        trees = sec["trees"]
        # Reconstruct exact tiling triangles of sector k:
        # 1 tip + 2*(len(h_rings)-1) ring quads + 2 outer boundary triangles
        expected_tris = []
        h0 = h_rings[0]
        expected_tris.append([O, (u1 * h0, h0), (u2 * h0, h0)])
        for ri in range(len(h_rings) - 1):
            ha, hb = h_rings[ri], h_rings[ri + 1]
            A1 = (u1 * ha, ha); A2 = (u2 * ha, ha)
            B1 = (u1 * hb, hb); B2 = (u2 * hb, hb)
            expected_tris.append([A1, A2, B2])
            expected_tris.append([A1, B2, B1])
        ha = h_rings[-1]
        A1 = (u1 * ha, ha); A2 = (u2 * ha, ha)
        P1 = (u1 * ray_hmax(u1), ray_hmax(u1)); P2 = (u2 * ray_hmax(u2), ray_hmax(u2))
        # Verify P1--P2 lies on a single exact boundary line (either h - d = 1/6 or d = 1/6)
        if u2 <= Fraction(1, 2):
            assert P1[1] - P1[0] == Fraction(1, 6) and P2[1] - P2[0] == Fraction(1, 6)
        else:
            assert u1 >= Fraction(1, 2)
            assert P1[0] == Fraction(1, 6) and P2[0] == Fraction(1, 6)
        expected_tris.append([A1, A2, P2])
        expected_tris.append([A1, P2, P1])

        assert len(trees) == len(expected_tris)
        for tr, verts_q in zip(trees, expected_tris):
            check_tree(tr, verts_q)

    # Account for 2 <-> 3 symmetric mirrors in H_adv:
    mirrored = set((r[0], r[2], r[1]) for r in distinct_instances)
    H_adv = distinct_instances | mirrored
    M0 = max(max_abs_nu, max_abs_th, Fraction(1, 4))

    assert leaf_count == 164 and len(H_adv) == 185 and M0 == 1
    assert worst_val <= target_q
    assert target_q < (13 * sp.sqrt(13) - 46) / 8
    print(f"  [B2] PASS: Pure-Fraction tree certificate verified in {time.time() - t0:.2f}s!")
    print(f"       Leaves = {leaf_count}, |H_adv| = {len(H_adv)} fixed unit-gap instances (indep. of n),")
    print(f"       Global bound M_0 = max(||theta||_inf, ||nu||_inf) = {M0} ({float(M0):.4f}),")
    print(f"       Worst exact leaf value = {float(worst_val):.10f} <= 543/5000 = 0.1086000000!")
    print("  PASS — deterministic checks for Theorem 7")


# ============================================================================
# PART C: ZERO-FLOAT EXACT PROOF OF BARRIER THEOREM A  D_HJI(f_3) = 125/1152
# ============================================================================

def verify_k3_hji_ceiling():
    print("=" * 72)
    print("THEOREM 8 (BARRIER A — CLASS-SCORE HJI CEILING): Exact checks for D_HJI(f_3) = 125/1152")
    print("=" * 72)

    B_SINGLE = sp.Rational(125, 1152)
    d = sp.Symbol("d", real=True)

    # ------------------------------------------------------------------
    # C1. Exact Moat Lemma on {w_3 = 1/6}: w = (5/12 + d, 5/12 - d, 1/6), |d| <= 5/12
    #     Explicit translation matrix M(d)_{ij} = r_i(d) + 1_{i=j} with
    #       r_1 = -1/4 - d/10 + d^2/2, r_2 = -1/4 + d/10 + d^2/2, r_3 = 0
    # ------------------------------------------------------------------
    w = [sp.Rational(5, 12) + d, sp.Rational(5, 12) - d, sp.Rational(1, 6)]
    assert sp.simplify(sum(w) - 1) == 0

    r = [
        sp.Rational(-1, 4) - sp.Rational(1, 10) * d + sp.Rational(1, 2) * d**2,
        sp.Rational(-1, 4) + sp.Rational(1, 10) * d + sp.Rational(1, 2) * d**2,
        sp.Integer(0),
    ]
    M = [[r[i] + (1 if i == j else 0) for j in range(3)] for i in range(3)]

    # Verify exact unit-gap property
    for i in range(3):
        for j in range(3):
            if i != j:
                assert sp.simplify(M[i][i] - M[i][j] - 1) == 0

    # Verify exact closed-form factorizations of (1/2)Var_w(M_{.j}) - 125/1152 <= 0!
    v_cols = []
    for j in range(3):
        col = [M[i][j] for i in range(3)]
        mean = sum(w[i] * col[i] for i in range(3))
        vj = sp.factor(sp.Rational(1, 2) * sum(w[i] * (col[i] - mean)**2 for i in range(3)) - B_SINGLE)
        v_cols.append(vj)

    q0 = 139 * d**2 - 2040 * d + 3505
    q1 = 139 * d**2 + 2040 * d + 3505
    q2 = 139 * d**2 + 295
    assert sp.expand(v_cols[0] + d**2 * q0 / 7200) == 0
    assert sp.expand(v_cols[1] + d**2 * q1 / 7200) == 0
    assert sp.expand(v_cols[2] + d**2 * q2 / 7200) == 0

    # Verify q0 > 0, q1 > 0, q2 > 0 for ALL |d| <= 5/12!
    # q0'(d) = 278*d - 2040 < 0 on [-5/12, 5/12] (since 278*(5/12) < 2040), so min on [-5/12, 5/12] is at d = 5/12:
    assert 278 * sp.Rational(5, 12) < 2040
    q0_min = q0.subs(d, sp.Rational(5, 12))
    assert q0_min > 2600 > 0
    # q1(d) = q0(-d) -> identical positive minimum q0_min > 0 on [-5/12, 5/12]!
    assert sp.expand(q1.subs(d, -d) - q0) == 0
    # q2(d) >= 295 > 0 everywhere!
    assert q2.subs(d, 0) == 295 > 0
    print(f"  [C1] PASS: Exact Moat Lemma verified symbolically on all |d| <= 5/12 "
          f"(min q0 = {float(q0_min):.2f} > 0, all 3 columns <= 125/1152).")

    # ------------------------------------------------------------------
    # C2. Exact matrix bounds for finite-N comparison bound V_N(0) <= 125/1152 + 2/sqrt(N)
    # ------------------------------------------------------------------
    # r_1(d) = (1/2)*(d - 1/10)^2 - 51/200 >= -51/200; max on [-5/12, 5/12] at endpoints < 0
    assert sp.expand(r[0] - (sp.Rational(1, 2) * (d - sp.Rational(1, 10))**2 - sp.Rational(51, 200))) == 0
    assert r[0].subs(d, sp.Rational(5, 12)) == sp.Rational(-59, 288) < 0
    assert r[0].subs(d, sp.Rational(-5, 12)) == sp.Rational(-35, 288) < 0
    # Hence every entry M_{ij}(d) in [-51/200, 1], column range <= 251/200 < 3/2:
    col_range_ub = sp.Integer(1) - sp.Rational(-51, 200)
    assert col_range_ub == sp.Rational(251, 200) < sp.Rational(3, 2)
    # ||xi_j||_2^2 <= 3 * ((1/2)*(3/2)^2)^2 * h^2 = (243/64)*h^2 < 4*h^2 -> quadratic step term <= 2*h^2/eta
    assert 3 * (sp.Rational(1, 2) * sp.Rational(3, 2)**2)**2 == sp.Rational(243, 64) < 4
    # At x = y = 0: Phi_eta^Delta(0) = -eta/6, D(V_0, U_bar) <= eta/2 -> V_N(0) <= 125/1152 + eta/3 + 2/(eta*N)
    # At eta = sqrt(6/N): eta/3 + 2/(eta*N) = 2*sqrt(6)/(3*sqrt(N)) < 2/sqrt(N) (since 24/9 = 8/3 < 4)
    assert sp.Rational(8, 3) < 4
    # Subdifferential emptiness at ties y_1 <= y_2 = y_3: 1/6 + 1/6 + 1/6 = 1/2 < 1
    assert 3 * sp.Rational(1, 6) == sp.Rational(1, 2) < 1
    # Check edge point (0, 5/6, 1/6) (d = -5/12): f_3 <= 80/1152 < 125/1152 (wait: at d = 5/12, w = (5/6, 0, 1/6))
    v_edge = [sp.Rational(1, 2) * sum(w[i].subs(d, sp.Rational(5, 12))
              * (M[i][j].subs(d, sp.Rational(5, 12)) - sum(w[k].subs(d, sp.Rational(5, 12)) * M[k][j].subs(d, sp.Rational(5, 12)) for k in range(3)))**2
              for i in range(3)) for j in range(3)]
    assert max(v_edge) < B_SINGLE
    print(f"  [C2] PASS: Exact non-smooth comparison constants verified "
          f"(col range <= 251/200 < 3/2, V_N(0) <= 125/1152 + 2*sqrt(6)/(3*sqrt(N))).")
    print("  PASS — deterministic checks for Theorem 8")


# ============================================================================
# PART D: ZERO-FLOAT EXACT PROOF OF BARRIER THEOREM B (3-FIXED-INSTANCE FLOOR)
# ============================================================================

def verify_k3_3inst_floor():
    print("=" * 72)
    print("THEOREM 9 (BARRIER B — 3-FIXED-INSTANCE FLOOR): Exact checks for > 543/5000")
    print("=" * 72)
    t0 = time.time()

    # ------------------------------------------------------------------
    # D1. Exact attainment at Theorem 2's triple:
    #     E*_3-inst(M_Thm2) = B_2 = (13*sqrt(13) - 46)/8
    # ------------------------------------------------------------------
    s13 = sp.sqrt(13)
    x = (s13 - 3) / 2
    B2 = sp.simplify((13 * s13 - 46) / 8)
    c1 = sp.simplify(2 * s13 - 7)
    c2 = sp.simplify(4 - s13)
    c3 = c2
    assert sp.simplify(c1 + c2 + c3 - 1) == 0
    assert c1 > 0 and c2 > 0

    # Shifted M_Thm2 = [[x+1, x, x], [0, 1, 0], [0, 0, 1]] (column shifts preserve column variances)
    b21, b31 = 1 + x, 1 + x
    b12, b32 = 1 - x, sp.Integer(1)
    b13, b23 = 1 - x, sp.Integer(1)

    def v_thm2(w1, w2, w3):
        v1 = sp.Rational(1, 2) * (w1 * w2 * b21**2 + w1 * w3 * b31**2 + w2 * w3 * (b21 - b31)**2)
        v2 = sp.Rational(1, 2) * (w1 * w2 * b12**2 + w2 * w3 * b32**2 + w1 * w3 * (b12 - b32)**2)
        v3 = sp.Rational(1, 2) * (w1 * w3 * b13**2 + w2 * w3 * b23**2 + w1 * w2 * (b13 - b23)**2)
        return [sp.simplify(v1), sp.simplify(v2), sp.simplify(v3)]

    t_s = sp.Symbol("t", real=True)
    # Slice 1 (w1 = c1): v1 is constant and strictly > B2
    vs1 = v_thm2(c1, t_s, 1 - c1 - t_s)
    assert sp.diff(vs1[0], t_s) == 0
    assert sp.simplify(vs1[0] - B2) > 0

    # Slice 2 (w2 = c2, w1 = t in [0, 1 - c2], w3 = 1 - c2 - t); Slice 3 identical by 2 <-> 3 symmetry
    vs2 = v_thm2(t_s, c2, 1 - c2 - t_s)
    t_star = x / 2
    assert t_star > 0 and sp.simplify((1 - c2) - t_star) > 0
    # Sub-interval [0, t_star]: v3 is strictly concave quadratic, v3(0) > B2, v3(t_star) == B2
    assert sp.Poly(sp.expand(vs2[2]), t_s).degree() == 2
    assert sp.simplify(sp.Poly(sp.expand(vs2[2]), t_s).LC()) < 0
    assert sp.simplify(vs2[2].subs(t_s, 0) - B2) > 0
    assert sp.simplify(vs2[2].subs(t_s, t_star) - B2) == 0
    # Sub-interval [t_star, 1 - c2]: v1 is strictly concave quadratic, v1(t_star) == B2, v1(1 - c2) > B2
    assert sp.Poly(sp.expand(vs2[0]), t_s).degree() == 2
    assert sp.simplify(sp.Poly(sp.expand(vs2[0]), t_s).LC()) < 0
    assert sp.simplify(vs2[0].subs(t_s, t_star) - B2) == 0
    assert sp.simplify(vs2[0].subs(t_s, 1 - c2) - B2) > 0
    print(f"  [D1] PASS: Exact attainment verified in SymPy: E*_3-inst(M_Thm2) = (13*sqrt(13)-46)/8 = {float(B2):.10f}.")

    # ------------------------------------------------------------------
    # D2. Exact SymPy localization & 4-cone flow-conservation identities
    #     Target T = 5431/50000 = 0.10862 > 543/5000 = 0.1086
    # ------------------------------------------------------------------
    T_s = sp.Rational(5431, 50000)
    B_SINGLE = sp.Rational(125, 1152)
    assert T_s > sp.Rational(543, 5000)
    # <= 2 distinct classes -> 2-class convexity bound gives >= 1/8 > T
    assert sp.Rational(1, 8) > T_s
    # Case B2 (p2 = 5/12, p1 >= 23/50): 2-row Cauchy >= 115/1052 > T
    assert sp.Rational(115, 1052) > T_s

    # Case B1 (p2 = 5/12, p1 in [5/12, 23/50]): H2(t) = 125/1152 + (6t-1)^2*(12t-5)^2/2592
    # Strictly increasing for t >= 5/12; check t = 89/200 gives > T:
    H2_b1 = B_SINGLE + (6 * t_s - 1)**2 * (12 * t_s - 5)**2 / 2592
    assert H2_b1.subs(t_s, sp.Rational(89, 200)) > T_s

    # Case A (p3 <= p2 <= p1 <= 5/12):
    # (a) bdry(z) = (5-z)^2*((z-1)^2 - 6)/1152 for z = 12*p1 in [4, 5]:
    z_s = sp.Symbol("z", real=True)
    bdry_z = (5 - z_s)**2 * ((z_s - 1)**2 - 6) / 1152
    assert sp.expand(sp.diff(bdry_z, z_s) - (-4 * z_s * (z_s - 4) * (5 - z_s) / 1152)) == 0
    # Hence strictly decreasing on z in [4, 5]; check p1 = 203/500 (z = 12*203/500 = 609/125) gives > T:
    assert B_SINGLE + bdry_z.subs(z_s, 12 * sp.Rational(203, 500)) > T_s

    # (b) w(p1, p2) = (p1 - p2)*(2*p1 + p2 - 1):
    #     Verify exact identity with u_max^2 - u^2 and partial derivatives:
    p1s, p2s = sp.symbols("p1 p2", real=True)
    u_max_s = (3 * p1s - 1) / 2
    u_s = p2s - (1 - p1s) / 2
    w_expr = sp.expand(u_max_s**2 - u_s**2)
    assert sp.expand(w_expr - (p1s - p2s) * (2 * p1s + p2s - 1)) == 0
    assert sp.expand(sp.diff(w_expr, p1s) - (4 * p1s - p2s - 1)) == 0  # >= 3*p1 - 1 > 0 on p1 >= 203/500
    assert sp.expand(sp.diff(w_expr, p2s) - (-(2 * p2s - (1 - p1s)))) == 0  # = -(p2 - p3) <= 0!
    w_corner = w_expr.subs({p1s: sp.Rational(203, 500), p2s: sp.Rational(9, 25)})
    assert w_corner == sp.Rational(989, 125000)
    assert B_SINGLE + 2 * w_corner**2 > T_s

    # (c) Verify exact flow-conservation & linear dual identity for BOTH cycle cones G_PLUS and G_MINUS!
    G_PLUS_INT = [
        [ 1, -1, -1,  1,  0,  0],  # c12:  gamma_12 = gamma_21 = 1 (sum = 2)
        [ 1,  0,  0,  0, -1,  0],  # c13:  gamma_13 = gamma_31 = 1 (sum = 2)
        [ 0,  0,  0,  1,  0, -1],  # c23:  gamma_23 = gamma_32 = 1 (sum = 2)
        [ 1,  0, -1,  1,  0, -1],  # c123: gamma_12 = gamma_23 = gamma_31 = 1 (sum = 3)
    ]
    G_MINUS_INT = [
        [ 1, -1, -1,  1,  0,  0],
        [ 1,  0,  0,  0, -1,  0],
        [ 0,  0,  0,  1,  0, -1],
        [ 1, -1,  0,  1, -1,  0],  # c132: gamma_13 = gamma_32 = gamma_21 = 1 (sum = 3)
    ]
    W4_INT = [2, 2, 2, 3]
    M_s = [[sp.Symbol(f"M{i}{j}") for j in range(3)] for i in range(3)]
    # Check each cycle generator's sum_{i!=j} gamma_{ij}*(M_{ii} - M_{ij}) equals sum_j (g^{(j)})^T M_{.j}
    # where g^{(j)}_3 = -(g^{(j)}_1 + g^{(j)}_2) (automatic 1^T g^{(j)} = 0)!
    cycle_edges = [
        ([(0, 1), (1, 0)], G_PLUS_INT[0], 2),
        ([(0, 2), (2, 0)], G_PLUS_INT[1], 2),
        ([(1, 2), (2, 1)], G_PLUS_INT[2], 2),
        ([(0, 1), (1, 2), (2, 0)], G_PLUS_INT[3], 3),
        ([(0, 2), (2, 1), (1, 0)], G_MINUS_INT[3], 3),
    ]
    for edges, g_row, w_sum in cycle_edges:
        assert len(edges) == w_sum
        lhs_cyc = sum(M_s[i][i] - M_s[i][j] for i, j in edges)
        rhs_cyc = sp.Integer(0)
        for j in range(3):
            g1, g2 = g_row[2 * j], g_row[2 * j + 1]
            g3 = -(g1 + g2)
            rhs_cyc += g1 * M_s[0][j] + g2 * M_s[1][j] + g3 * M_s[2][j]
        assert sp.expand(lhs_cyc - rhs_cyc) == 0
    print("  [D2] PASS: Exact localization (B2, B1, A) and 5-cycle dual identities verified symbolically.")

    # ------------------------------------------------------------------
    # D3. 100% pure-Fraction verification of k3_thm9_certificate.json
    # ------------------------------------------------------------------
    cert_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "k3_thm9_certificate.json")
    with open(cert_path, "r", encoding="utf-8") as fp:
        cert = json.load(fp)

    T_q = p2f(cert["target"])
    assert T_q == Fraction(5431, 50000) and T_q > Fraction(543, 5000)
    D_AB = int(cert["D_AB"])
    D_C = int(cert["D_C"])
    assert D_AB > 0 and D_C > 0

    c_B1 = [p2f(x) for x in cert["c_B1"]]
    c_A = [p2f(x) for x in cert["c_A"]]
    assert sum(c_B1) == 1 and all(0 < x < 1 for x in c_B1)
    assert sum(c_A) == 1 and all(0 < x < 1 for x in c_A)

    b1_lo, b1_hi = p2f(cert["b1_p1_range"][0]), p2f(cert["b1_p1_range"][1])
    assert b1_lo == Fraction(5, 12) and b1_hi == Fraction(89, 200)
    ab = cert["a_bounds"]
    a_p1_lo, a_p1_hi, a_p2_lo = p2f(ab["p1_lo"]), p2f(ab["p1_hi"]), p2f(ab["p2_lo"])
    assert a_p1_lo == Fraction(203, 500) and a_p1_hi == Fraction(5, 12) and a_p2_lo == Fraction(9, 25)

    def q_slice(c_vec, r, s_q):
        cr = c_vec[r]
        R = 1 - cr
        if r == 0:
            return (cr, s_q, R - s_q)
        elif r == 1:
            return (s_q, cr, R - s_q)
        else:
            return (s_q, R - s_q, cr)

    leaf_count = 0
    worst_psi = Fraction(1)

    def verify_leaf_vertices(p_verts, q_verts, node):
        nonlocal leaf_count, worst_psi
        assert node[0] == "L"
        _, wi, sgn, ci = node
        assert len(wi) == 6 and all(isinstance(v, int) and v >= 0 for v in wi) and sum(wi) == D_AB
        assert sgn in (1, -1)
        assert len(ci) == 4 and all(isinstance(v, int) and v >= 0 for v in ci)

        G_int = G_PLUS_INT if sgn == 1 else G_MINUS_INT
        g_frac = [Fraction(sum(ci[k] * G_int[k][m] for k in range(4)), D_C) for m in range(6)]
        wsum = Fraction(sum(ci[k] * W4_INT[k] for k in range(4)), D_C)
        A_f = [Fraction(wi[j], D_AB) for j in range(3)]
        B_f = [Fraction(wi[3 + j], D_AB) for j in range(3)]

        for pv in p_verts:
            p1, p2, p3 = pv
            assert p1 >= 0 and p2 >= 0 and p3 >= 0 and p1 + p2 + p3 == 1
            pp00, pp01, pp11 = p1 * (1 - p1), -p1 * p2, p2 * (1 - p2)
            for qv in q_verts:
                q1, q2, q3 = qv
                assert q1 >= 0 and q2 >= 0 and q3 >= 0 and q1 + q2 + q3 == 1
                qq00, qq01, qq11 = q1 * (1 - q1), -q1 * q2, q2 * (1 - q2)
                quad = Fraction(0)
                for j in range(3):
                    q00 = A_f[j] * pp00 + B_f[j] * qq00
                    q01 = A_f[j] * pp01 + B_f[j] * qq01
                    q11 = A_f[j] * pp11 + B_f[j] * qq11
                    det = q00 * q11 - q01 * q01
                    assert q00 > 0 and det > 0, f"Non-PD Q_{j} at leaf {leaf_count}"
                    g1, g2 = g_frac[2 * j], g_frac[2 * j + 1]
                    quad += (q11 * g1 * g1 - 2 * q01 * g1 * g2 + q00 * g2 * g2) / det
                psi = wsum - quad / 2
                assert psi >= T_q, f"Leaf {leaf_count} failed: {float(psi):.10f} < {float(T_q):.10f}"
                if psi < worst_psi:
                    worst_psi = psi
        leaf_count += 1

    def check_b1(node, r, p1a, p1b, sa, sb):
        tag = node[0]
        if tag == "L":
            p_verts = [(p1a, Fraction(5, 12), Fraction(7, 12) - p1a),
                       (p1b, Fraction(5, 12), Fraction(7, 12) - p1b)]
            q_verts = [q_slice(c_B1, r, sa), q_slice(c_B1, r, sb)]
            verify_leaf_vertices(p_verts, q_verts, node)
        elif tag == "SP":
            mid = (p1a + p1b) / 2
            check_b1(node[1], r, p1a, mid, sa, sb)
            check_b1(node[2], r, mid, p1b, sa, sb)
        elif tag == "SQ":
            mid = (sa + sb) / 2
            check_b1(node[1], r, p1a, p1b, sa, mid)
            check_b1(node[2], r, p1a, p1b, mid, sb)
        else:
            raise AssertionError(f"Unknown B1 node tag {tag}")

    def check_a(node, r, tri, sa, sb):
        tag = node[0]
        if tag == "L":
            p_verts = [(v[0], v[1], 1 - v[0] - v[1]) for v in tri]
            q_verts = [q_slice(c_A, r, sa), q_slice(c_A, r, sb)]
            verify_leaf_vertices(p_verts, q_verts, node)
        elif tag == "ST":
            _, i, j, left, right = node
            assert i in (0, 1, 2) and j in (0, 1, 2) and i != j
            mid = ((tri[i][0] + tri[j][0]) / 2, (tri[i][1] + tri[j][1]) / 2)
            t1 = list(tri); t1[j] = mid
            t2 = list(tri); t2[i] = mid
            check_a(left, r, t1, sa, sb)
            check_a(right, r, t2, sa, sb)
        elif tag == "SQ":
            mid = (sa + sb) / 2
            check_a(node[1], r, tri, sa, mid)
            check_a(node[2], r, tri, mid, sb)
        else:
            raise AssertionError(f"Unknown A node tag {tag}")

    assert len(cert["b1_trees"]) == 3
    for r in range(3):
        check_b1(cert["b1_trees"][r], r, b1_lo, b1_hi, Fraction(0), 1 - c_B1[r])
    b1_leaves = leaf_count

    tris_A = [
        [(a_p1_lo, a_p1_lo), (a_p1_hi, a_p1_hi), (a_p1_hi, a_p2_lo)],
        [(a_p1_lo, a_p1_lo), (a_p1_hi, a_p2_lo), (a_p1_lo, a_p2_lo)],
    ]
    assert len(cert["a_trees"]) == 3
    for r in range(3):
        assert len(cert["a_trees"][r]) == 2
        for tr, tri in zip(cert["a_trees"][r], tris_A):
            check_a(tr, r, tri, Fraction(0), 1 - c_A[r])
    a_leaves = leaf_count - b1_leaves
    assert (b1_leaves, a_leaves) == (968, 6440)

    print(f"  [D3] PASS: Pure-Fraction concave-dual certificate verified in {time.time() - t0:.2f}s!")
    print(f"       Total exact leaves = {leaf_count} (Case B1 = {b1_leaves}, Case A = {a_leaves}),")
    print(f"       Worst vertex Psi(p, q) = {float(worst_psi):.10f} >= 5431/50000 = 0.1086200000 > 543/5000!")
    print("  PASS — deterministic checks for Theorem 9")


def verify_all_k3_exact():
    verify_k3_strict_separation()
    verify_k3_sharp_converse()
    verify_k3_hji_ceiling()
    verify_k3_3inst_floor()


if __name__ == "__main__":
    verify_all_k3_exact()
    print("\nK=3 deterministic checks passed (Theorems 6–9).")

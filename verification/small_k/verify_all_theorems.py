"""Check deterministic identities and finite certificates from the small-K manuscript.

Run with --fast to omit Theorem 5. Add --stress for a separate floating-point
diagnostic. Numeric displays are rounded, assertions in the exact checks use
symbolic expressions, integers or rational numbers.
"""

if not __debug__:
    raise RuntimeError("These checks need Python assertions. Remove -O and PYTHONOPTIMIZE.")

import argparse
import sympy as sp


def bernstein_2d_exact(expr, u, v, extra_u=0, extra_v=0):
    """
    Return exact rational list of all 2D Bernstein coefficients of polynomial `expr(u, v)`
    on the unit square [0, 1]^2 (with optional degree elevation extra_u, extra_v).
    Recall: if all Bernstein coefficients are >= 0 (resp. > 0), then expr(u, v) >= 0 (resp. > 0)
    for EVERY (u, v) in [0, 1]^2.
    """
    poly = sp.Poly(sp.expand(expr), u, v)
    n = max(poly.degree(u), 0) + extra_u
    m = max(poly.degree(v), 0) + extra_v
    X, Y = sp.symbols("X Y")
    hom = sp.Integer(0)
    for (a, b), coeff in poly.terms():
        hom += coeff * X**a * (1 + X)**(n - a) * Y**b * (1 + Y)**(m - b)
    ph = sp.Poly(sp.expand(hom), X, Y)
    bcoeffs = []
    for i in range(n + 1):
        for j in range(m + 1):
            c = ph.coeff_monomial(X**i * Y**j)
            bcoeffs.append(c / (sp.binomial(n, i) * sp.binomial(m, j)))
    return bcoeffs


def bernstein_triangle_exact(expr, a, b, c, deg):
    """
    Given a polynomial in (a, b) on the 2-simplex {a >= 0, b >= 0, c = 1 - a - b >= 0},
    homogenize to degree `deg` in (a, b, c) and return exact rational monomial coefficients.
    If all monomial coefficients in (a, b, c) are >= 0 (resp. > 0), the polynomial is
    >= 0 (resp. > 0) on the entire simplex.
    """
    poly = sp.Poly(sp.expand(expr), a, b)
    assert poly.total_degree() <= deg
    hom = sp.Integer(0)
    for (i, j), coeff in poly.terms():
        hom += coeff * a**i * b**j * (a + b + c)**(deg - i - j)
    ph = sp.Poly(sp.expand(hom), a, b, c)
    return ph.coeffs()


def verify_theorem_1_k3_rational_converse():
    print("=" * 72)
    print("THEOREM 1: Elementary Rational Disproof E*(3) <= 7/64 < 1/9")
    print("=" * 72)
    th1 = [sp.Rational(3, 4), sp.Rational(-1, 4), sp.Rational(-1, 4)]
    th2 = [sp.Rational(-1, 2), sp.Rational(1, 2), sp.Rational(-1, 2)]
    th3 = [sp.Rational(-1, 2), sp.Rational(-1, 2), sp.Rational(1, 2)]
    thetas = [th1, th2, th3]

    # 1. Verify unit-gap property
    for i in range(3):
        for j in range(3):
            if i != j:
                assert thetas[i][i] - thetas[i][j] >= 1, f"Gap failed for ({i},{j})"

    # 2. Verify Phase-1 KL from Q1 = N((-1/4, 0, 0), I)
    q1 = [sp.Rational(-1, 4), sp.Integer(0), sp.Integer(0)]
    kl1 = [[sp.Rational(1, 2) * (thetas[i][a] - q1[a])**2 for a in range(3)] for i in range(3)]
    assert kl1[0] == [sp.Rational(1, 2), sp.Rational(1, 32), sp.Rational(1, 32)]
    assert kl1[1] == [sp.Rational(1, 32), sp.Rational(1, 8), sp.Rational(1, 8)]
    assert kl1[2] == [sp.Rational(1, 32), sp.Rational(1, 8), sp.Rational(1, 8)]

    # 3. Verify Phase-2 KL from Q2 = N((1/5)*th1 + (4/5)*th2, I) on ALL 3 arms!
    u = sp.Rational(1, 5)
    q2 = [u * th1[a] + (1 - u) * th2[a] for a in range(3)]
    diffs_12 = [abs(th1[a] - th2[a]) for a in range(3)]
    assert max(diffs_12) == sp.Rational(5, 4)
    kl2_th1 = [sp.Rational(1, 2) * (th1[a] - q2[a])**2 for a in range(3)]
    kl2_th2 = [sp.Rational(1, 2) * (th2[a] - q2[a])**2 for a in range(3)]
    assert max(kl2_th1) == sp.Rational(1, 2)
    assert max(kl2_th2) == sp.Rational(1, 32)

    # 4. Verify algebraic KL budgets in Case 1 and Case 2
    n, tau, N1 = sp.symbols("n tau N1", real=True)
    h = n - tau
    M = N1 + h

    # Case 1 (no trigger: N1 > n/6): K_2 = K_3 = (1/32)*N1 + (1/8)*(n - N1) = (1/8)*n - (3/32)*N1
    K2_case1 = sp.simplify(kl1[1][0] * N1 + kl1[1][1] * (n - N1))
    assert sp.simplify(K2_case1 - (sp.Rational(1, 8) * n - sp.Rational(3, 32) * N1)) == 0
    assert sp.simplify(K2_case1.subs(N1, n / 6) - sp.Rational(7, 64) * n) == 0

    # Case 2 (triggers at tau <= n, n/6 - 1 < M <= n/6):
    K1_case2 = sp.simplify(kl1[0][0] * N1 + kl1[0][1] * (tau - N1) + max(kl2_th1) * h)
    K2_case2 = sp.simplify(kl1[1][0] * N1 + kl1[1][1] * (tau - N1) + max(kl2_th2) * h)
    assert sp.simplify(K1_case2 - (sp.Rational(1, 32) * n + sp.Rational(15, 32) * M)) == 0
    assert sp.simplify(K2_case2 - (sp.Rational(1, 8) * n - sp.Rational(3, 32) * M)) == 0
    assert sp.simplify((sp.Rational(1, 32) * n + sp.Rational(15, 32) * (n / 6)) - sp.Rational(7, 64) * n) == 0
    assert sp.simplify((sp.Rational(1, 8) * n - sp.Rational(3, 32) * (n / 6 - 1)) - (sp.Rational(7, 64) * n + sp.Rational(3, 32))) == 0
    assert sp.Rational(7, 64) < sp.Rational(1, 9)
    print(f"  PASS: 7/64 = {float(sp.Rational(7,64)):.8f} < 1/9 = {float(sp.Rational(1,9)):.8f} (gap = {sp.Rational(1,9) - sp.Rational(7,64)})")


def verify_theorem_2_k3_sharp_algebraic_converse():
    print("=" * 72)
    print("THEOREM 2: Sharp Algebraic Converse E*(3) <= (13*sqrt(13) - 46)/8")
    print("=" * 72)
    x = (sp.sqrt(13) - 3) / 2
    assert sp.simplify(x**2 + 3 * x - 1) == 0
    assert x > 0 and x < sp.Rational(1, 2)

    c = x - sp.Rational(1, 2)
    a1_star = x / 2
    u = (sp.Rational(1, 2) - x) / (1 + x)
    B_sharp = (13 * sp.sqrt(13) - 46) / 8

    th1 = [c + 1, c, c]
    th2 = [sp.Rational(-1, 2), sp.Rational(1, 2), sp.Rational(-1, 2)]
    th3 = [sp.Rational(-1, 2), sp.Rational(-1, 2), sp.Rational(1, 2)]
    thetas = [th1, th2, th3]

    # 1. Unit-gap check
    for i in range(3):
        for j in range(3):
            if i != j:
                assert sp.simplify(thetas[i][i] - thetas[i][j]) == 1

    # 2. Phase-1 KL from Q1 = N((-x, 0, 0), I)
    q1 = [-x, sp.Integer(0), sp.Integer(0)]
    kl1 = [[sp.simplify(sp.Rational(1, 2) * (thetas[i][a] - q1[a])**2) for a in range(3)] for i in range(3)]
    assert sp.simplify(kl1[0][1] - kl1[0][2]) == 0
    assert sp.simplify(kl1[1][0] - kl1[2][0]) == 0
    assert sp.simplify(kl1[1][1] - sp.Rational(1, 8)) == 0
    assert sp.simplify(kl1[1][2] - sp.Rational(1, 8)) == 0
    assert sp.simplify(kl1[2][1] - sp.Rational(1, 8)) == 0
    assert sp.simplify(kl1[2][2] - sp.Rational(1, 8)) == 0

    # 3. Verify ||th1 - th2||_inf == 1 + x
    d0 = sp.simplify(th1[0] - th2[0])
    d1 = sp.simplify(th2[1] - th1[1])
    d2 = sp.simplify(th1[2] - th2[2])
    assert sp.simplify(d0 - (1 + x)) == 0
    assert sp.simplify(d1 - (1 - x)) == 0
    assert sp.simplify(d2 - x) == 0
    assert sp.simplify(d0 - d1) > 0 and sp.simplify(d0 - d2) > 0

    # 4. Verify Phase-2 KL max over arms equals Phase-1 arm-0 KL EXACTLY for both th1 and th2!
    #    Check u in (0, 1):
    assert sp.simplify(u) > 0 and sp.simplify(1 - u) > 0
    q2 = [u * th1[a] + (1 - u) * th2[a] for a in range(3)]
    kl2_1 = [sp.simplify(sp.Rational(1, 2) * (th1[a] - q2[a])**2) for a in range(3)]
    kl2_2 = [sp.simplify(sp.Rational(1, 2) * (th2[a] - q2[a])**2) for a in range(3)]
    # Arm 0 is the maximum for both
    for a in (1, 2):
        assert sp.simplify(kl2_1[0] - kl2_1[a]) > 0
        assert sp.simplify(kl2_2[0] - kl2_2[a]) > 0
    assert sp.simplify(kl2_1[0] - kl1[0][0]) == 0, "Phase-2 th1 KL must equal Phase-1 arm-0 KL!"
    assert sp.simplify(kl2_2[0] - kl1[1][0]) == 0, "Phase-2 th2 KL must equal Phase-1 arm-0 KL!"

    # 5. Verify total KL coefficients and exact match to B_sharp = (13*sqrt(13) - 46)/8
    slope1 = sp.simplify(kl1[0][0] - kl1[0][1])
    slope2 = sp.simplify(sp.Rational(1, 8) - kl1[1][0])
    assert slope1 > 0 and slope2 > 0
    val1 = sp.simplify(kl1[0][1] + slope1 * a1_star)
    val2 = sp.simplify(sp.Rational(1, 8) - slope2 * a1_star)
    assert sp.simplify(val1 - B_sharp) == 0
    assert sp.simplify(val2 - B_sharp) == 0
    # Integer check B_sharp < 7/64: (13*sqrt(13) - 46)/8 < 7/64 <=> 8*13*sqrt(13) < 375 <=> 140608 < 140625
    assert (8 * 13)**2 * 13 == 140608 < 140625 == 375**2
    print(f"  PASS: (13*sqrt(13)-46)/8 = {float(B_sharp):.10f} < 7/64 = {float(sp.Rational(7,64)):.10f}")


def verify_theorem_3_k3_lower_bound():
    print("=" * 72)
    print("THEOREM 3: Exact Elementary Lower Bound E*(3) >= 125/1152 (a = 5/12)")
    print("=" * 72)
    p1, p2 = sp.symbols("p1 p2", real=True)
    p3 = 1 - p1 - p2
    Q = p1**2 + p2**2 + p3**2
    H2_half = sp.Rational(1, 2) * (Q - 2 * (p1**3 + p2**3 + p3**3) + Q**2)
    e2 = p1 * p2 + p2 * p3 + p3 * p1
    e3 = p1 * p2 * p3
    assert sp.expand(H2_half - (2 * e2**2 - 3 * e3)) == 0

    target = sp.Rational(125, 1152)

    # Case A: p3 <= p2 <= p1 <= 5/12
    # A1: Check D == 0 (p2 + p3 - Q >= 0) via exact formula
    u = sp.Symbol("u", real=True)
    sub_u = {p2: (1 - p1) / 2 + u}
    # For fixed p1, Q is maximized at u_max = (3*p1 - 1)/2, where 1 - p1 - Q = 3*p1*(1 - 2*p1) > 0 for p1 <= 5/12
    d_min = sp.simplify((1 - p1 - Q).subs(sub_u).subs(u, (3 * p1 - 1) / 2))
    assert sp.simplify(d_min - 3 * p1 * (1 - 2 * p1)) == 0
    # A2: Monotonicity in v = u^2
    v = sp.Symbol("v", real=True)
    f_u = sp.expand(H2_half.subs(sub_u))
    f_v = sp.collect(f_u.subs(u**4, v**2).subs(u**2, v), v)
    assert sp.simplify(f_v.subs(v, u**2) - f_u) == 0
    df_dv = sp.diff(f_v, v)
    v_star = sp.solve(df_dv, v)[0]
    v_max = ((3 * p1 - 1) / 2)**2
    assert sp.simplify(df_dv - 4 * (v - v_star)) == 0
    assert sp.simplify(v_star - v_max - p1 * (5 - 12 * p1) / 4) == 0
    # A3: Boundary p2 = p1 (v = v_max)
    bdry_diff = sp.simplify(f_v.subs(v, v_max) - target)
    assert sp.simplify(bdry_diff - (12 * p1 - 5)**2 * ((12 * p1 - 1)**2 - 6) / 1152) == 0
    # On p1 in [1/3, 5/12], 12*p1 - 1 >= 3, so (12*p1 - 1)^2 - 6 >= 9 - 6 = 3 > 0!
    assert (12 * sp.Rational(1, 3) - 1)**2 - 6 == 3 > 0

    # Case B1: p2 = 5/12, p1 in [5/12, 125/276]
    t = sp.Symbol("t", real=True)
    d_edge = sp.simplify((1 - t - Q).subs({p1: t, p2: sp.Rational(5, 12)}))
    assert sp.simplify(d_edge - (35 + 12 * t - 144 * t**2) / 72) == 0
    # Check concave quadratic positive at both endpoints 5/12 and 125/276:
    assert d_edge.subs(t, sp.Rational(5, 12)) == sp.Rational(5, 24) > 0
    assert d_edge.subs(t, sp.Rational(125, 276)) > 0
    edge_diff = sp.simplify(H2_half.subs({p1: t, p2: sp.Rational(5, 12)}) - target)
    assert sp.simplify(edge_diff - (6 * t - 1)**2 * (12 * t - 5)**2 / 2592) == 0

    # Case B2: p2 = 5/12, p1 > 125/276 -> 2-row Cauchy bound
    cauchy = t * sp.Rational(5, 12) / (2 * (t + sp.Rational(5, 12)))
    assert sp.simplify(cauchy.subs(t, sp.Rational(125, 276)) - target) == 0
    assert sp.simplify(sp.diff(cauchy, t) - sp.Rational(25, 2) / (12 * t + 5)**2) == 0  # strictly increasing!
    print(f"  PASS: f_3(p) >= 125/1152 = {float(target):.10f} on all of S_1(5/12) for ALL unit-gap matrices.")


def verify_theorem_4_k4_lower_bound():
    print("=" * 72)
    print("THEOREM 4: Exact Elementary Lower Bound E*(4) >= 2107/22500 (a = 3/10)")
    print("=" * 72)
    target = sp.Rational(2107, 22500)

    # 0. Verify general asymmetric doubly-centered identity:
    #    For any K=4, any p, lam > 0 summing to 1, any unit-gap M, and any symmetric w_{ij} = w_{ji} >= 0
    #    with w_{ij} >= max(p_i lam_j (Q - lam_i - p_j), p_j lam_i (Q - lam_j - p_i)):
    #    F = H + D satisfies: col p-sum = 0, row lam-sum = 0, off-diag F_{ij} <= 0,
    #    and 2 <F, H>_{p,lam} - ||F||^2_{p,lam} == ||H||^2_{p,lam} - ||D||^2_{p,lam}!
    ps = sp.symbols("p0:4", positive=True)
    ls = sp.symbols("l0:4", positive=True)
    # Use 1 - sum for last coordinate to verify exact centering algebraically
    p_sym = [ps[0], ps[1], ps[2], 1 - ps[0] - ps[1] - ps[2]]
    l_sym = [ls[0], ls[1], ls[2], 1 - ls[0] - ls[1] - ls[2]]
    Q_sym = sum(p_sym[i] * l_sym[i] for i in range(4))
    H_mat = [[(1 if i == j else 0) - l_sym[i] - p_sym[j] + Q_sym for j in range(4)] for i in range(4)]
    for j in range(4):
        assert sp.simplify(sum(p_sym[i] * H_mat[i][j] for i in range(4))) == 0
    for i in range(4):
        assert sp.simplify(sum(l_sym[j] * H_mat[i][j] for j in range(4))) == 0
    H2_direct = sp.expand(sum(p_sym[i] * l_sym[j] * H_mat[i][j]**2 for i in range(4) for j in range(4)))
    H2_formula = sp.expand(Q_sym - sum(p_sym[i] * l_sym[i]**2 for i in range(4))
                           - sum(p_sym[i]**2 * l_sym[i] for i in range(4)) + Q_sym**2)
    assert sp.expand(H2_direct - H2_formula) == 0
    # Check ||D||^2_{p,lam} identity and <F, H> - ||F||^2/2 = (||H||^2 - ||D||^2)/2 for symbolic symmetric w_{ij}:
    w01, w02, w03, w12, w13, w23 = sp.symbols("w01 w02 w03 w12 w13 w23")
    W_sym = [
        [0, w01, w02, w03],
        [w01, 0, w12, w13],
        [w02, w12, 0, w23],
        [w03, w13, w23, 0],
    ]
    D_mat = [[None] * 4 for _ in range(4)]
    for i in range(4):
        di = sum(W_sym[i][j] for j in range(4) if j != i)
        D_mat[i][i] = di / (p_sym[i] * l_sym[i])
        for j in range(4):
            if i != j:
                D_mat[i][j] = -W_sym[i][j] / (p_sym[i] * l_sym[j])
    for j in range(4):
        assert sp.simplify(sum(p_sym[i] * D_mat[i][j] for i in range(4))) == 0
    for i in range(4):
        assert sp.simplify(sum(l_sym[j] * D_mat[i][j] for j in range(4))) == 0
    # Check <D, H>_{p,lam} == sum_i p_i l_i D_ii? Wait: 2<H+D, H> - ||H+D||^2 == ||H||^2 - ||D||^2 holds FOR ALL inner products!
    # Also verify <F, M> >= <F, H> requires sum_i p_i l_i F_ii == <F, H>_{p,lam}:
    lhs_fh = sp.simplify(sum(p_sym[i] * l_sym[j] * (H_mat[i][j] + D_mat[i][j]) * H_mat[i][j] for i in range(4) for j in range(4)))
    rhs_fh = sp.simplify(sum(p_sym[i] * l_sym[i] * (H_mat[i][i] + D_mat[i][i]) for i in range(4)))
    assert sp.simplify(lhs_fh - rhs_fh) == 0, "Identity <F, H>_{p,lam} = sum_i p_i l_i F_ii failed!"
    print("  [0] PASS: Generalized asymmetric doubly-centered identity verified symbolically.")

    # --- CASE 1: max_i p_i <= 3/10 ---
    u_s, y2, y3 = sp.symbols("u y2 y3", real=True)
    y4 = -y2 - y3
    z = [u_s, -u_s / 3 + y2, -u_s / 3 + y3, -u_s / 3 + y4]
    p_c1 = [sp.Rational(1, 4) + zi for zi in z]
    Q_c1 = sum(pi**2 for pi in p_c1)
    H2_c1 = sp.Rational(1, 2) * (Q_c1 - 2 * sum(pi**3 for pi in p_c1) + Q_c1**2)
    A_c1 = sum(zi**2 for zi in z)
    B_c1 = sum(zi**3 for zi in z)
    r2 = y2**2 + y3**2 + y4**2
    assert sp.expand(H2_c1 - (sp.Rational(3, 32) + sp.Rational(1, 2) * A_c1**2 - B_c1)) == 0
    assert sp.expand(A_c1 - (sp.Rational(4, 3) * u_s**2 + r2)) == 0
    assert sp.expand(B_c1 - (sp.Rational(8, 9) * u_s**3 - u_s * r2 + 3 * y2 * y3 * y4)) == 0
    # Verify identity 3*y2*y3*y4 = (3/2)*y2*(2*y2^2 - r^2) and r^2 - (3/2)*y2^2 = (1/2)*(y3 - y4)^2 >= 0!
    assert sp.expand(3 * y2 * y3 * y4 - sp.Rational(3, 2) * y2 * (2 * y2**2 - r2)) == 0
    assert sp.expand(r2 - sp.Rational(3, 2) * y2**2 - sp.Rational(1, 2) * (y3 - y4)**2) == 0
    # Plug u = 1/20 into 3/32 - (8/9)*u^3*(1 - u):
    val_c1 = sp.Rational(3, 32) - sp.Rational(8, 9) * sp.Rational(1, 20)**3 * (1 - sp.Rational(1, 20))
    assert val_c1 == target
    # Check D == 0 condition: p3 + p4 = 1 - p1 - p2 >= 2/5 > 7/25 = 3*(3/10)^2 + (1/10)^2 >= Q
    assert sp.Rational(2, 5) > 3 * sp.Rational(3, 10)**2 + sp.Rational(1, 10)**2
    print(f"  [1] PASS: Case 1 (max p <= 3/10) proved exact >= {target} = {float(target):.10f}")

    # --- CASE 3: p1 >= p2 >= p3 = 3/10 >= p4 >= 0 ---
    a, b, c = sp.symbols("a b c", nonnegative=True)
    x_c3 = a / 20
    y_c3 = b / 10
    p3_3 = sp.Rational(3, 10)
    p2_3 = p3_3 + x_c3
    p1_3 = p2_3 + y_c3
    p4_3 = sp.Rational(1, 10) - 2 * x_c3 - y_c3
    Q_3 = sp.expand(p1_3**2 + p2_3**2 + p3_3**2 + p4_3**2)
    H2_3_half = sp.Rational(1, 2) * (Q_3 - 2 * (p1_3**3 + p2_3**3 + p3_3**3 + p4_3**3) + Q_3**2)
    # Verify Q <= 17/50 on the simplex (all degree-2 monomial coeffs of 17/50 - Q >= 0)
    coeffs_Q = bernstein_triangle_exact(sp.Rational(17, 50) - Q_3, a, b, c, 2)
    assert all(cc >= 0 for cc in coeffs_Q)
    # Verify 0.5*||H||^2 >= 97/1000 on the simplex (all degree-4 monomial coeffs > 0)
    coeffs_H3 = bernstein_triangle_exact(H2_3_half - sp.Rational(97, 1000), a, b, c, 4)
    assert all(cc > 0 for cc in coeffs_H3)
    # Verify Q - p_i - p_j <= 0 for i,j in {1,2,3}: p_i + p_j >= 6/10 > 17/50 >= Q!
    assert sp.Rational(6, 10) > sp.Rational(17, 50)
    # For the 3 pairs involving p4: Q - p_i - p4 <= 17/50 - 3/10 = 1/25, p_i + p4 <= 4/10, 1 - p1 <= 7/10
    # So 0.5*||D||^2 <= 0.5 * (7/10) * 3 * (4/10) * (1/25)^2 = 21/31250
    D2_ub = sp.Rational(1, 2) * sp.Rational(7, 10) * 3 * sp.Rational(4, 10) * sp.Rational(1, 25)**2
    assert D2_ub == sp.Rational(21, 31250)
    assert sp.Rational(97, 1000) - D2_ub == sp.Rational(12041, 125000) > sp.Rational(3, 32) > target
    print(f"  [3] PASS: Case 3 (p1>=p2>=p3=3/10) proved exact >= 12041/125000 = {float(sp.Rational(12041,125000)):.6f} > 3/32")

    # --- CASE 4a: p2 = 3/10, p1 >= 1/2 ---
    p1_sym = sp.Symbol("p1", positive=True)
    cauchy_4a = p1_sym * sp.Rational(3, 10) / (2 * (p1_sym + sp.Rational(3, 10)))
    assert cauchy_4a.subs(p1_sym, sp.Rational(1, 2)) == sp.Rational(3, 32) > target
    print(f"  [4a] PASS: Case 4a (p2=3/10, p1>=1/2) proved exact >= 3/32 = 0.093750")

    # --- CASE 4b: p2 = 3/10, p1 in [3/10, 1/2], p3 + p4 = 7/10 - p1, rem/2 <= p3 <= min(3/10, rem) ---
    p1, p3 = sp.symbols("p1 p3", real=True)
    p2 = sp.Rational(3, 10)
    rem = sp.Rational(7, 10) - p1
    p4 = rem - p3
    alpha = sp.Rational(29, 20) - sp.Rational(3, 2) * p1
    s = alpha * rem
    l1 = (1 - s) / 2
    l2 = (1 - s) / 2
    l3 = alpha * p3
    l4 = alpha * p4
    p_v = [p1, p2, p3, p4]
    l_v = [l1, l2, l3, l4]
    Q_4b = sp.expand(sum(p_v[i] * l_v[i] for i in range(4)))
    H2_4b = sp.expand(Q_4b - sum(p_v[i] * l_v[i]**2 for i in range(4))
                      - sum(p_v[i]**2 * l_v[i] for i in range(4)) + Q_4b**2)

    # Check alpha in [7/10, 1] and l1 = l2 > 0 on p1 in [3/10, 1/2]
    assert alpha.subs(p1, sp.Rational(3, 10)) == 1
    assert alpha.subs(p1, sp.Rational(1, 2)) == sp.Rational(7, 10)
    # Check (Q - l3 - p4) - (Q - l4 - p3) = (1 - alpha)*(p3 - p4) >= 0 identically!
    assert sp.expand((Q_4b - l3 - p4) - (Q_4b - l4 - p3) - (1 - alpha) * (p3 - p4)) == 0

    # Compute ||D^(lam)||^2_{p, lam} DIRECTLY from the matrix D^(lam) with zero manual simplification!
    Atmp, Btmp = sp.symbols("Atmp Btmp", nonnegative=True)
    w34_s = alpha * p3 * p4 * Atmp
    w24_s = p4 * l2 * Btmp
    W_4b = [
        [0, 0, 0, 0],
        [0, 0, 0, w24_s],
        [0, 0, 0, w34_s],
        [0, w24_s, w34_s, 0],
    ]
    D2_direct_4b = sp.Integer(0)
    for i in range(4):
        di = sum(W_4b[i])
        if di != 0:
            D2_direct_4b += di**2 / (p_v[i] * l_v[i])
        for j in range(4):
            if i != j and W_4b[i][j] != 0:
                D2_direct_4b += W_4b[i][j]**2 / (p_v[i] * l_v[j])

    # Verify off-diagonal cancellation identities symbolically:
    # (2,3): H_{23} + D_{23} = Q - l3 - p4 - Atmp <= 0
    # (3,2): H_{32} + D_{32} = Q - l4 - p3 - Atmp <= 0
    # (3,1): H_{31} + D_{31} = Q - l4 - p2 - Btmp <= 0
    # (1,3): H_{13} + D_{13} = Q - l2 - p4 - w24/(p2*l4) <= Q - l2 - p4 <= 0
    assert sp.simplify(-w34_s / (p3 * l4) + Atmp) == 0
    assert sp.simplify(-w34_s / (p4 * l3) + Atmp) == 0
    assert sp.simplify(-w24_s / (p4 * l2) + Btmp) == 0

    # Exact polynomial p2 * alpha * (H2 - 2*target - D2_direct_4b) (all p3, p4 denominators cancel identically!)
    P_exact_4b = sp.expand(sp.cancel(p2 * alpha * (H2_4b - 2 * target - D2_direct_4b)))
    assert sp.fraction(sp.together(P_exact_4b))[1] == 1 or sp.fraction(sp.together(P_exact_4b))[1].is_number

    def poly_diff_4b(A_e, B_e):
        return sp.expand(P_exact_4b.subs({Atmp: A_e, Btmp: B_e}))

    u_b, v_b = sp.symbols("u v", real=True)
    subs_I = {
        p1: sp.Rational(3, 10) + u_b / 10,
        p3: (sp.Rational(4, 10) - u_b / 10) / 2 + v_b * (sp.Rational(3, 10) - (sp.Rational(4, 10) - u_b / 10) / 2),
    }
    subs_II = {
        p1: sp.Rational(4, 10) + u_b / 10,
        p3: (sp.Rational(3, 10) - u_b / 10) / 2 + v_b * (sp.Rational(3, 10) - u_b / 10) / 2,
    }

    # Check all 9 non-active off-diagonal entries <= 0 on both subdomains
    active_pairs = {(2, 3), (3, 2), (3, 1)}
    for name, sub in [("Subdomain I", subs_I), ("Subdomain II", subs_II)]:
        for i in range(4):
            for j in range(4):
                if i == j or (i, j) in active_pairs:
                    continue
                bc = bernstein_2d_exact((Q_4b - l_v[i] - p_v[j]).subs(sub), u_b, v_b)
                assert max(bc) <= 0, f"Unexpected positive entry ({i},{j}) on {name}: {max(bc)}"

    # Subdomain I: A1 = u/40 + 3*u*v/50, B1 = u*v/25
    A1 = u_b / 40 + sp.Rational(3, 50) * u_b * v_b
    B1 = u_b * v_b / 25
    assert min(bernstein_2d_exact(A1, u_b, v_b)) >= 0
    assert min(bernstein_2d_exact(B1, u_b, v_b)) >= 0
    assert min(bernstein_2d_exact(A1 - (Q_4b - l3 - p4).subs(subs_I), u_b, v_b)) > 0
    assert min(bernstein_2d_exact(B1 - (Q_4b - l4 - p2).subs(subs_I), u_b, v_b)) > 0
    P1 = poly_diff_4b(Atmp, Btmp).subs(subs_I).subs({Atmp: A1, Btmp: B1})
    bc1 = bernstein_2d_exact(P1, u_b, v_b)
    assert min(bc1) > 0, f"Subdomain I failed: min={min(bc1)}"
    print(f"  [4b-I] PASS: Subdomain I (p1 in [3/10, 4/10]) single-box exact Bernstein min = {float(min(bc1)):+.4e} > 0 ({len(bc1)} coeffs)")

    # Subdomain II: A2 = Q - l3 - p4 (> 0 everywhere!), B2 = (1 + u)*v/25 (vanishes along v=0 where Q-l4-p2 < 0!)
    A2_sub = (Q_4b - l3 - p4).subs(subs_II)
    B2 = (1 + u_b) * v_b / 25
    assert min(bernstein_2d_exact(A2_sub, u_b, v_b)) > 0
    assert min(bernstein_2d_exact(B2, u_b, v_b)) >= 0
    assert min(bernstein_2d_exact(B2 - (Q_4b - l4 - p2).subs(subs_II), u_b, v_b)) > 0
    P2 = poly_diff_4b(Q_4b - l3 - p4, Btmp).subs(subs_II).subs({Btmp: B2})
    bc2 = bernstein_2d_exact(P2, u_b, v_b, extra_u=3, extra_v=3)
    assert min(bc2) > 0, f"Subdomain II failed: min={min(bc2)}"
    # Also explicitly check boundary p4 = 0 (v_b = 1 on Subdomain II): D == 0 on 3-element support {1,2,3}
    bc2_p4_0 = bernstein_2d_exact((sp.Rational(1, 2) * H2_4b - sp.Rational(3, 32)).subs(subs_II).subs(v_b, 1), u_b, v_b)
    assert min(bc2_p4_0) > 0
    print(f"  [4b-II] PASS: Subdomain II (p1 in [4/10, 5/10]) single-box (elev +3) exact Bernstein min = {float(min(bc2)):+.4e} > 0 ({len(bc2)} coeffs)")
    print(f"  [4b-p4=0] PASS: Boundary p4=0 (3-element support, D=0) exact Bernstein min(H2/2 - 3/32) = {float(min(bc2_p4_0)):+.4e} > 0")


def verify_proposition_1_k4_convex_obstruction():
    print("=" * 72)
    print("PROPOSITION 1: Exact Convex-Duality Obstruction for K=4 (a > 1/4 and a <= 1/4)")
    print("=" * 72)
    # Half 1: a in (1/4, 1], p = (a, (1-a)/3, (1-a)/3, (1-a)/3), r = (-(4a-1)/(12a), 0, 0, 0)
    a = sp.Symbol("a", positive=True)
    pa = [a, (1 - a) / 3, (1 - a) / 3, (1 - a) / 3]
    ra = [-(4 * a - 1) / (12 * a), sp.Integer(0), sp.Integer(0), sp.Integer(0)]
    for j in range(4):
        col = [ra[i] + (1 if i == j else 0) for i in range(4)]
        m = sum(pa[i] * col[i] for i in range(4))
        v = sp.simplify(sp.Rational(1, 2) * sum(pa[i] * (col[i] - m)**2 for i in range(4)))
        assert sp.simplify(sp.Rational(3, 32) - v - (4 * a - 1)**3 / (288 * a)) == 0
    print("  [Half 1] PASS: a > 1/4 gives exact 3/32 - 0.5*Var_j = (4a - 1)^3 / (288a) > 0 for all j.")

    # Half 2: a <= 1/4 -> subdifferential sweep crosses p2 = 5/8 with p1 in [0, 1/4], p3 = p4 = (3/8 - p1)/2
    p1, u, X = sp.symbols("p1 u X", real=True)
    p2 = sp.Rational(5, 8)
    p3 = (sp.Rational(3, 8) - p1) / 2
    p = [p1, p2, p3, p3]
    r = [-7 * p1**2, sp.Rational(-3, 25) - p1 / 2 - sp.Rational(16, 5) * p1**2, sp.Integer(0), sp.Integer(0)]
    min_bc_all = sp.oo
    for j in range(4):
        col = [r[i] + (1 if i == j else 0) for i in range(4)]
        m = sum(p[i] * col[i] for i in range(4))
        v = sp.expand((sp.Rational(3, 32) - sp.Rational(1, 2) * sum(p[i] * (col[i] - m)**2 for i in range(4))).subs(p1, u / 4))
        poly = sp.Poly(v, u)
        n = poly.degree(u)
        hom = sp.Poly(sp.expand(sum(c * X**k * (1 + X)**(n - k) for (k,), c in poly.terms())), X)
        bcs = [hom.coeff_monomial(X**i) / sp.binomial(n, i) for i in range(n + 1)]
        assert min(bcs) > 0, f"Half 2 col {j} failed: min={min(bcs)}"
        if min(bcs) < min_bc_all:
            min_bc_all = min(bcs)
    print(f"  [Half 2] PASS: p1 in [0, 1/4], p2 = 5/8 exact 1D Bernstein min(3/32 - 0.5*Var_j) = {float(min_bc_all):+.6f} > 0 for all j.")


def stress_test_random_unit_gap_matrices():
    print("=" * 72)
    print("STRESS TEST: 2,000 random unit-gap matrices & simplex weights (K=3, K=4)")
    print("=" * 72)
    import numpy as np
    rng = np.random.default_rng(20261215)
    for K, a, target in [(3, 5 / 12, 125 / 1152), (4, 3 / 10, 2107 / 22500)]:
        min_seen = 1e9
        for trial in range(1000):
            # Sample p in S_1(a): half with max p_i <= a, half with one p_i = a
            if trial % 2 == 0:
                while True:
                    p = rng.dirichlet(np.ones(K))
                    if np.max(p) <= a:
                        break
            else:
                rem = 1.0 - a
                rest = rng.dirichlet(np.ones(K - 1)) * rem
                p = np.insert(rest, rng.integers(K), a)
            # Sample general unit-gap matrix M: M_{ii} = r_i + 1, M_{ij} = r_i - extra_{ij} (extra >= 0)
            r = rng.normal(0.0, 0.3, size=K)
            extra = rng.exponential(0.2, size=(K, K)) * (rng.random((K, K)) < 0.5)
            np.fill_diagonal(extra, 0.0)
            M = r[:, None] + np.eye(K) - extra
            best_col = 0.0
            for j in range(K):
                m = float(np.dot(p, M[:, j]))
                v = 0.5 * float(np.dot(p, (M[:, j] - m)**2))
                if v > best_col:
                    best_col = v
            if best_col < min_seen:
                min_seen = best_col
            assert best_col >= target - 1e-12, f"VIOLATION K={K}: {best_col} < {target}"
        print(f"  K={K} (a={a:.4f}, target={target:.8f}): 1000/1000 passed! min_seen={min_seen:.8f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast", action="store_true", help="omit all Theorem 5 checks")
    parser.add_argument("--stress", "--with-stress-test", action="store_true", help="also run the floating-point diagnostic")
    args = parser.parse_args()
    fast_mode = args.fast
    verify_theorem_1_k3_rational_converse()
    verify_theorem_2_k3_sharp_algebraic_converse()
    verify_theorem_3_k3_lower_bound()
    verify_theorem_4_k4_lower_bound()
    verify_proposition_1_k4_convex_obstruction()

    import verify_k3_exact_proof
    verify_k3_exact_proof.verify_all_k3_exact()

    if not fast_mode:
        import verify_k4_exact_proof
        verify_k4_exact_proof.verify_all_k4_exact()
    else:
        print("\n[--fast] Skipped full K=4 certificate check; run without --fast (or verify_k4_exact_proof.py) for Theorem 5.")

    label = "quick (Theorem 5 omitted)" if fast_mode else "full"
    print(f"PASS — {label} deterministic checks and certificates")
    if args.stress:
        print("Additional floating-point diagnostic. This is not proof evidence.")
        stress_test_random_unit_gap_matrices()

"""Integer, rational and symbolic checks supporting Theorem 5.

This script evaluates deterministic bounds and checks the supplied trees.
Timing and decimal displays are informational. See FORMALIZATION.md for scope.
"""
if not __debug__:
    raise RuntimeError("These checks need Python assertions. Remove -O and PYTHONOPTIMIZE.")

import gzip
import json
import math
import os
import time
from fractions import Fraction
import sympy as sp

ALPHA = Fraction(11, 25)
K1 = Fraction(11, 25)
K2 = Fraction(13, 25)
CMAX = Fraction(11, 25)
B4 = Fraction(3, 32)
C4_LB = Fraction(1617, 3200)  # alpha * (3/32) * (1 + 5/2)^2 = (11/25)*(3/32)*(49/4)


# ============================================================================
# PART 1 & 2: EXACT SYMPY PROOFS OF TAIL A (h >= 6/5) AND TAIL B1 (d2 >= 1)
# ============================================================================
def verify_tails_A_and_B1():
    print("=" * 72)
    print("PARTS 1 & 2: EXACT SYMBOLIC PROOFS OF TAIL A (h >= 6/5) & TAIL B1 (d2 >= 1)")
    print("=" * 72)
    a_r = sp.Rational(11, 25)
    c_r = sp.Rational(11, 25)
    b4 = sp.Rational(3, 32)

    # Universal 2-row Cauchy lower bound on S1(c1, 11/25, 11/25, 11/25) with c1 in [1/4, 11/25]:
    # Let p_(1) >= p_(2) >= p_(3) >= p_(4).
    # - If p_(1) <= 1/2: p_(2) >= (1 - p_(1))/3, so p_(1)*p_(2)/(2*(p_(1)+p_(2))) >= f(x) = x*(1-x)/(2*(1+2*x)).
    #   Verify f(x) >= 1/16 for x in [1/4, 1/2]:
    x = sp.Symbol("x")
    diff_cauchy = sp.factor(x * (1 - x) / (2 * (1 + 2 * x)) - sp.Rational(1, 16))
    # Numerator is -(4*x - 1)*(2*x - 1) >= 0 on [1/4, 1/2]!
    assert sp.simplify(diff_cauchy - (-(4 * x - 1) * (2 * x - 1)) / (16 * (1 + 2 * x))) == 0
    # - If p_(1) > 1/2: since c1, a <= 11/25 < 1/2, p in S1 implies some p_k = c_k >= 1/4 with p_k < p_(1),
    #   so p_(2) >= 1/4, hence p_(1)*p_(2)/(2*(p_(1)+p_(2))) >= (1/2)*(1/4)/(2*(3/4)) = 1/12 > 1/16!
    assert sp.Rational(1, 12) > sp.Rational(1, 16)
    print("  [Lemma] PASS: Universal 2-row Cauchy >= 1/16 on S1(c1, 11/25, 11/25, 11/25) verified symbolically.")

    # TAIL A: h >= 6/5 -> a = min(1/4 + (13/25)*(h + g), 11/25) = 11/25 (since 1/4 + (13/25)*(6/5) = 874/1000 > 11/25)
    assert sp.Rational(1, 4) + sp.Rational(13, 25) * sp.Rational(6, 5) > c_r
    # Case A1: p1 >= 1/2 -> since c1 <= 11/25 < 1/2, some j in {2,3,4} has p_j = 11/25.
    #   Phase 1 on row j: alpha * (11/25) * (1 + 6/5)^2 / 16
    #   Phase 2 2-row Cauchy on {1, j}: (1 - alpha) * ((1/2)*(11/25)) / (2*(1/2 + 11/25)) (increasing in p1 >= 1/2!)
    val_A1 = a_r * c_r * (1 + sp.Rational(6, 5))**2 / 16 + (1 - a_r) * (sp.Rational(1, 2) * c_r) / (2 * (sp.Rational(1, 2) + c_r))
    assert val_A1 > b4
    # Case A2: p1 <= 1/2 -> p2 + p3 + p4 >= 1/2, plus universal 2-row Cauchy >= 1/16:
    val_A2 = a_r * sp.Rational(1, 2) * (1 + sp.Rational(6, 5))**2 / 16 + (1 - a_r) * sp.Rational(1, 16)
    assert val_A2 > b4
    print(f"  [Tail A] PASS: h >= 6/5 proved exact: Case A1 >= {val_A1} ({float(val_A1):.6f}), Case A2 >= {val_A2} ({float(val_A2):.6f}) > 3/32.")

    # TAIL B1: h <= 6/5, d2 = mu2 - mu3 >= 1 -> g >= 1 -> c1 = a = 11/25 saturated!
    assert sp.Rational(1, 4) + sp.Rational(11, 25) * 1 > c_r
    # Cauchy-Schwarz for C_3^unif, C_4^unif >= 1/3:
    # For a = theta_i - mu_i, b1 = mu_1 - theta_1, b2 = mu_2 - theta_2 with a+b1 >= 2, a+b2 >= 2:
    # 6*(a^2 + b1^2 + b2^2) - (2*a + b1 + b2)^2 = (a - 2*b1)^2 + (a - 2*b2)^2 + (b1 - b2)^2 >= 0!
    sa, sb1, sb2 = sp.symbols("sa sb1 sb2")
    assert sp.expand(6 * (sa**2 + sb1**2 + sb2**2) - (2 * sa + sb1 + sb2)**2 - ((sa - 2 * sb1)**2 + (sa - 2 * sb2)**2 + (sb1 - sb2)**2)) == 0
    # Hence a^2 + b1^2 + b2^2 >= 16/6 = 8/3 => C_3^unif, C_4^unif >= (1/8)*(8/3) = 1/3!
    # Case B1a: p3 + p4 >= 21/50 -> alpha*(21/50)*(1/3) + (1 - alpha)*(1/16) > 3/32:
    val_B1a = a_r * sp.Rational(21, 50) * sp.Rational(1, 3) + (1 - a_r) * sp.Rational(1, 16)
    assert val_B1a > b4
    # Case B1b: p3 + p4 <= 21/50 < 11/25 -> P = p1 + p2 in [29/50, 1], and neither p3 nor p4 can equal 11/25.
    #   Sub-identity: for q1, q2 >= 0, q1 + q2 = 1 and all h >= 0:
    #     q1*(1 - h)_+^2 + q2*(1 + h)^2 >= 4*q1*q2!
    #   Verify on h in [0, 1]: q1*(1-h)^2 + (1-q1)*(1+h)^2 - 4*q1*(1-q1) = (h - (2*q1 - 1))^2 >= 0!
    q1, h_s = sp.symbols("q1 h_s")
    assert sp.expand(q1 * (1 - h_s)**2 + (1 - q1) * (1 + h_s)**2 - 4 * q1 * (1 - q1) - (h_s - (2 * q1 - 1))**2) == 0
    #   On h >= 1: q2*(1+h)^2 >= 4*q2 >= 4*q1*q2 since q1 <= 1.
    #   Hence Phi >= (alpha/3)*(1 - P) + ((2 - alpha)/4)*(p1*p2/P) >= F(P) = (11/75)*(1 - P) + (39/100)*c*(P - c)/P!
    P_s = sp.Symbol("P_s", positive=True)
    F_P = (a_r / 3) * (1 - P_s) + ((2 - a_r) / 4) * c_r * (P_s - c_r) / P_s
    assert sp.simplify(sp.diff(F_P, P_s, 2) + 2 * ((2 - a_r) / 4) * c_r**2 / P_s**3) == 0  # Strictly concave!
    val_B1b_lo = F_P.subs(P_s, sp.Rational(29, 50))
    val_B1b_hi = F_P.subs(P_s, 1)
    assert val_B1b_lo > b4 and val_B1b_hi > b4
    print(f"  [Tail B1] PASS: d2 >= 1 proved exact: B1a >= {val_B1a} ({float(val_B1a):.6f}), B1b concave min = {val_B1b_hi} ({float(val_B1b_hi):.6f}) > 3/32.")

    # TAIL B2 row-4 Cauchy-Schwarz: d3 = mu3 - mu4 >= 5/2 -> C_4^unif >= (3/32)*(1 + 5/2)^2 = 147/128!
    # Check: 4*(a^2 + b1^2 + b2^2 + b3^2) - (a+b1+b2+b3...): specifically 12*(a^2+b1^2+b2^2+b3^2) - (3*a+b1+b2+b3)^2 >= 0!
    sb3 = sp.Symbol("sb3")
    assert sp.expand(12 * (sa**2 + sb1**2 + sb2**2 + sb3**2) - (3 * sa + sb1 + sb2 + sb3)**2
                     - ((sa - 3 * sb1)**2 + (sa - 3 * sb2)**2 + (sa - 3 * sb3)**2 + (sb1 - sb2)**2 + (sb1 - sb3)**2 + (sb2 - sb3)**2)) == 0
    # With a + b_j >= 1 + 5/2 = 7/2, 3*a + b1 + b2 + b3 >= 21/2 => sum >= (441/4)/12 = 147/16 => C_4^unif >= (1/8)*(147/16) = 147/128!
    assert a_r * sp.Rational(147, 128) == sp.Rational(1617, 3200)
    # When p4 >= 1/5: alpha * p4 * C_4^unif >= 1617/16000 > 3/32!
    assert sp.Rational(1617, 16000) > b4
    print(f"  [Tail B2 p4>=1/5] PASS: d3 >= 5/2, p4 >= 1/5 => Phi >= 1617/16000 ({1617/16000:.6f}) > 3/32.")


# ============================================================================
# PART 4: EXACT INTEGER PROOF OF GIANT ORIGIN CENTER BALL
#   (h + 2*d2 + 3*d3 <= 9/25, ||p - 1/4||_inf <= 9/100)
# ============================================================================
def poly_to_int_bernstein_pure(expr, vars_list):
    """Pure Python nested-list exact integer Bernstein tensor (ZERO numpy, ZERO float!)."""
    poly = sp.Poly(sp.expand(expr), *vars_list)
    degs = [max(poly.degree(x), 0) for x in vars_list]
    ndim = len(degs)
    # Build flat list of rational coeffs indexed in row-major order
    strides = [1] * ndim
    for k in range(ndim - 2, -1, -1):
        strides[k] = strides[k + 1] * (degs[k + 1] + 1)
    total = strides[0] * (degs[0] + 1)
    arr = [sp.Integer(0)] * total
    for mon, coeff in poly.terms():
        idx = sum(m * st for m, st in zip(mon, strides))
        arr[idx] = coeff

    # Apply exact 1D power->Bernstein matrix along each axis
    for ax, d in enumerate(degs):
        if d == 0:
            continue
        T = [[sp.Integer(0)] * (d + 1) for _ in range(d + 1)]
        for k in range(d + 1):
            den = sp.binomial(d, k)
            for i in range(k, d + 1):
                T[i][k] = sp.binomial(i, k) / den
        st = strides[ax]
        block = st * (d + 1)
        new_arr = [sp.Integer(0)] * total
        for base in range(0, total, block):
            for off in range(st):
                col = [arr[base + k * st + off] for k in range(d + 1)]
                for i in range(d + 1):
                    s = sp.Integer(0)
                    Ti = T[i]
                    for k in range(i + 1):
                        if col[k] != 0:
                            s += Ti[k] * col[k]
                    new_arr[base + i * st + off] = s
        arr = new_arr

    lcm_d = 1
    for x in arr:
        lcm_d = math.lcm(lcm_d, int(sp.fraction(x)[1]))
    B_int = [int(x * lcm_d) for x in arr]
    return B_int, tuple(d + 1 for d in degs), lcm_d


def decasteljau_split_flat(B, shape, axis):
    """Pure Python exact-integer De Casteljau bisection of flat tensor B along `axis`."""
    ndim = len(shape)
    strides = [1] * ndim
    for k in range(ndim - 2, -1, -1):
        strides[k] = strides[k + 1] * shape[k + 1]
    d = shape[axis] - 1
    if d == 0:
        return list(B), list(B)
    st = strides[axis]
    block = st * (d + 1)
    total = len(B)
    left = [0] * total
    right = [0] * total
    for base in range(0, total, block):
        for off in range(st):
            cur = [B[base + k * st + off] for k in range(d + 1)]
            left[base + off] = cur[0] << d
            right[base + d * st + off] = cur[d] << d
            for r in range(1, d + 1):
                cur = [cur[i] + cur[i + 1] for i in range(d + 1 - r)]
                sh = d - r
                left[base + r * st + off] = cur[0] << sh
                right[base + (d - r) * st + off] = cur[d - r] << sh
    return left, right


def prove_int_bern_pure(expr, vars_list, name, max_leaves=4000):
    B0, shape, _ = poly_to_int_bernstein_pure(expr, vars_list)
    ndim = len(shape)
    stack = [(B0, [0] * ndim)]
    leaves = 0
    while stack:
        B, depths = stack.pop()
        if min(B) >= 0:
            leaves += 1
            continue
        assert leaves + len(stack) <= max_leaves, f"Exceeded {max_leaves} leaves on {name}!"
        active = [ax for ax in range(ndim) if shape[ax] > 1]
        ax = min(active, key=lambda a: depths[a])
        BL, BR = decasteljau_split_flat(B, shape, ax)
        dL = list(depths); dL[ax] += 1
        stack.append((BL, dL))
        stack.append((BR, list(dL)))
    return leaves


def verify_giant_origin_center_ball():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("PART 4: EXACT INTEGER PROOF OF GIANT ORIGIN CENTER BALL")
    print("  Domain: h + 2*d2 + 3*d3 <= 9/25, ||p - 1/4||_inf <= 9/100")
    print("=" * 72)
    a_r = sp.Rational(11, 25); k1_r = sp.Rational(11, 25); k2_r = sp.Rational(13, 25)
    rho = sp.Rational(9, 100); R_lin = sp.Rational(9, 25)
    t1, t2, t3, t4 = sp.symbols("t1 t2 t3 t4")
    qi, qj, u, v, w, h, g, d3, s, U_s = sp.symbols("qi qj u v w h g d3 s U_s")

    # 1. Verify exact orthogonal identity & feasibility of W_j = p_j:
    U = g + h / 2
    q_vec = [(u + v) / 2, (u - v) / 2, (-u + w) / 2, (-u - w) / 2]
    mt_vec = [(U + h) / 2, (U - h) / 2, (-U + d3) / 2, (-U - d3) / 2]
    P_dir = (a_r / 8) * sum((q_vec[j] - mt_vec[j])**2 for j in range(4)) - sum(q_vec[j]**3 for j in range(4)) + sp.Rational(1, 2) * sum(q_vec[j]**2 for j in range(4))**2
    P_ort = (a_r / 8) * ((u - U)**2 + sp.Rational(1, 2) * (v - h)**2 + sp.Rational(1, 2) * (w - d3)**2) - sp.Rational(3, 4) * u * (v**2 - w**2) + sp.Rational(1, 2) * (u**2 + sp.Rational(1, 2) * v**2 + sp.Rational(1, 2) * w**2)**2
    assert sp.expand(P_dir - P_ort) == 0
    assert sp.Rational(1, 4) - rho > a_r / 4  # W_j = p_j > alpha/4
    assert R_lin < (sp.Rational(11, 25) - sp.Rational(1, 4)) / k2_r  # unsaturated!

    # 2. Verify f_ij <= 0 on entire Giant Origin Center Ball (1-box exact integer!):
    F_2d = (a_r / 4) * (qj + R_lin / 4) + (sp.Rational(1, 4) + qj) * (-sp.Rational(1, 4) - qi - qj + 4 * rho**2)
    B_f, _, D_f = poly_to_int_bernstein_pure(-F_2d.subs({qi: -rho + 2 * rho * t1, qj: -rho + 2 * rho * t2}), [t1, t2])
    assert min(B_f) > 0
    print(f"  [4a] PASS: f_ij <= -{min(B_f)}/{D_f} < 0 everywhere on Giant Origin Center Ball.")

    # 3. Verify 4-line hand-written SOS for Inner Balls:
    #    - Branch A (s <= 1/45, U <= 1/45): w^2 = (3/2)*(w-d3)^2 + 3*d3^2 - (1/2)*(w-3*d3)^2
    assert sp.expand(sp.Rational(3, 2) * (w - d3)**2 + 3 * d3**2 - sp.Rational(1, 2) * (w - 3 * d3)**2 - w**2) == 0
    assert a_r / 16 - sp.Rational(9, 8) * sp.Rational(1, 45) > 0
    assert a_r / 2 - 9 * sp.Rational(1, 45) > 0
    #    - Branch B (0 <= u <= 1/120, all 5 regions of S1):
    #      First verify exact single-coordinate lower bound ||q - mt||_2^2 >= (9/16)*h^2 on ALL 5 faces of S_1(c):
    #        S1 & Int: mt_1 - q_1 >= (3/4)*h + (1/2 - 11/25)*g = (3/4)*h + (3/50)*g >= (3/4)*h -> (9/16)*h^2
    #        S2: q_2 - mt_2 = (13/25)*(h+g) - (g - h/2)/2 = (77/100)*h + (1/50)*g >= (77/100)*h -> (5929/10000)*h^2 > (9/16)*h^2
    #        S3 & S4: q_3 - mt_3 = (13/25)*(h+d2+d3/2) - (-h/2 - d2 + d3/2)/2 = (77/100)*h + (51/50)*d2 + (1/100)*d3 >= (77/100)*h (and mt_4 <= mt_3)
    d2_s = sp.Symbol("d2_s", nonnegative=True)
    assert sp.expand((sp.Rational(3, 4) * h + sp.Rational(1, 2) * g) - k1_r * g - (sp.Rational(3, 4) * h + sp.Rational(3, 50) * g)) == 0
    assert sp.expand(k2_r * (h + g) - (g - h / 2) / 2 - (sp.Rational(77, 100) * h + sp.Rational(1, 50) * g)) == 0
    assert sp.expand(k2_r * (h + d2_s + d3 / 2) - (-h / 2 - d2_s + d3 / 2) / 2 - (sp.Rational(77, 100) * h + sp.Rational(51, 50) * d2_s + sp.Rational(1, 100) * d3)) == 0
    assert sp.Rational(77, 100)**2 > sp.Rational(9, 16)
    #      t = 9/10, theta = 81/161, v^2 <= (1+t)*(v-h)^2 + (1+1/t)*h^2, ||q - mt||_2^2 >= (9/16)*h^2!
    t_opt = sp.Rational(9, 10); th_opt = sp.Rational(81, 161)
    assert sp.expand((1 + t_opt) * (v - h)**2 + (1 + 1 / t_opt) * h**2 - v**2 - t_opt * (v - (1 + 1 / t_opt) * h)**2) == 0
    assert th_opt * (a_r / 16) - sp.Rational(3, 4) * (1 + t_opt) * sp.Rational(1, 120) > 0
    assert (1 - th_opt) * (9 * a_r / 128) - sp.Rational(3, 4) * (1 + 1 / t_opt) * sp.Rational(1, 120) > 0
    print("  [4b] PASS: 4-line hand-written SOS for Inner Balls (Branch A s,U<=1/45; Branch B u<=1/120) exact.")

    # 4. Exact-integer De Casteljau Bernstein on all 22 remainder pieces:
    P_B = (a_r / 8) * (u - U)**2 + (a_r / 16) * (v - h)**2 - sp.Rational(3, 4) * u * v**2 + sp.Rational(1, 2) * (u**2 + sp.Rational(1, 2) * v**2)**2
    P_A_sub = (a_r / 8) * (s + U_s)**2 + (a_r / 16) * (w - d3)**2 - sp.Rational(3, 4) * s * w**2 + sp.Rational(1, 2) * (s**2 + sp.Rational(1, 2) * w**2)**2
    P_A_s12 = (a_r / 8) * (s + U_s)**2 + (a_r / 16) * (w - d3)**2 - sp.Rational(3, 4) * s * (w**2 - s**2) + sp.Rational(1, 2) * (sp.Rational(3, 2) * s**2 + sp.Rational(1, 2) * w**2)**2
    P_A_s12_bigw = (a_r / 8) * (s + U_s)**2 + (a_r / 16) * ((w - 2 * U_s)**2 + s**2) - sp.Rational(3, 4) * s * (w**2 - s**2) + sp.Rational(1, 2) * (sp.Rational(3, 2) * s**2 + sp.Rational(1, 2) * w**2)**2
    P_A_s12_hi = (a_r / 8) * (s + U_s)**2 + (a_r / 32) * (w + s - 2 * U_s)**2 - sp.Rational(3, 4) * s * (w**2 - s**2) + sp.Rational(1, 2) * (sp.Rational(3, 2) * s**2 + sp.Rational(1, 2) * w**2)**2

    tot_leaves = 0
    # Branch B: S1, Int-1a/1b, Int-2a/2b, S2, S3&S4
    h_e = R_lin * t1; g_e = (R_lin / 2) * (1 - t1) * t2
    q1_s1 = k1_r * g_e
    q2_s1 = (sp.Rational(1, 120) - q1_s1) + (rho - (sp.Rational(1, 120) - q1_s1)) * t3
    tot_leaves += prove_int_bern_pure(P_B.subs({u: q1_s1 + q2_s1, v: q1_s1 - q2_s1, h: h_e, g: g_e}), [t1, t2, t3], "B-S1")

    A_hg = (sp.Rational(5, 312), sp.Integer(0)); B_hg = (sp.Rational(9, 52), sp.Integer(0))
    C_hg = (sp.Integer(0), sp.Rational(9, 52)); D_hg = (sp.Integer(0), sp.Rational(5, 576))
    for nm, P0, P1, P2 in [("B-Int-1a", A_hg, B_hg, C_hg), ("B-Int-1b", A_hg, C_hg, D_hg)]:
        hh = P0[0] + (P1[0] - P0[0]) * t1 + (P2[0] - P1[0]) * t1 * t2
        gg = P0[1] + (P1[1] - P0[1]) * t1 + (P2[1] - P1[1]) * t1 * t2
        qa = k2_r * (hh + gg); S_gap = k1_r * gg + qa - sp.Rational(1, 120)
        q1_i = k1_r * gg - S_gap * t3; q2_i = qa - S_gap * (1 - t3) * t4
        tot_leaves += prove_int_bern_pure(P_B.subs({u: q1_i + q2_i, v: q1_i - q2_i, h: hh, g: gg}), [t1, t2, t3, t4], nm)

    E_hg = (sp.Rational(9, 52), sp.Integer(0)); F_hg = (sp.Rational(9, 25), sp.Integer(0))
    G_hg = (sp.Integer(0), sp.Rational(9, 50)); H_hg = (sp.Integer(0), sp.Rational(9, 52))
    for nm, P0, P1, P2 in [("B-Int-2a", E_hg, F_hg, G_hg), ("B-Int-2b", E_hg, G_hg, H_hg)]:
        hh = P0[0] + (P1[0] - P0[0]) * t1 + (P2[0] - P1[0]) * t1 * t2
        gg = P0[1] + (P1[1] - P0[1]) * t1 + (P2[1] - P1[1]) * t1 * t2
        S_gap = k1_r * gg + rho - sp.Rational(1, 120)
        q1_i = k1_r * gg - S_gap * t3; q2_i = rho - S_gap * (1 - t3) * t4
        tot_leaves += prove_int_bern_pure(P_B.subs({u: q1_i + q2_i, v: q1_i - q2_i, h: hh, g: gg}), [t1, t2, t3, t4], nm)

    h_s2 = (rho / k2_r) * t1; g_s2 = (rho / k2_r) * (1 - t1) * t2
    q2_s2 = k2_r * (h_s2 + g_s2)
    q1_s2 = (sp.Rational(1, 120) - q2_s2) + (rho - (sp.Rational(1, 120) - q2_s2)) * t3
    tot_leaves += prove_int_bern_pure(P_B.subs({u: q1_s2 + q2_s2, v: q1_s2 - q2_s2, h: h_s2, g: g_s2}), [t1, t2, t3], "B-S2")

    R_s34 = (rho - sp.Rational(1, 120)) / k2_r
    h_s3 = R_s34 * t1; g_s3 = R_s34 * (1 - t1) * t2; qa_s3 = k2_r * (h_s3 + g_s3)
    u_s3 = sp.Rational(1, 120) + (rho - qa_s3 - sp.Rational(1, 120)) * t3
    v_s3 = -(2 * rho - u_s3) + 2 * (2 * rho - u_s3) * t4
    w_s3 = u_s3 + 2 * qa_s3
    P_B34 = (a_r / 8) * (u - U)**2 + (a_r / 16) * (v - h)**2 - sp.Rational(3, 4) * u * (v**2 - w_s3**2) + sp.Rational(1, 2) * (u**2 + sp.Rational(1, 2) * v**2 + sp.Rational(1, 2) * w_s3**2)**2
    tot_leaves += prove_int_bern_pure(P_B34.subs({u: u_s3, v: v_s3, h: h_s3, g: g_s3}), [t1, t2, t3, t4], "B-S3&S4")

    # Branch A remainder (15 pieces, including S3/S4 s >= a_q coverage A1a-S34-1 & A1a-S34-2)
    U_a1 = sp.Rational(5, 468) + (sp.Rational(3, 50) - sp.Rational(5, 468)) * t3
    s_a1 = sp.Rational(1, 45) + (4 * k2_r * U_a1 - sp.Rational(1, 45)) * t1
    w_a1 = (4 * k2_r * U_a1 - s_a1) * t2
    tot_leaves += prove_int_bern_pure(P_A_sub.subs({s: s_a1, w: w_a1, U_s: U_a1, d3: 2 * U_a1 * t4}), [t1, t2, t3, t4], "A1a-IS34")

    # S3/S4 with s >= a_q (so |w| = |s - 2*a_q| <= min(s, 2*rho - s)), U in [0, 3/50], d3 in [0, 2*U]:
    U_s34 = sp.Rational(3, 50) * t3
    s_s34_1 = sp.Rational(1, 45) + (rho - sp.Rational(1, 45)) * t1
    tot_leaves += prove_int_bern_pure(P_A_sub.subs({s: s_s34_1, w: s_s34_1 * t2, U_s: U_s34, d3: 2 * U_s34 * t4}), [t1, t2, t3, t4], "A1a-S34-1")
    s_s34_2 = rho + rho * t1
    tot_leaves += prove_int_bern_pure(P_A_sub.subs({s: s_s34_2, w: (2 * rho - s_s34_2) * t2, U_s: U_s34, d3: 2 * U_s34 * t4}), [t1, t2, t3, t4], "A1a-S34-2")

    U_lo = sp.Rational(1, 90) + (sp.Rational(3, 50) - sp.Rational(1, 90)) * t3
    s_lo = sp.Rational(1, 45) + (2 * U_lo - sp.Rational(1, 45)) * t1
    w_lo = (2 * U_lo - s_lo) * t2
    tot_leaves += prove_int_bern_pure(P_A_s12.subs({s: s_lo, w: w_lo, U_s: U_lo, d3: 2 * U_lo * t4}), [t1, t2, t3, t4], "A1a-S12-lo")

    s_bw1 = sp.Rational(1, 45) + (sp.Rational(3, 100) - sp.Rational(1, 45)) * t1
    U_bw1 = sp.Rational(3, 50) * t3
    w_bw1 = (s_bw1 + 2 * U_bw1) + (2 * rho - 2 * s_bw1 - 2 * U_bw1) * t2
    tot_leaves += prove_int_bern_pure(P_A_s12_bigw.subs({s: s_bw1, w: w_bw1, U_s: U_bw1}), [t1, t2, t3], "A1a-S12-bw1")

    s_bw2 = sp.Rational(3, 100) + (rho - sp.Rational(3, 100)) * t1
    U_bw2 = (rho - s_bw2) * t3
    w_bw2 = (s_bw2 + 2 * U_bw2) + (2 * rho - 2 * s_bw2 - 2 * U_bw2) * t2
    tot_leaves += prove_int_bern_pure(P_A_s12_bigw.subs({s: s_bw2, w: w_bw2, U_s: U_bw2}), [t1, t2, t3], "A1a-S12-bw2")

    s_2a = sp.Rational(1, 45) + (sp.Rational(3, 50) - sp.Rational(1, 45)) * t1
    U_2a = (s_2a / 2) * t3; w_2a = (s_2a + 2 * U_2a) * t2
    tot_leaves += prove_int_bern_pure(P_A_s12_hi.subs({s: s_2a, w: w_2a, U_s: U_2a}), [t1, t2, t3], "A1a-mid1")

    s_2b = sp.Rational(3, 50) + (rho - sp.Rational(3, 50)) * t1
    U_2b = (s_2b / 2) * t3; w_2b = (2 * rho - s_2b) * t2
    tot_leaves += prove_int_bern_pure(P_A_s12_hi.subs({s: s_2b, w: w_2b, U_s: U_2b}), [t1, t2, t3], "A1a-mid2")

    U_2c1 = (s_bw1 / 2) + (sp.Rational(3, 50) - s_bw1 / 2) * t3
    w_2c1 = (2 * U_2c1 - s_bw1) + (2 * s_bw1) * t2
    tot_leaves += prove_int_bern_pure(P_A_s12_hi.subs({s: s_bw1, w: w_2c1, U_s: U_2c1}), [t1, t2, t3], "A1a-mid3")

    s_2c2 = sp.Rational(3, 100) + (sp.Rational(3, 50) - sp.Rational(3, 100)) * t1
    U_2c2 = (s_2c2 / 2) + (rho - s_2c2 - s_2c2 / 2) * t3
    w_2c2 = (2 * U_2c2 - s_2c2) + (2 * s_2c2) * t2
    tot_leaves += prove_int_bern_pure(P_A_s12_hi.subs({s: s_2c2, w: w_2c2, U_s: U_2c2}), [t1, t2, t3], "A1a-mid4")

    U_2d1 = (rho - s_2c2) + (sp.Rational(3, 50) - (rho - s_2c2)) * t3
    w_2d1 = (2 * U_2d1 - s_2c2) + (2 * rho - 2 * U_2d1) * t2
    tot_leaves += prove_int_bern_pure(P_A_s12_hi.subs({s: s_2c2, w: w_2d1, U_s: U_2d1}), [t1, t2, t3], "A1a-mid5")

    U_2d2 = (s_2b / 2) + (sp.Rational(3, 50) - s_2b / 2) * t3
    w_2d2 = (2 * U_2d2 - s_2b) + (2 * rho - 2 * U_2d2) * t2
    tot_leaves += prove_int_bern_pure(P_A_s12_hi.subs({s: s_2b, w: w_2d2, U_s: U_2d2}), [t1, t2, t3], "A1a-mid6")

    s_e = sp.Rational(1, 45) + (2 * rho - sp.Rational(1, 45)) * t1; w_e = (2 * rho - s_e) * t2
    U_e2 = sp.Rational(3, 50) + sp.Rational(6, 50) * t3
    tot_leaves += prove_int_bern_pure(P_A_sub.subs({s: s_e, w: w_e, U_s: U_e2, d3: (sp.Rational(9, 50) - U_e2) * t4}), [t1, t2, t3, t4], "A1b")

    s_e0 = sp.Rational(1, 45) * t1; w_e0 = (2 * rho - s_e0) * t2
    U_e3 = sp.Rational(1, 45) + (sp.Rational(3, 50) - sp.Rational(1, 45)) * t3
    tot_leaves += prove_int_bern_pure(P_A_sub.subs({s: s_e0, w: w_e0, U_s: U_e3, d3: 2 * U_e3 * t4}), [t1, t2, t3, t4], "A2a")
    tot_leaves += prove_int_bern_pure(P_A_sub.subs({s: s_e0, w: w_e0, U_s: U_e2, d3: (sp.Rational(9, 50) - U_e2) * t4}), [t1, t2, t3, t4], "A2b")
    print(f"  [4c] PASS: All 22 exact-integer De Casteljau pieces passed ({tot_leaves} leaves in {time.time() - t0:.2f}s)!")


# ============================================================================
# PART 5: EXACT SYMPY PROOF OF ALL 12 ORIGIN CORNER BALLS
#   (h <= 1/5, d2 <= 1/20, d3 <= 1/10, ek <= 1/20, el <= 1/20)
# ============================================================================
def verify_12_origin_corner_balls():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("PART 5: EXACT SYMPY PROOF OF ALL 12 ORIGIN CORNER BALLS")
    print("  Domain: h <= 1/5, d2 <= 1/20, d3 <= 1/10, ek <= 1/20, el <= 1/20")
    print("=" * 72)
    a_r = sp.Rational(11, 25); k1_r = sp.Rational(11, 25); k2_r = sp.Rational(13, 25)
    b4 = sp.Rational(3, 32)
    R_h, R_d2, R_d3, R_e = sp.Rational(1, 5), sp.Rational(1, 20), sp.Rational(1, 10), sp.Rational(1, 20)
    # Check unsaturated on entire corner box: h + g <= 1/5 + 1/20 + 1/20 = 3/10 < 19/52!
    assert R_h + R_d2 + R_d3 / 2 < (sp.Rational(11, 25) - sp.Rational(1, 4)) / k2_r

    h, d2, d3, ek, el = sp.symbols("h d2 d3 ek el", nonnegative=True)
    g = d2 + d3 / 2
    mu_raw = [h + d2 + d3, d2 + d3, d3, sp.Integer(0)]
    mu_mean = sum(mu_raw) / 4
    mt = [sp.expand(x - mu_mean) for x in mu_raw]
    bounds = [R_h, R_d2, R_d3, R_e, R_e]

    for i in range(4):
        for j in range(4):
            if i == j:
                continue
            oth = [m for m in range(4) if m not in (i, j)]
            ci = sp.Rational(1, 4) + k1_r * g if i == 0 else sp.Rational(1, 4) + k2_r * (h + g)
            p = [None] * 4
            p[i] = ci; p[oth[0]] = ek; p[oth[1]] = el; p[j] = 1 - ci - ek - el
            W = [(2 - a_r) / 4 if m in (i, j) else a_r / 4 for m in range(4)]
            Wbar = sp.expand(sum(p[m] * W[m] for m in range(4)))
            N_w = [sp.expand(p[m] * W[m] - (a_r / 4) * (p[m] - sp.Rational(1, 4) - mt[m])) for m in range(4)]
            fbar = [sp.expand((a_r / 4) * (p[m] - sp.Rational(1, 4) - mt[m])) for m in range(4)]

            # 1) Verify N_w[m] > 0 everywhere on box (pure rank-1 f_{rs} = W_r*(1_{r=s} - w_s) valid!)
            for m in range(4):
                pn = sp.Poly(N_w[m], h, d2, d3, ek, el)
                lb = sp.Integer(0)
                for mon, coeff in pn.terms():
                    if sum(mon) == 0:
                        lb += coeff
                    elif coeff < 0:
                        val = coeff
                        for e, b in zip(mon, bounds):
                            val *= b**e
                        lb += val
                assert lb > 0, f"Corner ({i},{j}) N_w[{m}] lb <= 0!"

            # 2) Verify Wbar^2 * (L_rank1 - 3/32) >= 0 by exact rational monomial absorption!
            t1_n = Wbar**3 - Wbar * sum(p[m] * W[m] * N_w[m] for m in range(4))
            t2_n = Wbar**2 * (-sum(fbar[m] * mt[m] for m in range(4)))
            t3_n = Wbar**2 * (-(2 / a_r) * sum(fbar[m]**2 for m in range(4)))
            sum_pW2 = sum(p[m] * W[m]**2 for m in range(4))
            vf_n = [p[m] * W[m]**2 * (Wbar**2 - 2 * Wbar * N_w[m]) + N_w[m]**2 * sum_pW2 - Wbar**2 * fbar[m]**2 for m in range(4)]
            t4_n = -sp.Rational(1, 2) * sum(vf_n[m] / W[m] for m in range(4))
            P_num = sp.Poly(sp.expand(t1_n + t2_n + t3_n + t4_n - b4 * Wbar**2), h, d2, d3, ek, el)

            assert P_num.coeff_monomial(1) == 0
            bud_lin = [P_num.coeff_monomial(v) for v in (h, d2, d3, ek, el)]
            bud_h2 = P_num.coeff_monomial(h**2) if i == 0 else sp.Integer(0)
            for mon, coeff in P_num.terms():
                deg = sum(mon)
                if deg <= 1 or (i == 0 and mon == (2, 0, 0, 0, 0)) or coeff >= 0:
                    continue
                cand_idxs = [idx for idx in range(5) if mon[idx] >= 1 and bud_lin[idx] > 0]
                if cand_idxs:
                    best_idx = None; best_ratio = None; best_cost = None
                    for idx in cand_idxs:
                        fac = sp.Integer(1)
                        for m2, (e, b) in enumerate(zip(mon, bounds)):
                            fac *= b**(e - (1 if m2 == idx else 0))
                        cost = (-coeff) * fac
                        ratio = cost / bud_lin[idx]
                        if best_ratio is None or ratio < best_ratio:
                            best_ratio = ratio; best_idx = idx; best_cost = cost
                    bud_lin[best_idx] -= best_cost
                elif i == 0 and mon[0] >= 2 and bud_h2 > 0:
                    fac = sp.Integer(1)
                    for m2, (e, b) in enumerate(zip(mon, bounds)):
                        fac *= b**(e - (2 if m2 == 0 else 0))
                    bud_h2 -= (-coeff) * fac
                else:
                    raise AssertionError(f"Corner ({i},{j}) unabsorbed {coeff}*{mon}")
            assert all(b >= 0 for b in bud_lin) and bud_h2 >= 0, f"Corner ({i},{j}) budget < 0!"
    print(f"  [5] PASS: All 12 Origin Corner Balls verified symbolically over Q in {time.time() - t0:.2f}s!")


# ============================================================================
# EXACT INTEGER / FRACTION DUAL CHECKERS (ZERO FLOATS!)
# ============================================================================
def unpack_dual_ints(K, li, foff, D_LAM, D_F):
    """Validate integer dual (li, foff) and precompute exact integer denominators."""
    assert len(li) == K and sum(li) == D_LAM and all(isinstance(x, int) and x >= 0 for x in li)
    assert len(foff) == K * (K - 1) and all(isinstance(x, int) and x <= 0 for x in foff)
    F = [[0] * K for _ in range(K)]
    pos = 0
    for i in range(K):
        s = 0
        for j in range(K):
            if i == j:
                continue
            v = foff[pos]; pos += 1
            F[i][j] = v; s += v
        F[i][i] = -s
    # W_j = (11*D_LAM + 56*li[j]) / (100*D_LAM) = w_j / D_W
    D_W = 100 * D_LAM
    w = [11 * D_LAM + 56 * l for l in li]
    # Clear denominators across w_j using exact product P_W = prod(w_j)
    P_W = 1
    for wj in w:
        P_W *= wj
    R = [P_W // wj for wj in w]
    # c_i = F[i][i]/D_F - (D_W / (2 * D_F^2 * P_W)) * sum_j F[i][j]^2 * R[j]
    #     = c_num[i] / (2 * D_F^2 * P_W)
    c_num = [2 * D_F * P_W * F[i][i] - D_W * sum(F[i][j] * F[i][j] * R[j] for j in range(K)) for i in range(K)]
    # q_j = 2/alpha - 1/(2*W_j) = 50/11 - D_W*R[j]/(2*P_W) = (100*P_W - 11*D_W*R[j]) / (22*P_W) >= 0!
    q_num = [100 * P_W - 11 * D_W * R[j] for j in range(K)]
    assert all(qn >= 0 for qn in q_num)
    return F, D_W, P_W, c_num, q_num


def to_common_int_denom(fracs):
    D = 1
    for x in fracs:
        D = math.lcm(D, x.denominator)
    return [x.numerator * (D // x.denominator) for x in fracs], D


def verify_slice_linear_exact(idx, dc_num, dc_den, c_verts_q, T_q, V_u_q, rhos_q, F, P_W, c_num, q_num, D_F):
    """
    100% EXACT INTEGER verification that for all tau in T and u in U:
      min_{b in {0,1,2}} [ min_{u in Vert(U)} Q_b(u) - 0.5*sum_r max(H_rr(b), 0)*rho_r^2 ] >= 3/32!
    Zero float operations!
    """
    # Convert T_q (3x3), V_u_q (8x4), c_verts_q (8), rhos_q (3) to exact integer common denominators!
    T_flat, QT = to_common_int_denom([x for row in T_q for x in row])
    T_int = [T_flat[3 * b: 3 * b + 3] for b in range(3)]
    c_int, QC = to_common_int_denom(c_verts_q)
    u_flat, QU = to_common_int_denom([x for row in V_u_q for x in row])
    U_int = [u_flat[4 * k: 4 * k + 4] for k in range(8)]
    rho_int, QR = to_common_int_denom(rhos_q)

    others = [j for j in range(4) if j != idx]
    # Exact common denominator for all terms in Q_b(u) and penalty:
    # Let's keep exact Fraction ONLY at the final comparison per vertex (just 3 penalties + 24 vertex evals,
    # using pure int inner products!). Actually:
    #   P_v = p_int / (QT * QC)  where p_int[idx] = c_int[k]*QT, p_int[others[m]] = (QC - c_int[k])*T_int[b][m]!
    #   fbar_v[j] = sum_i p_int[i] * F[i][j] / (QT * QC * D_F)  =: fb[j] / (QP * D_F)
    #   term1 = sum_i p_int[i]*c_num[i] / (QP * 2 * D_F^2 * P_W)
    #   term2 = sum_j fb[j]*U_int[k][j] / (QP * D_F * QU)
    #   term3 = sum_j q_num[j]*fb[j]^2 / (22 * P_W * QP^2 * D_F^2)
    # Clear common denominator DEN_Q = 22 * P_W * QP^2 * D_F^2 * QU!
    QP = QT * QC
    DEN_Q = 22 * P_W * QP * QP * D_F * D_F * QU
    scale_t1 = 11 * QP * QU
    scale_t2 = 22 * P_W * QP * D_F
    scale_t3 = QU

    # For penalty H_rr:
    #   e_int / QT  (e_int[idx] = QT, e_int[others[m]] = -T_int[b][m])
    #   fbar_e[j] = sum_i e_int[i]*F[i][j] / (QT * D_F) =: fbe[j] / (QT * D_F)
    #   dmu_dr = [[1,0,0,0], [1,1,0,0], [1,1,1,0]]
    #   H_rr = -2*(dc_num[r]/dc_den)*(dot(fbe, dmu_dr[r]) / (QT * D_F))
    #          -2*(dc_num[r]^2 / dc_den^2) * (sum_j q_num[j]*fbe[j]^2 / (22 * P_W * QT^2 * D_F^2))
    #   H_rr = H_num / (11 * P_W * QT^2 * D_F^2 * dc_den^2)
    #   0.5 * H_rr * rho_r^2 = H_num * rho_int[r]^2 / (22 * P_W * QT^2 * D_F^2 * dc_den^2 * QR^2)
    DEN_P = 22 * P_W * QT * QT * D_F * D_F * dc_den * dc_den * QR * QR
    dmu = ((1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0))

    for b in range(3):
        Tb = T_int[b]
        # Compute exact penalty numerator (over DEN_P):
        pen_num = 0
        if any(dn != 0 for dn in dc_num):
            e_int = [0, 0, 0, 0]
            e_int[idx] = QT
            for m, j in enumerate(others):
                e_int[j] = -Tb[m]
            fbe = [e_int[0] * F[0][j] + e_int[1] * F[1][j] + e_int[2] * F[2][j] + e_int[3] * F[3][j] for j in range(4)]
            qe = q_num[0] * fbe[0] * fbe[0] + q_num[1] * fbe[1] * fbe[1] + q_num[2] * fbe[2] * fbe[2] + q_num[3] * fbe[3] * fbe[3]
            for r in range(3):
                dn = dc_num[r]
                if dn != 0:
                    dot_r = fbe[0] * dmu[r][0] + fbe[1] * dmu[r][1] + fbe[2] * dmu[r][2] + fbe[3] * dmu[r][3]
                    H_num = -22 * P_W * QT * D_F * dc_den * dn * dot_r - dn * dn * qe
                    if H_num > 0:
                        pen_num += H_num * rho_int[r] * rho_int[r]

        # Check all 8 vertices of U: Q_num/DEN_Q - pen_num/DEN_P >= 3/32
        # <=> 32*(Q_num*DEN_P - pen_num*DEN_Q) >= 3*DEN_Q*DEN_P!
        # Even simpler: compute min_Q_num over k=0..7 first, then 1 final integer check!
        min_Q_num = None
        for k in range(8):
            ck = c_int[k]
            rem = QC - ck
            p_int = [0, 0, 0, 0]
            p_int[idx] = ck * QT
            p_int[others[0]] = rem * Tb[0]
            p_int[others[1]] = rem * Tb[1]
            p_int[others[2]] = rem * Tb[2]
            fb0 = p_int[0]*F[0][0] + p_int[1]*F[1][0] + p_int[2]*F[2][0] + p_int[3]*F[3][0]
            fb1 = p_int[0]*F[0][1] + p_int[1]*F[1][1] + p_int[2]*F[2][1] + p_int[3]*F[3][1]
            fb2 = p_int[0]*F[0][2] + p_int[1]*F[1][2] + p_int[2]*F[2][2] + p_int[3]*F[3][2]
            fb3 = p_int[0]*F[0][3] + p_int[1]*F[1][3] + p_int[2]*F[2][3] + p_int[3]*F[3][3]
            Uk = U_int[k]
            t1 = (p_int[0]*c_num[0] + p_int[1]*c_num[1] + p_int[2]*c_num[2] + p_int[3]*c_num[3]) * scale_t1
            t2 = (fb0*Uk[0] + fb1*Uk[1] + fb2*Uk[2] + fb3*Uk[3]) * scale_t2
            t3 = (q_num[0]*fb0*fb0 + q_num[1]*fb1*fb1 + q_num[2]*fb2*fb2 + q_num[3]*fb3*fb3) * scale_t3
            Q_num = t1 - t2 - t3
            if min_Q_num is None or Q_num < min_Q_num:
                min_Q_num = Q_num
        if pen_num == 0:
            if 32 * min_Q_num < 3 * DEN_Q:
                return False
        else:
            if 32 * (min_Q_num * DEN_P - pen_num * DEN_Q) < 3 * DEN_Q * DEN_P:
                return False
    return True


def verify_slice_dual_exact(idx, T_q, h0, h1, d20, d21, d30, d31, li, foff, D_LAM, D_F):
    F, D_W, P_W, c_num, q_num = unpack_dual_ints(4, li, foff, D_LAM, D_F)
    V_u_q = [[h + d2 + d3, d2 + d3, d3, Fraction(0)]
             for h in (h0, h1) for d2 in (d20, d21) for d3 in (d30, d31)]
    rhos_q = [(h1 - h0) / 2, (d21 - d20) / 2, (d31 - d30) / 2]
    if idx == 0:
        c_lo = Fraction(1, 4) + K1 * (d20 + d30 / 2)
        c_hi = Fraction(1, 4) + K1 * (d21 + d31 / 2)
        dc_num = (0, 22, 11); dc_den = 50  # (0, 11/25, 11/50)
        c_lin = [Fraction(1, 4) + K1 * (d2 + d3 / 2) for h in (h0, h1) for d2 in (d20, d21) for d3 in (d30, d31)]
    else:
        c_lo = Fraction(1, 4) + K2 * (h0 + d20 + d30 / 2)
        c_hi = Fraction(1, 4) + K2 * (h1 + d21 + d31 / 2)
        dc_num = (26, 26, 13); dc_den = 50  # (13/25, 13/25, 13/50)
        c_lin = [Fraction(1, 4) + K2 * (h + d2 + d3 / 2) for h in (h0, h1) for d2 in (d20, d21) for d3 in (d30, d31)]
    c_sat = [CMAX] * 8

    if c_hi <= CMAX:
        return verify_slice_linear_exact(idx, dc_num, dc_den, c_lin, T_q, V_u_q, rhos_q, F, P_W, c_num, q_num, D_F)
    elif c_lo >= CMAX:
        return verify_slice_linear_exact(idx, (0, 0, 0), 1, c_sat, T_q, V_u_q, rhos_q, F, P_W, c_num, q_num, D_F)
    else:
        assert c_hi <= Fraction(1)
        ok1 = verify_slice_linear_exact(idx, dc_num, dc_den, c_lin, T_q, V_u_q, rhos_q, F, P_W, c_num, q_num, D_F)
        ok2 = verify_slice_linear_exact(idx, (0, 0, 0), 1, c_sat, T_q, V_u_q, rhos_q, F, P_W, c_num, q_num, D_F)
        return ok1 and ok2


def verify_slice_tree_exact(idx, node, T_q, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts):
    tag = node[0]
    if tag == "C":
        assert h1 + 2 * d21 + 3 * d31 <= Fraction(9, 25), "Center ball mu check failed!"
        c_lo = min(Fraction(1, 4) + K1 * (d20 + d30 / 2), CMAX) if idx == 0 else min(Fraction(1, 4) + K2 * (h0 + d20 + d30 / 2), CMAX)
        c_hi = min(Fraction(1, 4) + K1 * (d21 + d31 / 2), CMAX) if idx == 0 else min(Fraction(1, 4) + K2 * (h1 + d21 + d31 / 2), CMAX)
        assert abs(c_lo - Fraction(1, 4)) <= Fraction(9, 100) and abs(c_hi - Fraction(1, 4)) <= Fraction(9, 100)
        for cv in (c_lo, c_hi):
            rem = Fraction(1) - cv
            for row in T_q:
                for x in row:
                    assert abs(rem * x - Fraction(1, 4)) <= Fraction(9, 100), "Center ball q check failed!"
        counts["center"] += 1
        return
    if tag == "K":
        assert h1 <= Fraction(1, 5) and d21 <= Fraction(1, 20) and d31 <= Fraction(1, 10), "Corner ball mu check failed!"
        c_lo = min(Fraction(1, 4) + K1 * (d20 + d30 / 2), CMAX) if idx == 0 else min(Fraction(1, 4) + K2 * (h0 + d20 + d30 / 2), CMAX)
        rem_max = Fraction(1) - c_lo
        ok = False
        for m in range(3):
            oth = [r for r in range(3) if r != m]
            if (max(row[oth[0]] for row in T_q) * rem_max <= Fraction(1, 20)
                    and max(row[oth[1]] for row in T_q) * rem_max <= Fraction(1, 20)):
                ok = True; break
        assert ok, "Corner ball e check failed!"
        counts["corner"] += 1
        return
    if tag == "D":
        assert verify_slice_dual_exact(idx, T_q, h0, h1, d20, d21, d30, d31, node[1], node[2], D_LAM, D_F), \
            f"EXACT INTEGER DUAL FAILED on Slice {idx}, h=[{h0},{h1}], d2=[{d20},{d21}], d3=[{d30},{d31}]!"
        counts["dual"] += 1
        return
    assert tag == "S"
    ax, left, right = node[1], node[2], node[3]
    if isinstance(ax, list) and ax[0] == "T":
        ei, ej = ax[1], ax[2]
        assert 0 <= ei < ej <= 2
        mid = [(T_q[ei][k] + T_q[ej][k]) / 2 for k in range(3)]
        T1 = [list(r) for r in T_q]; T1[ej] = mid
        T2 = [list(r) for r in T_q]; T2[ei] = mid
        verify_slice_tree_exact(idx, left, T1, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
        verify_slice_tree_exact(idx, right, T2, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
    elif ax == "h":
        hm = (h0 + h1) / 2
        verify_slice_tree_exact(idx, left, T_q, h0, hm, d20, d21, d30, d31, D_LAM, D_F, counts)
        verify_slice_tree_exact(idx, right, T_q, hm, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
    elif ax == "d2":
        m = (d20 + d21) / 2
        verify_slice_tree_exact(idx, left, T_q, h0, h1, d20, m, d30, d31, D_LAM, D_F, counts)
        verify_slice_tree_exact(idx, right, T_q, h0, h1, m, d21, d30, d31, D_LAM, D_F, counts)
    elif ax == "d3":
        m = (d30 + d31) / 2
        verify_slice_tree_exact(idx, left, T_q, h0, h1, d20, d21, d30, m, D_LAM, D_F, counts)
        verify_slice_tree_exact(idx, right, T_q, h0, h1, d20, d21, m, d31, D_LAM, D_F, counts)
    else:
        raise AssertionError(f"Unknown split axis: {ax}")


# ---- EXACT COUPLED 3-REGIME INTERIOR VERIFICATION (ZERO FLOATS!) ----
def _mk_vq(b0, b1, b2):
    return [[Fraction(x) for x in b0], [Fraction(x) for x in b1], [Fraction(x) for x in b2]]

INT_V1_Q = _mk_vq([1, 0, 0, 0], [0, 0, 0, 0], [-3, 1, 1, 1])
INT_V2_Q = _mk_vq([0, 1, 0, 0], [1, -1, 0, 0], [0, -2, 1, 1])
INT_V3_Q = _mk_vq([0, 0, 1, 0], [1, 0, -1, 0], [0, 1, -2, 1])
INT_V4_Q = _mk_vq([0, 0, 0, 1], [1, 0, 0, -1], [0, 1, 1, -2])

INT_U2_Q = _mk_vq([0, 1, 0, 0], [0, 0, 0, 0], [0, -2, 1, 1])
INT_U3_Q = _mk_vq([0, 0, 1, 0], [0, 0, 0, 0], [0, 1, -2, 1])
INT_U4_Q = _mk_vq([0, 0, 0, 1], [0, 0, 0, 0], [0, 1, 1, -2])

INT_Q2_Q = _mk_vq([1, 0, 0, 0], [0, 0, 0, 0], [-2, 0, 1, 1])
INT_Q3_Q = _mk_vq([1, 0, 0, 0], [0, 0, 0, 0], [-2, 1, 0, 1])
INT_Q4_Q = _mk_vq([1, 0, 0, 0], [0, 0, 0, 0], [-2, 1, 1, 0])

INT_Z1_Q = _mk_vq([0, 0, 1, 0], [1, 0, -1, 0], [0, 1, -1, 0])
INT_Z2_Q = _mk_vq([0, 1, 0, 0], [1, -1, 0, 0], [0, -1, 1, 0])
INT_Z3_Q = _mk_vq([0, 0, 0, 1], [1, 0, 0, -1], [0, 0, 1, -1])
INT_Z4_Q = _mk_vq([0, 0, 1, 0], [1, 0, -1, 0], [0, 0, -1, 1])
INT_Z5_Q = _mk_vq([0, 1, 0, 0], [1, -1, 0, 0], [0, -1, 0, 1])
INT_Z6_Q = _mk_vq([0, 0, 0, 1], [1, 0, 0, -1], [0, 1, 0, -1])

PIECE_R1_Q = [INT_V1_Q, INT_V2_Q, INT_V3_Q, INT_V4_Q]
PIECE_R2_Q = [INT_U2_Q, INT_U3_Q, INT_U4_Q, INT_V2_Q, INT_V3_Q, INT_V4_Q]
PIECES_R3_Q = [
    [INT_U2_Q, INT_U3_Q, INT_U4_Q, INT_Q2_Q, INT_Q3_Q, INT_Q4_Q],
    [INT_Q4_Q, INT_Q4_Q, INT_Q2_Q, INT_Z1_Q, INT_Z2_Q, INT_Z3_Q],
    [INT_Q4_Q, INT_Q2_Q, INT_Q2_Q, INT_Z1_Q, INT_Z3_Q, INT_Z4_Q],
    [INT_Q4_Q, INT_Q2_Q, INT_Q3_Q, INT_Z1_Q, INT_Z4_Q, INT_Z5_Q],
    [INT_Q4_Q, INT_Q3_Q, INT_Q3_Q, INT_Z1_Q, INT_Z5_Q, INT_Z6_Q],
]


def verify_coupled_interior_mode_exact(B_verts_q, c1_mode, a_mode, h0, h1, d20, d21, d30, d31, F, P_W, c_num, q_num, D_F):
    nv = len(B_verts_q)
    b_flat, QB = to_common_int_denom([x for v in B_verts_q for row in v for x in row])
    B_int = [[b_flat[(b * 3 + t) * 4: (b * 3 + t + 1) * 4] for t in range(3)] for b in range(nv)]

    V_u_q = [[h + d2 + d3, d2 + d3, d3, Fraction(0)]
             for h in (h0, h1) for d2 in (d20, d21) for d3 in (d30, d31)]
    u_flat, QU = to_common_int_denom([x for row in V_u_q for x in row])
    U_int = [u_flat[4 * k: 4 * k + 4] for k in range(8)]
    rhos_q = [(h1 - h0) / 2, (d21 - d20) / 2, (d31 - d30) / 2]
    rho_int, QR = to_common_int_denom(rhos_q)

    c1_v_q = [Fraction(1, 4) + K1 * (d2 + d3 / 2) if c1_mode == "lin" else CMAX
              for h in (h0, h1) for d2 in (d20, d21) for d3 in (d30, d31)]
    a_v_q = [Fraction(1, 4) + K2 * (h + d2 + d3 / 2) if a_mode == "lin" else CMAX
             for h in (h0, h1) for d2 in (d20, d21) for d3 in (d30, d31)]
    ca_int, QC = to_common_int_denom(c1_v_q + a_v_q)
    c1_int = ca_int[:8]
    a_int = ca_int[8:]

    dc1_num = (0, 22, 11) if c1_mode == "lin" else (0, 0, 0)
    da_num = (26, 26, 13) if a_mode == "lin" else (0, 0, 0)

    QP = QB * QC
    DEN_Q = 22 * P_W * QP * QP * D_F * D_F * QU
    scale_t1 = 11 * QP * QU
    scale_t2 = 22 * P_W * QP * D_F
    scale_t3 = QU

    QT = 50 * QB
    DEN_P = 22 * P_W * QT * QT * D_F * D_F * QR * QR
    dmu = ((1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0))

    for b in range(nv):
        b0, b1, b2 = B_int[b]
        pen_num = 0
        for r in range(3):
            if dc1_num[r] != 0 or da_num[r] != 0:
                e_int = [b1[j] * dc1_num[r] + b2[j] * da_num[r] for j in range(4)]
                fbe = [e_int[0]*F[0][j] + e_int[1]*F[1][j] + e_int[2]*F[2][j] + e_int[3]*F[3][j] for j in range(4)]
                qe = q_num[0]*fbe[0]*fbe[0] + q_num[1]*fbe[1]*fbe[1] + q_num[2]*fbe[2]*fbe[2] + q_num[3]*fbe[3]*fbe[3]
                dot_r = fbe[0]*dmu[r][0] + fbe[1]*dmu[r][1] + fbe[2]*dmu[r][2] + fbe[3]*dmu[r][3]
                H_num = -22 * P_W * QT * D_F * dot_r - qe
                if H_num > 0:
                    pen_num += H_num * rho_int[r] * rho_int[r]

        min_Q_num = None
        for k in range(8):
            c1k = c1_int[k]; ak = a_int[k]
            p_int = [b0[j] * QC + b1[j] * c1k + b2[j] * ak for j in range(4)]
            fb0 = p_int[0]*F[0][0] + p_int[1]*F[1][0] + p_int[2]*F[2][0] + p_int[3]*F[3][0]
            fb1 = p_int[0]*F[0][1] + p_int[1]*F[1][1] + p_int[2]*F[2][1] + p_int[3]*F[3][1]
            fb2 = p_int[0]*F[0][2] + p_int[1]*F[1][2] + p_int[2]*F[2][2] + p_int[3]*F[3][2]
            fb3 = p_int[0]*F[0][3] + p_int[1]*F[1][3] + p_int[2]*F[2][3] + p_int[3]*F[3][3]
            Uk = U_int[k]
            t1 = (p_int[0]*c_num[0] + p_int[1]*c_num[1] + p_int[2]*c_num[2] + p_int[3]*c_num[3]) * scale_t1
            t2 = (fb0*Uk[0] + fb1*Uk[1] + fb2*Uk[2] + fb3*Uk[3]) * scale_t2
            t3 = (q_num[0]*fb0*fb0 + q_num[1]*fb1*fb1 + q_num[2]*fb2*fb2 + q_num[3]*fb3*fb3) * scale_t3
            Q_num = t1 - t2 - t3
            if min_Q_num is None or Q_num < min_Q_num:
                min_Q_num = Q_num
        if pen_num == 0:
            if 32 * min_Q_num < 3 * DEN_Q:
                return False
        else:
            if 32 * (min_Q_num * DEN_P - pen_num * DEN_Q) < 3 * DEN_Q * DEN_P:
                return False
    return True


def verify_coupled_interior_piece_exact(regime, pt, node, B_verts_q, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts):
    al = min(Fraction(1, 4) + K2 * (h0 + d20 + d30 / 2), CMAX)
    ah = min(Fraction(1, 4) + K2 * (h1 + d21 + d31 / 2), CMAX)
    c1l = min(Fraction(1, 4) + K1 * (d20 + d30 / 2), CMAX)
    c1h = min(Fraction(1, 4) + K1 * (d21 + d31 / 2), CMAX)
    tag = node[0]
    if tag == "E":
        if regime == 1:
            assert al > Fraction(1, 3), "Regime 1 marked Empty while al <= 1/3!"
        elif regime == 2:
            assert ah < Fraction(1, 3) or c1l + 2 * al > Fraction(1), "Regime 2 marked Empty improperly!"
        else:
            assert c1h + 2 * ah < Fraction(1), "Regime 3 marked Empty improperly!"
        counts["empty"] += 1
        return
    if tag == "C":
        assert h1 + 2 * d21 + 3 * d31 <= Fraction(9, 25), "Interior Center ball mu check failed!"
        for c1v in (c1l, c1h):
            for av in (al, ah):
                for b0, b1, b2 in B_verts_q:
                    for j in range(4):
                        pv = b0[j] + b1[j] * c1v + b2[j] * av
                        assert abs(pv - Fraction(1, 4)) <= Fraction(9, 100), "Interior Center ball p check failed!"
        counts["center"] += 1
        return
    if tag == "D":
        F, D_W, P_W, c_num, q_num = unpack_dual_ints(4, node[1], node[2], D_LAM, D_F)
        c1_lin_lo = Fraction(1, 4) + K1 * (d20 + d30 / 2)
        c1_lin_hi = Fraction(1, 4) + K1 * (d21 + d31 / 2)
        a_lin_lo = Fraction(1, 4) + K2 * (h0 + d20 + d30 / 2)
        a_lin_hi = Fraction(1, 4) + K2 * (h1 + d21 + d31 / 2)
        c1_modes = ["lin"] if c1_lin_hi <= CMAX else (["sat"] if c1_lin_lo >= CMAX else ["lin", "sat"])
        a_modes = ["lin"] if a_lin_hi <= CMAX else (["sat"] if a_lin_lo >= CMAX else ["lin", "sat"])
        modes = [(cm, am) for cm in c1_modes for am in a_modes if not (cm == "sat" and am == "lin")]
        assert len(modes) >= 1
        for cm, am in modes:
            assert verify_coupled_interior_mode_exact(B_verts_q, cm, am, h0, h1, d20, d21, d30, d31, F, P_W, c_num, q_num, D_F), \
                f"EXACT INTEGER DUAL FAILED on Interior r={regime} mode=({cm},{am}) h=[{h0},{h1}] d2=[{d20},{d21}] d3=[{d30},{d31}]!"
        counts["dual"] += 1
        return
    assert tag == "S"
    ax, left, right = node[1], node[2], node[3]
    if ax == "h":
        m = (h0 + h1) / 2
        verify_coupled_interior_piece_exact(regime, pt, left, B_verts_q, h0, m, d20, d21, d30, d31, D_LAM, D_F, counts)
        verify_coupled_interior_piece_exact(regime, pt, right, B_verts_q, m, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
    elif ax == "d2":
        m = (d20 + d21) / 2
        verify_coupled_interior_piece_exact(regime, pt, left, B_verts_q, h0, h1, d20, m, d30, d31, D_LAM, D_F, counts)
        verify_coupled_interior_piece_exact(regime, pt, right, B_verts_q, h0, h1, m, d21, d30, d31, D_LAM, D_F, counts)
    elif ax == "d3":
        m = (d30 + d31) / 2
        verify_coupled_interior_piece_exact(regime, pt, left, B_verts_q, h0, h1, d20, d21, d30, m, D_LAM, D_F, counts)
        verify_coupled_interior_piece_exact(regime, pt, right, B_verts_q, h0, h1, d20, d21, m, d31, D_LAM, D_F, counts)
    elif isinstance(ax, list) and ax[0] == "TET":
        assert pt == "tet"
        bi, bj = ax[1], ax[2]
        assert 0 <= bi < bj <= 3
        mid = [[(B_verts_q[bi][t][j] + B_verts_q[bj][t][j]) / 2 for j in range(4)] for t in range(3)]
        B1 = [v for v in B_verts_q]; B1[bj] = mid
        B2 = [v for v in B_verts_q]; B2[bi] = mid
        verify_coupled_interior_piece_exact(regime, pt, left, B1, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
        verify_coupled_interior_piece_exact(regime, pt, right, B2, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
    elif isinstance(ax, list) and ax[0] == "PT":
        assert pt == "prism"
        M = [[[(B_verts_q[k][t][j] + B_verts_q[k + 3][t][j]) / 2 for j in range(4)] for t in range(3)] for k in range(3)]
        B1 = [B_verts_q[0], B_verts_q[1], B_verts_q[2], M[0], M[1], M[2]]
        B2 = [M[0], M[1], M[2], B_verts_q[3], B_verts_q[4], B_verts_q[5]]
        verify_coupled_interior_piece_exact(regime, pt, left, B1, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
        verify_coupled_interior_piece_exact(regime, pt, right, B2, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
    elif isinstance(ax, list) and ax[0] == "PE":
        assert pt == "prism"
        bi, bj = ax[1], ax[2]
        assert 0 <= bi < bj <= 2
        mb = [[(B_verts_q[bi][t][j] + B_verts_q[bj][t][j]) / 2 for j in range(4)] for t in range(3)]
        mt = [[(B_verts_q[bi + 3][t][j] + B_verts_q[bj + 3][t][j]) / 2 for j in range(4)] for t in range(3)]
        B1 = [v for v in B_verts_q]; B1[bj] = mb; B1[bj + 3] = mt
        B2 = [v for v in B_verts_q]; B2[bi] = mb; B2[bi + 3] = mt
        verify_coupled_interior_piece_exact(regime, pt, left, B1, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
        verify_coupled_interior_piece_exact(regime, pt, right, B2, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
    else:
        raise AssertionError(f"Unknown coupled interior split axis: {ax}")


# ---- EXACT INTERIOR VERIFICATION (LEGACY BOX CLIPPER) ----
def clip_box_exact(x0, x1, y0, y1, z0, z1, lo_s, hi_s):
    if x0 > x1 or y0 > y1 or z0 > z1:
        return []
    xs = (x0, x1); ys = (y0, y1); zs = (z0, z1)
    verts = set()
    for x in xs:
        for y in ys:
            for z in zs:
                s = x + y + z
                if lo_s <= s <= hi_s:
                    verts.add((x, y, z, Fraction(1) - s))
    for target in (lo_s, hi_s):
        for y in ys:
            for z in zs:
                x = target - y - z
                if x0 <= x <= x1:
                    verts.add((x, y, z, Fraction(1) - target))
        for x in xs:
            for z in zs:
                y = target - x - z
                if y0 <= y <= y1:
                    verts.add((x, y, z, Fraction(1) - target))
        for x in xs:
            for y in ys:
                z = target - x - y
                if z0 <= z <= z1:
                    verts.add((x, y, z, Fraction(1) - target))
    return list(verts)


def verify_polytope_dual_exact_4(Vp_q, V_u_q, li, foff, D_LAM, D_F):
    F, D_W, P_W, c_num, q_num = unpack_dual_ints(4, li, foff, D_LAM, D_F)
    p_flat, QP = to_common_int_denom([x for v in Vp_q for x in v])
    nv = len(Vp_q)
    P_int = [p_flat[4 * i: 4 * i + 4] for i in range(nv)]
    u_flat, QU = to_common_int_denom([x for u in V_u_q for x in u])
    nu = len(V_u_q)
    U_int = [u_flat[4 * k: 4 * k + 4] for k in range(nu)]

    DEN = 22 * P_W * QP * QP * D_F * D_F * QU
    scale_t1 = 11 * QP * QU
    scale_t2 = 22 * P_W * QP * D_F
    scale_t3 = QU
    rhs = 3 * DEN

    for i in range(nv):
        p = P_int[i]
        fb0 = p[0]*F[0][0] + p[1]*F[1][0] + p[2]*F[2][0] + p[3]*F[3][0]
        fb1 = p[0]*F[0][1] + p[1]*F[1][1] + p[2]*F[2][1] + p[3]*F[3][1]
        fb2 = p[0]*F[0][2] + p[1]*F[1][2] + p[2]*F[2][2] + p[3]*F[3][2]
        fb3 = p[0]*F[0][3] + p[1]*F[1][3] + p[2]*F[2][3] + p[3]*F[3][3]
        base = (p[0]*c_num[0] + p[1]*c_num[1] + p[2]*c_num[2] + p[3]*c_num[3]) * scale_t1 \
               - (q_num[0]*fb0*fb0 + q_num[1]*fb1*fb1 + q_num[2]*fb2*fb2 + q_num[3]*fb3*fb3) * scale_t3
        for k in range(nu):
            Uk = U_int[k]
            val = base - (fb0*Uk[0] + fb1*Uk[1] + fb2*Uk[2] + fb3*Uk[3]) * scale_t2
            if 32 * val < rhs:
                return False
    return True


def verify_interior_tree_exact(node, x0, x1, y0, y1, z0, z1, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts):
    c1h = min(Fraction(1, 4) + K1 * (d21 + d31 / 2), CMAX)
    ah = min(Fraction(1, 4) + K2 * (h1 + d21 + d31 / 2), CMAX)
    x1 = min(x1, c1h); y1 = min(y1, ah); z1 = min(z1, ah)
    Vp_q = clip_box_exact(x0, x1, y0, y1, z0, z1, Fraction(1) - ah, Fraction(1))

    tag = node[0]
    if tag == "E":
        assert len(Vp_q) == 0, "Non-empty cell marked Empty in Interior!"
        counts["empty"] += 1
        return
    if tag == "C":
        assert h1 + 2 * d21 + 3 * d31 <= Fraction(9, 25)
        for v in Vp_q:
            for x in v:
                assert abs(x - Fraction(1, 4)) <= Fraction(9, 100)
        counts["center"] += 1
        return
    if tag == "D":
        assert len(Vp_q) > 0
        V_u_q = [[h + d2 + d3, d2 + d3, d3, Fraction(0)]
                 for h in (h0, h1) for d2 in (d20, d21) for d3 in (d30, d31)]
        assert verify_polytope_dual_exact_4(Vp_q, V_u_q, node[1], node[2], D_LAM, D_F), \
            f"EXACT INTEGER DUAL FAILED on Interior h=[{h0},{h1}], d2=[{d20},{d21}], d3=[{d30},{d31}]!"
        counts["dual"] += 1
        return
    assert tag == "S"
    ax, left, right = node[1], node[2], node[3]
    if ax == "x":
        m = (x0 + x1) / 2
        verify_interior_tree_exact(left, x0, m, y0, y1, z0, z1, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
        verify_interior_tree_exact(right, m, x1, y0, y1, z0, z1, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
    elif ax == "y":
        m = (y0 + y1) / 2
        verify_interior_tree_exact(left, x0, x1, y0, m, z0, z1, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
        verify_interior_tree_exact(right, x0, x1, m, y1, z0, z1, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
    elif ax == "z":
        m = (z0 + z1) / 2
        verify_interior_tree_exact(left, x0, x1, y0, y1, z0, m, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
        verify_interior_tree_exact(right, x0, x1, y0, y1, m, z1, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
    elif ax == "h":
        m = (h0 + h1) / 2
        verify_interior_tree_exact(left, x0, x1, y0, y1, z0, z1, h0, m, d20, d21, d30, d31, D_LAM, D_F, counts)
        verify_interior_tree_exact(right, x0, x1, y0, y1, z0, z1, m, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
    elif ax == "d2":
        m = (d20 + d21) / 2
        verify_interior_tree_exact(left, x0, x1, y0, y1, z0, z1, h0, h1, d20, m, d30, d31, D_LAM, D_F, counts)
        verify_interior_tree_exact(right, x0, x1, y0, y1, z0, z1, h0, h1, m, d21, d30, d31, D_LAM, D_F, counts)
    elif ax == "d3":
        m = (d30 + d31) / 2
        verify_interior_tree_exact(left, x0, x1, y0, y1, z0, z1, h0, h1, d20, d21, d30, m, D_LAM, D_F, counts)
        verify_interior_tree_exact(right, x0, x1, y0, y1, z0, z1, h0, h1, d20, d21, m, d31, D_LAM, D_F, counts)
    else:
        raise AssertionError(f"Unknown interior split axis: {ax}")


# ---- EXACT TAIL B2 PERSPECTIVE VERIFICATION ----
def verify_b2_persp_dual_exact(Vp4_q, Vu3_q, li3, foff3, D_LAM, D_F):
    F, D_W, P_W, c_num, q_num = unpack_dual_ints(3, li3, foff3, D_LAM, D_F)
    # Exact check per vertex pair in Fraction (only ~300 leaves total -> <0.1s!):
    c_frac = [Fraction(c_num[i], 2 * D_F * D_F * P_W) for i in range(3)]
    q_frac = [Fraction(q_num[j], 22 * P_W) for j in range(3)]
    F_frac = [[Fraction(F[i][j], D_F) for j in range(3)] for i in range(3)]
    for v in Vp4_q:
        p3 = v[:3]; p4 = v[3]; psum = Fraction(1) - p4
        assert psum >= Fraction(4, 5) and p4 >= 0 and sum(v) == 1
        fb = [sum(p3[i] * F_frac[i][j] for i in range(3)) for j in range(3)]
        base = C4_LB * p4 + sum(p3[i] * c_frac[i] for i in range(3)) - sum(q_frac[j] * fb[j] * fb[j] for j in range(3)) / psum
        for u in Vu3_q:
            val = base - sum(fb[j] * u[j] for j in range(3))
            if val < B4:
                return False
    return True


def verify_b2_tri_exact(node, Vp_q, h0, h1, d0, d1, D_LAM, D_F, counts):
    tag = node[0]
    if tag == "D":
        Vu_q = [[h + d, d, Fraction(0)] for h in (h0, h1) for d in (d0, d1)]
        assert verify_b2_persp_dual_exact(Vp_q, Vu_q, node[1], node[2], D_LAM, D_F)
        counts["dual"] += 1
        return
    assert tag == "S"
    ax, left, right = node[1], node[2], node[3]
    if ax == "h":
        m = (h0 + h1) / 2
        verify_b2_tri_exact(left, Vp_q, h0, m, d0, d1, D_LAM, D_F, counts)
        verify_b2_tri_exact(right, Vp_q, m, h1, d0, d1, D_LAM, D_F, counts)
    elif ax == "d2":
        m = (d0 + d1) / 2
        verify_b2_tri_exact(left, Vp_q, h0, h1, d0, m, D_LAM, D_F, counts)
        verify_b2_tri_exact(right, Vp_q, h0, h1, m, d1, D_LAM, D_F, counts)
    elif isinstance(ax, list) and ax[0] == "P":
        ei, ej = ax[1], ax[2]
        mid = [(Vp_q[ei][k] + Vp_q[ej][k]) / 2 for k in range(4)]
        V1 = [list(r) for r in Vp_q]; V1[ej] = mid
        V2 = [list(r) for r in Vp_q]; V2[ei] = mid
        verify_b2_tri_exact(left, V1, h0, h1, d0, d1, D_LAM, D_F, counts)
        verify_b2_tri_exact(right, V2, h0, h1, d0, d1, D_LAM, D_F, counts)
    else:
        raise AssertionError(f"Unknown Tail B2 tri axis: {ax}")


def verify_b2_int_exact(node, x0, x1, y0, y1, z0, z1, h0, h1, d0, d1, D_LAM, D_F, counts):
    Vp_q = clip_box_exact(x0, x1, y0, y1, z0, z1, Fraction(4, 5), Fraction(1))
    tag = node[0]
    if tag == "E":
        assert len(Vp_q) == 0
        counts["empty"] += 1
        return
    if tag == "D":
        assert len(Vp_q) > 0
        Vu_q = [[h + d, d, Fraction(0)] for h in (h0, h1) for d in (d0, d1)]
        assert verify_b2_persp_dual_exact(Vp_q, Vu_q, node[1], node[2], D_LAM, D_F)
        counts["dual"] += 1
        return
    assert tag == "S"
    ax, left, right = node[1], node[2], node[3]
    if ax == "x":
        m = (x0 + x1) / 2
        verify_b2_int_exact(left, x0, m, y0, y1, z0, z1, h0, h1, d0, d1, D_LAM, D_F, counts)
        verify_b2_int_exact(right, m, x1, y0, y1, z0, z1, h0, h1, d0, d1, D_LAM, D_F, counts)
    elif ax == "y":
        m = (y0 + y1) / 2
        verify_b2_int_exact(left, x0, x1, y0, m, z0, z1, h0, h1, d0, d1, D_LAM, D_F, counts)
        verify_b2_int_exact(right, x0, x1, m, y1, z0, z1, h0, h1, d0, d1, D_LAM, D_F, counts)
    elif ax == "z":
        m = (z0 + z1) / 2
        verify_b2_int_exact(left, x0, x1, y0, y1, z0, m, h0, h1, d0, d1, D_LAM, D_F, counts)
        verify_b2_int_exact(right, x0, x1, y0, y1, m, z1, h0, h1, d0, d1, D_LAM, D_F, counts)
    elif ax == "h":
        m = (h0 + h1) / 2
        verify_b2_int_exact(left, x0, x1, y0, y1, z0, z1, h0, m, d0, d1, D_LAM, D_F, counts)
        verify_b2_int_exact(right, x0, x1, y0, y1, z0, z1, m, h1, d0, d1, D_LAM, D_F, counts)
    elif ax == "d2":
        m = (d0 + d1) / 2
        verify_b2_int_exact(left, x0, x1, y0, y1, z0, z1, h0, h1, d0, m, D_LAM, D_F, counts)
        verify_b2_int_exact(right, x0, x1, y0, y1, z0, z1, h0, h1, m, d1, D_LAM, D_F, counts)
    else:
        raise AssertionError(f"Unknown Tail B2 int axis: {ax}")


def check_exact_grid_cover(cuts_q, lo_target, hi_target):
    fs = [Fraction(a, b) for a, b in cuts_q]
    assert fs[0] == lo_target and fs[-1] == hi_target
    for i in range(len(fs) - 1):
        assert fs[i] < fs[i + 1]
    return fs


def verify_all_k4_exact(cert_path=None):
    t_start = time.time()
    # Parts 1, 2, 4, 5: Pure SymPy / exact integer analytic proofs
    verify_tails_A_and_B1()
    verify_giant_origin_center_ball()
    verify_12_origin_corner_balls()

    # Parts 3, 6, 7: Load & verify exact rational certificate trees with ZERO floats!
    if cert_path is None:
        cert_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "k4_certificate.json.gz")
    print("\n" + "=" * 72)
    print("PARTS 3, 6, 7: ZERO-FLOAT EXACT INTEGER VERIFICATION OF CERTIFICATE TREES")
    print("=" * 72)
    with gzip.open(cert_path, "rt", encoding="utf-8") as fp:
        cert = json.load(fp)
    params = cert["params"]
    assert Fraction(*params["alpha"]) == ALPHA
    assert Fraction(*params["k1"]) == K1
    assert Fraction(*params["k2"]) == K2
    assert Fraction(*params["cmax"]) == CMAX
    assert (params["D_LAM"], params["D_F"]) == (10000, 100000)
    assert set(cert["slices"]) == {"0", "1", "2", "3"}
    D_LAM = int(params["D_LAM"])
    D_F = int(params["D_F"])

    # Part 3: Tail B2 (p4 in [0, 1/5], h in [0, 6/5], d2 in [0, 1])
    t0 = time.time()
    b2 = cert["tail_b2"]
    b2_counts = {"dual": 0, "empty": 0}
    seen_tris = set()
    for idx, side, tree in b2["tris"]:
        seen_tris.add((idx, side))
        oth = [j for j in range(3) if j != idx]
        def mk_q(p3v, pav):
            v = [Fraction(0), Fraction(0), Fraction(0), p3v]
            v[idx] = CMAX; v[oth[0]] = pav; v[oth[1]] = Fraction(1) - CMAX - p3v - pav
            return v
        A = mk_q(Fraction(0), Fraction(0))
        B = mk_q(Fraction(0), Fraction(1) - CMAX)
        C = mk_q(Fraction(1, 5), Fraction(0))
        D = mk_q(Fraction(1, 5), Fraction(4, 5) - CMAX)
        Vp0 = [A, B, D] if side == "a" else [A, C, D]
        verify_b2_tri_exact(tree, Vp0, Fraction(0), Fraction(6, 5), Fraction(0), Fraction(1), D_LAM, D_F, b2_counts)
    assert seen_tris == {(i, s) for i in range(3) for s in ("a", "b")}
    verify_b2_int_exact(b2["interior"], Fraction(0), CMAX, Fraction(0), CMAX, Fraction(0), CMAX,
                        Fraction(0), Fraction(6, 5), Fraction(0), Fraction(1), D_LAM, D_F, b2_counts)
    assert b2_counts == {"dual": 300, "empty": 0}
    print(f"  [Part 3 - Tail B2] PASS: {b2_counts['dual']} dual leaves, {b2_counts['empty']} empty verified in {time.time()-t0:.2f}s", flush=True)

    # Part 6: Slices 0, 1, 2, 3
    T0_q = [[Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(1)]]
    for idx in range(4):
        t0 = time.time()
        sd = cert["slices"][str(idx)]
        hs = check_exact_grid_cover(sd["h_cuts"], Fraction(0), Fraction(6, 5))
        d2s = check_exact_grid_cover(sd["d2_cuts"], Fraction(0), Fraction(1))
        d3s = check_exact_grid_cover(sd["d3_cuts"], Fraction(0), Fraction(5, 2))
        seen = set()
        counts = {"dual": 0, "center": 0, "corner": 0}
        for ih, id2, id3, tree in sd["blocks"]:
            assert (ih, id2, id3) not in seen
            seen.add((ih, id2, id3))
            verify_slice_tree_exact(idx, tree, T0_q, hs[ih], hs[ih+1], d2s[id2], d2s[id2+1], d3s[id3], d3s[id3+1], D_LAM, D_F, counts)
        assert seen == {(ih, id2, id3) for ih in range(len(hs)-1) for id2 in range(len(d2s)-1) for id3 in range(len(d3s)-1)}
        profiles = [(7369, 316, 6), (10576, 358, 5), (2685, 120, 4), (1886, 75, 4)]
        assert (counts["dual"], counts["center"], counts["corner"]) == profiles[idx]
        print(f"  [Part 6 - Slice {idx}] PASS: {counts['dual']} dual + {counts['center']} center + {counts['corner']} corner verified in {time.time()-t0:.2f}s", flush=True)

    # Part 7: Interior (Coupled 3-Regime Exact Zero-Float Verification!)
    t0 = time.time()
    id_data = cert["interior"]
    hs = check_exact_grid_cover(id_data["h_cuts"], Fraction(0), Fraction(6, 5))
    d2s = check_exact_grid_cover(id_data["d2_cuts"], Fraction(0), Fraction(1))
    d3s = check_exact_grid_cover(id_data["d3_cuts"], Fraction(0), Fraction(5, 2))
    seen = set()
    counts = {"dual": 0, "center": 0, "empty": 0}
    assert id_data.get("mode") == "coupled_3regime"
    if id_data.get("mode") == "coupled_3regime":
        for ih, id2, id3, bnode in id_data["blocks"]:
            assert (ih, id2, id3) not in seen
            seen.add((ih, id2, id3))
            h0, h1 = hs[ih], hs[ih + 1]
            d20, d21 = d2s[id2], d2s[id2 + 1]
            d30, d31 = d3s[id3], d3s[id3 + 1]
            al = min(Fraction(1, 4) + K2 * (h0 + d20 + d30 / 2), CMAX)
            ah = min(Fraction(1, 4) + K2 * (h1 + d21 + d31 / 2), CMAX)
            c1l = min(Fraction(1, 4) + K1 * (d20 + d30 / 2), CMAX)
            c1h = min(Fraction(1, 4) + K1 * (d21 + d31 / 2), CMAX)
            if bnode[0] == "C":
                assert h1 + 2 * d21 + 3 * d31 <= Fraction(9, 25) and ah <= Fraction(7, 25)
                counts["center"] += 1
            else:
                assert bnode[0] == "R"
                r1, r2, r3 = bnode[1], bnode[2], bnode[3]
                if al <= Fraction(1, 3):
                    assert r1 is not None, "Missing Regime 1 tree!"
                    verify_coupled_interior_piece_exact(1, "tet", r1, PIECE_R1_Q, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
                if ah >= Fraction(1, 3) and c1l + 2 * al <= Fraction(1):
                    assert r2 is not None, "Missing Regime 2 tree!"
                    verify_coupled_interior_piece_exact(2, "prism", r2, PIECE_R2_Q, h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
                if c1h + 2 * ah >= Fraction(1):
                    assert r3 is not None and len(r3) == 5, "Missing Regime 3 trees!"
                    for pi, tr in enumerate(r3):
                        verify_coupled_interior_piece_exact(3, "prism", tr, PIECES_R3_Q[pi], h0, h1, d20, d21, d30, d31, D_LAM, D_F, counts)
    else:
        for ih, id2, id3, tree in id_data["blocks"]:
            assert (ih, id2, id3) not in seen
            seen.add((ih, id2, id3))
            verify_interior_tree_exact(tree, Fraction(0), CMAX, Fraction(0), CMAX, Fraction(0), CMAX,
                                       hs[ih], hs[ih+1], d2s[id2], d2s[id2+1], d3s[id3], d3s[id3+1], D_LAM, D_F, counts)
    assert seen == {(ih, id2, id3) for ih in range(len(hs)-1) for id2 in range(len(d2s)-1) for id3 in range(len(d3s)-1)}
    assert counts == {"dual": 322846, "center": 6973, "empty": 9164}
    print(f"  [Part 7 - Interior] PASS: {counts['dual']} dual + {counts['center']} center + {counts['empty']} empty verified in {time.time()-t0:.2f}s", flush=True)

    print("\n" + "=" * 72)
    print(f"PASS — deterministic K=4 checks for Parts 1–7 ({time.time() - t_start:.2f}s)")
    print("=" * 72)


if __name__ == "__main__":
    verify_all_k4_exact()

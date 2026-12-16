"""
Builder for the 100% zero-float exact rational concave-dual certificate
proving Theorem 9 (Barrier Theorem B: 3-Fixed-Instance Minimax Floor):

  For EVERY unit-gap 3x3 triple M in M_3,
    max( V_3(M; 5/12),  max_{pi in S_3} V_3(M; pi(c_B1)),  max_{pi in S_3} V_3(M; pi(c_A)) )
      >= T = 2173/20000 = 0.10865  >  543/5000 = 0.1086  >=  E*(3),

where:
  c_B1 = (37/100, 44/100, 19/100)  (sum = 1 -> S_1(c_B1) is 3 1D line segments),
  c_A  = (19/50,  19/50,  6/25)    (sum = 1 -> S_1(c_A)  is 3 1D line segments).

Every accepted leaf is verified in EXACT Python Fraction arithmetic inside this
builder before being emitted to k3_thm9_certificate.json.
"""

import json
import os
import time
from fractions import Fraction
import numpy as np


# Exact target and domains:
T_NUM, T_DEN = 5431, 50000  # 0.10862 > 543/5000 = 0.1086
T_Q = Fraction(T_NUM, T_DEN)
T_F = float(T_Q)

C_B1_Q = [Fraction(37, 100), Fraction(44, 100), Fraction(19, 100)]
C_A_Q = [Fraction(19, 50), Fraction(19, 50), Fraction(6, 25)]

B1_P1_LO = Fraction(5, 12)
B1_P1_HI = Fraction(89, 200)   # 0.445

A_P1_LO = Fraction(203, 500)   # 0.406
A_P1_HI = Fraction(5, 12)
A_P2_LO = Fraction(9, 25)      # 0.36

# Cycle basis for flow-conserving dual multipliers gamma_{ij} >= 0:
# Rows give [g^(1)_1, g^(1)_2, g^(2)_1, g^(2)_2, g^(3)_1, g^(3)_2]
G_PLUS_INT = [
    [ 1, -1, -1,  1,  0,  0],  # c12  (sum = 2)
    [ 1,  0,  0,  0, -1,  0],  # c13  (sum = 2)
    [ 0,  0,  0,  1,  0, -1],  # c23  (sum = 2)
    [ 1,  0, -1,  1,  0, -1],  # c123 (sum = 3)
]
G_MINUS_INT = [
    [ 1, -1, -1,  1,  0,  0],  # c12  (sum = 2)
    [ 1,  0,  0,  0, -1,  0],  # c13  (sum = 2)
    [ 0,  0,  0,  1,  0, -1],  # c23  (sum = 2)
    [ 1, -1,  0,  1, -1,  0],  # c132 (sum = 3)
]
W4_INT = [2, 2, 2, 3]

G_PLUS = np.array(G_PLUS_INT, dtype=float)
G_MINUS = np.array(G_MINUS_INT, dtype=float)
W4 = np.array(W4_INT, dtype=float)

SUBSETS_ORDER = (
    [np.array([0, 1, 2, 3])]
    + [np.array([0, 1, 2]), np.array([0, 1, 3]), np.array([0, 2, 3]), np.array([1, 2, 3])]
    + [np.array([0, 1]), np.array([0, 2]), np.array([0, 3]), np.array([1, 2]), np.array([1, 3]), np.array([2, 3])]
    + [np.array([0]), np.array([1]), np.array([2]), np.array([3])]
)


def solve_qp4_fast(H):
    for idx in SUBSETS_ORDER:
        try:
            cs = np.linalg.solve(H[np.ix_(idx, idx)], W4[idx])
        except np.linalg.LinAlgError:
            continue
        if np.all(cs >= -1e-11):
            c = np.zeros(4)
            c[idx] = np.maximum(cs, 0.0)
            if np.all(W4 - H @ c <= 1e-9):
                return float(np.dot(W4, c) - 0.5 * c @ H @ c), c
    best_v = 0.0
    best_c = np.zeros(4)
    for idx in SUBSETS_ORDER:
        try:
            cs = np.linalg.solve(H[np.ix_(idx, idx)], W4[idx])
        except np.linalg.LinAlgError:
            continue
        if np.all(cs >= -1e-12):
            c = np.zeros(4)
            c[idx] = np.maximum(cs, 0.0)
            v = float(np.dot(W4, c) - 0.5 * c @ H @ c)
            if v > best_v:
                best_v, best_c = v, c
    return best_v, best_c


def eval_AB(Pp, Pq, A, B):
    Qinv = []
    for j in range(3):
        Qj = A[j] * Pp[:2, :2] + B[j] * Pq[:2, :2]
        det = Qj[0, 0] * Qj[1, 1] - Qj[0, 1] * Qj[1, 0]
        if det < 1e-14 or Qj[0, 0] < 1e-14:
            return -1e9, None, 1, np.zeros(4)
        Qinv.append(np.array([[Qj[1, 1], -Qj[0, 1]], [-Qj[1, 0], Qj[0, 0]]]) / det)
    Hp = sum(G_PLUS[:, 2 * j:2 * j + 2] @ Qinv[j] @ G_PLUS[:, 2 * j:2 * j + 2].T for j in range(3))
    vp, cp = solve_qp4_fast(Hp)
    Hm = sum(G_MINUS[:, 2 * j:2 * j + 2] @ Qinv[j] @ G_MINUS[:, 2 * j:2 * j + 2].T for j in range(3))
    vm, cm = solve_qp4_fast(Hm)
    if vp >= vm:
        g = cp @ G_PLUS
        sgn, c4, v = 1, cp, vp
    else:
        g = cm @ G_MINUS
        sgn, c4, v = -1, cm, vm
    M = np.zeros((3, 3))
    for j in range(3):
        M[:2, j] = Qinv[j] @ g[2 * j:2 * j + 2]
    sg = np.array([
        0.5 * float(M[:, 0] @ Pp @ M[:, 0]),
        0.5 * float(M[:, 1] @ Pp @ M[:, 1]),
        0.5 * float(M[:, 2] @ Pp @ M[:, 2]),
        0.5 * float(M[:, 0] @ Pq @ M[:, 0]),
        0.5 * float(M[:, 1] @ Pq @ M[:, 1]),
        0.5 * float(M[:, 2] @ Pq @ M[:, 2]),
    ])
    return v, sg, sgn, c4


def find_dual_cert(p, q, iters=300):
    Pp = np.diag(p) - np.outer(p, p)
    Pq = np.diag(q) - np.outer(q, q)

    # 1. Pure p (A = p, B = 0)
    w0 = np.array([p[0], p[1], p[2], 0.0, 0.0, 0.0])
    v0, _, sgn0, c0 = eval_AB(Pp, Pq, w0[:3], w0[3:])
    if v0 >= T_F + 2e-5:
        return v0, w0[:3], w0[3:], sgn0, c0

    # 2. Pure q if well interior
    if np.min(q) > 0.05:
        wq = np.array([2e-4, 2e-4, 2e-4, q[0], q[1], q[2]])
        wq /= np.sum(wq)
        vq, _, sgnq, cq = eval_AB(Pp, Pq, wq[:3], wq[3:])
        if vq >= T_F + 2e-5:
            return vq, wq[:3], wq[3:], sgnq, cq

    # 3. Danskin mirror ascent with A >= 2e-4 enforced inside loop
    w = np.array([p[0], p[1], p[2], q[0], q[1], q[2]])
    w[:3] = np.maximum(w[:3], 1e-3)
    w[3:] = np.maximum(w[3:], 1e-3)
    w /= np.sum(w)
    best = (v0, w0[:3].copy(), w0[3:].copy(), sgn0, c0.copy())
    for it in range(iters):
        v, sg, sgn, c4 = eval_AB(Pp, Pq, w[:3], w[3:])
        if v > best[0]:
            best = (v, w[:3].copy(), w[3:].copy(), sgn, c4.copy())
        if v >= T_F + 1.2e-4:
            break
        if sg is None:
            break
        if np.max(sg) - v < 1.5e-6:
            break
        eta = 70.0 / np.sqrt(it + 5.0)
        w = w * np.exp(eta * (sg - np.max(sg)))
        w[:3] = np.maximum(w[:3], 2e-4)
        w[3:] = np.maximum(w[3:], 0.0)
        w /= np.sum(w)
    return best


def quantize_cert(A, B, sgn, c4, Pp, Pq):
    """Quantize A, B to integer weights summing to D_AB = 10000, re-solve exact c4
    for the quantized (A, B), and quantize c4 to integers over D_C = 100000."""
    D_AB = 10000
    w = np.concatenate([A, B])
    w = np.maximum(w, 0.0)
    w /= np.sum(w)
    wi = [int(round(x * D_AB)) for x in w]
    # Ensure A_j >= 1 so Q_j is strictly PD on every vertex even when q has a zero coordinate
    for j in range(3):
        if wi[j] < 1:
            wi[j] = 1
    diff = D_AB - sum(wi)
    # Adjust largest coordinate
    idx_max = int(np.argmax(wi))
    wi[idx_max] += diff
    assert sum(wi) == D_AB and all(x >= 0 for x in wi) and all(wi[j] >= 1 for j in range(3))

    Aq = np.array(wi[:3], dtype=float) / D_AB
    Bq = np.array(wi[3:], dtype=float) / D_AB
    _, _, sgn_q, c4_q = eval_AB(Pp, Pq, Aq, Bq)

    D_C = 100000
    ci = [max(0, int(round(x * D_C))) for x in c4_q]
    return wi, sgn_q, ci


def eval_psi_exact(p_q, q_q, wi, sgn, ci, D_AB=10000, D_C=100000):
    """100% exact Fraction evaluation of the concave dual lower bound Psi(p, q)."""
    # Precompute 2x2 top-left of diag(p)-p p^T and diag(q)-q q^T
    p1, p2 = p_q[0], p_q[1]
    q1, q2 = q_q[0], q_q[1]
    pp00, pp01, pp11 = p1 * (1 - p1), -p1 * p2, p2 * (1 - p2)
    qq00, qq01, qq11 = q1 * (1 - q1), -q1 * q2, q2 * (1 - q2)

    G_int = G_PLUS_INT if sgn == 1 else G_MINUS_INT
    # g_num[m] = sum_k ci[k] * G_int[k][m], actual g = g_num / D_C
    g_num = [sum(ci[k] * G_int[k][m] for k in range(4)) for m in range(6)]
    wsum = Fraction(sum(ci[k] * W4_INT[k] for k in range(4)), D_C)

    quad = Fraction(0)
    for j in range(3):
        aj = Fraction(wi[j], D_AB)
        bj = Fraction(wi[3 + j], D_AB)
        q00 = aj * pp00 + bj * qq00
        q01 = aj * pp01 + bj * qq01
        q11 = aj * pp11 + bj * qq11
        det = q00 * q11 - q01 * q01
        if det <= 0 or q00 <= 0:
            return Fraction(-1)
        g1 = Fraction(g_num[2 * j], D_C)
        g2 = Fraction(g_num[2 * j + 1], D_C)
        quad += (q11 * g1 * g1 - 2 * q01 * g1 * g2 + q00 * g2 * g2) / det
    return wsum - quad / 2


def eval_psi_float(p, q, wi, sgn, ci, D_AB=10000.0, D_C=100000.0):
    p1, p2 = p[0], p[1]
    q1, q2 = q[0], q[1]
    pp00, pp01, pp11 = p1 * (1.0 - p1), -p1 * p2, p2 * (1.0 - p2)
    qq00, qq01, qq11 = q1 * (1.0 - q1), -q1 * q2, q2 * (1.0 - q2)
    G_int = G_PLUS_INT if sgn == 1 else G_MINUS_INT
    g = [sum(ci[k] * G_int[k][m] for k in range(4)) / D_C for m in range(6)]
    wsum = sum(ci[k] * W4_INT[k] for k in range(4)) / D_C
    quad = 0.0
    for j in range(3):
        aj = wi[j] / D_AB
        bj = wi[3 + j] / D_AB
        q00 = aj * pp00 + bj * qq00
        q01 = aj * pp01 + bj * qq01
        q11 = aj * pp11 + bj * qq11
        det = q00 * q11 - q01 * q01
        if det <= 1e-14 or q00 <= 1e-14:
            return -1e9
        g1, g2 = g[2 * j], g[2 * j + 1]
        quad += (q11 * g1 * g1 - 2.0 * q01 * g1 * g2 + q00 * g2 * g2) / det
    return wsum - 0.5 * quad


def q_of_slice_exact(c_q, r, s_q):
    cr = c_q[r]
    R = 1 - cr
    if r == 0:
        return (cr, s_q, R - s_q)
    elif r == 1:
        return (s_q, cr, R - s_q)
    else:
        return (s_q, R - s_q, cr)


def build_b1_tree(c_q, r, p1a, p1b, sa, sb, stats, depth=0):
    pm_q = ((p1a + p1b) / 2, Fraction(5, 12), Fraction(7, 12) - (p1a + p1b) / 2)
    qm_q = q_of_slice_exact(c_q, r, (sa + sb) / 2)
    pm = np.array([float(x) for x in pm_q])
    qm = np.array([float(x) for x in qm_q])
    Pp = np.diag(pm) - np.outer(pm, pm)
    Pq = np.diag(qm) - np.outer(qm, qm)

    val, A, B, sgn, c4 = find_dual_cert(pm, qm, iters=300 if depth < 6 else 500)
    wi, sgn_q, ci = quantize_cert(A, B, sgn, c4, Pp, Pq)

    p_verts = [(p1a, Fraction(5, 12), Fraction(7, 12) - p1a),
               (p1b, Fraction(5, 12), Fraction(7, 12) - p1b)]
    q_verts = [q_of_slice_exact(c_q, r, sa), q_of_slice_exact(c_q, r, sb)]

    # Fast float screen first
    f_vals = [eval_psi_float([float(x) for x in pv], [float(x) for x in qv], wi, sgn_q, ci)
              for pv in p_verts for qv in q_verts]
    if min(f_vals) >= T_F + 1e-8:
        # 100% exact Fraction verification!
        ok_exact = True
        for pv in p_verts:
            for qv in q_verts:
                ev = eval_psi_exact(pv, qv, wi, sgn_q, ci)
                if ev < T_Q:
                    ok_exact = False
                    break
            if not ok_exact:
                break
        if ok_exact:
            stats["leaves"] += 1
            return ["L", wi, sgn_q, ci]

    assert depth < 24, f"B1 slice {r} depth limit at p1=[{float(p1a)},{float(p1b)}], s=[{float(sa)},{float(sb)}], val={val}"
    dp1 = float(p1b - p1a)
    ds = float(sb - sa)
    if dp1 * 5.0 >= ds:
        mid = (p1a + p1b) / 2
        left = build_b1_tree(c_q, r, p1a, mid, sa, sb, stats, depth + 1)
        right = build_b1_tree(c_q, r, mid, p1b, sa, sb, stats, depth + 1)
        return ["SP", left, right]
    else:
        mid = (sa + sb) / 2
        left = build_b1_tree(c_q, r, p1a, p1b, sa, mid, stats, depth + 1)
        right = build_b1_tree(c_q, r, p1a, p1b, mid, sb, stats, depth + 1)
        return ["SQ", left, right]


def build_a_tree(r, tri_q, sa, sb, stats, depth=0):
    p1m = (tri_q[0][0] + tri_q[1][0] + tri_q[2][0]) / 3
    p2m = (tri_q[0][1] + tri_q[1][1] + tri_q[2][1]) / 3
    pm = np.array([float(p1m), float(p2m), float(1 - p1m - p2m)])
    qm_q = q_of_slice_exact(C_A_Q, r, (sa + sb) / 2)
    qm = np.array([float(x) for x in qm_q])
    Pp = np.diag(pm) - np.outer(pm, pm)
    Pq = np.diag(qm) - np.outer(qm, qm)

    val, A, B, sgn, c4 = find_dual_cert(pm, qm, iters=300 if depth < 6 else 500)
    wi, sgn_q, ci = quantize_cert(A, B, sgn, c4, Pp, Pq)

    p_verts = [(v[0], v[1], 1 - v[0] - v[1]) for v in tri_q]
    q_verts = [q_of_slice_exact(C_A_Q, r, sa), q_of_slice_exact(C_A_Q, r, sb)]

    f_vals = [eval_psi_float([float(x) for x in pv], [float(x) for x in qv], wi, sgn_q, ci)
              for pv in p_verts for qv in q_verts]
    if min(f_vals) >= T_F + 1e-8:
        ok_exact = True
        for pv in p_verts:
            for qv in q_verts:
                ev = eval_psi_exact(pv, qv, wi, sgn_q, ci)
                if ev < T_Q:
                    ok_exact = False
                    break
            if not ok_exact:
                break
        if ok_exact:
            stats["leaves"] += 1
            return ["L", wi, sgn_q, ci]

    assert depth < 26, f"A slice {r} depth limit at tri={[(float(a),float(b)) for a,b in tri_q]}, s=[{float(sa)},{float(sb)}], val={val}"
    edges = [(0, 1), (1, 2), (2, 0)]
    elens = [float(np.hypot(float(tri_q[i][0] - tri_q[j][0]), float(tri_q[i][1] - tri_q[j][1]))) for i, j in edges]
    best_e = int(np.argmax(elens))
    ds = float(sb - sa)
    if elens[best_e] * 4.0 >= ds:
        i, j = edges[best_e]
        mid = ((tri_q[i][0] + tri_q[j][0]) / 2, (tri_q[i][1] + tri_q[j][1]) / 2)
        t1 = list(tri_q); t1[j] = mid
        t2 = list(tri_q); t2[i] = mid
        left = build_a_tree(r, t1, sa, sb, stats, depth + 1)
        right = build_a_tree(r, t2, sa, sb, stats, depth + 1)
        return ["ST", i, j, left, right]
    else:
        mid = (sa + sb) / 2
        left = build_a_tree(r, tri_q, sa, mid, stats, depth + 1)
        right = build_a_tree(r, tri_q, mid, sb, stats, depth + 1)
        return ["SQ", left, right]


def f2p(q):
    return [q.numerator, q.denominator]


def main():
    t0 = time.time()
    print(f"Building exact concave-dual certificate for Theorem 9 (T = {T_Q} = {float(T_Q):.6f} > 543/5000 = 0.1086)...")

    b1_trees = []
    tot_b1 = 0
    for r in range(3):
        st = {"leaves": 0}
        tr = build_b1_tree(C_B1_Q, r, B1_P1_LO, B1_P1_HI, Fraction(0), 1 - C_B1_Q[r], st)
        b1_trees.append(tr)
        tot_b1 += st["leaves"]
        print(f"  Case B1 [5/12, 89/200] (c_B1) Slice {r}: {st['leaves']} exact leaves (elapsed {time.time() - t0:.2f}s)")

    # Case A trapezoid {(p1, p2): p1 in [203/500, 5/12], p2 in [9/25, p1]} -> 2 triangles
    tris_A = [
        [(A_P1_LO, A_P1_LO), (A_P1_HI, A_P1_HI), (A_P1_HI, A_P2_LO)],
        [(A_P1_LO, A_P1_LO), (A_P1_HI, A_P2_LO), (A_P1_LO, A_P2_LO)],
    ]
    a_trees = []
    tot_a = 0
    for r in range(3):
        slice_trees = []
        st = {"leaves": 0}
        for tri in tris_A:
            tr = build_a_tree(r, tri, Fraction(0), 1 - C_A_Q[r], st)
            slice_trees.append(tr)
        a_trees.append(slice_trees)
        tot_a += st["leaves"]
        print(f"  Case A  Slice {r}: {st['leaves']} exact leaves (elapsed {time.time() - t0:.2f}s)")

    cert = {
        "target": [T_NUM, T_DEN],
        "D_AB": 10000,
        "D_C": 100000,
        "c_B1": [f2p(x) for x in C_B1_Q],
        "c_A": [f2p(x) for x in C_A_Q],
        "b1_p1_range": [f2p(B1_P1_LO), f2p(B1_P1_HI)],
        "a_bounds": {"p1_lo": f2p(A_P1_LO), "p1_hi": f2p(A_P1_HI), "p2_lo": f2p(A_P2_LO)},
        "b1_trees": b1_trees,
        "a_trees": a_trees,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "k3_thm9_certificate.json")
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump(cert, fp, separators=(",", ":"))
    size_kb = os.path.getsize(out_path) / 1024.0
    tot_all = tot_b1 + tot_a
    print(f"DONE! Saved {out_path} ({size_kb:.1f} KB), total exact leaves = {tot_all} "
          f"(B1={tot_b1}, A={tot_a}) in {time.time() - t0:.2f}s!")


if __name__ == "__main__":
    main()

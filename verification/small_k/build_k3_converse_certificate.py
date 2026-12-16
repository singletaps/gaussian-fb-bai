"""
Build a compact, tree-structured exact-rational certificate for Theorem 6:
  E*(3) <= 543/5000 = 0.1086  (shrinking the K=3 gap vs Theorem 2 by 81.9%!)

Domain: Middle wedge u = d/h in [1/3, 6/5] of Face 2 of the safe set D*:
  a = (1/6 + d - h, 5/12 + 3d/2, 5/12 - 5d/2),  5*a2 + 3*a3 = 10/3.

Every leaf carries ONE constant rational Phase-2 mean nu and THREE constant
rational unit-gap instances theta^(k) = theta_0^(k) + s_k * 1 (k=1,2,3),
plus three rational weights t_12, t_13, t_23 in [0, 1]. Because K(a, h*e_m) is
EXACTLY AFFINE in (d, h), checking the 3 vertices of a triangle in exact
Fraction arithmetic proves the bound for EVERY (d, h) in the triangle and
EVERY Phase-2 allocation b in h*Delta_3 simultaneously!
"""

import json
import os
import time
from fractions import Fraction
import numpy as np

TARGET = Fraction(543, 5000)  # 0.10860000 (vs 125/1152 = 0.10850694, Thm 2 = 0.10902082)
TGT_F = float(TARGET)

MU = np.array([-0.25, 0.0, 0.0])
TH0 = np.array([
    [19 / 24, -5 / 24, -5 / 24],
    [-11 / 24, 13 / 24, -11 / 24],
    [-11 / 24, -11 / 24, 13 / 24],
])

MU_Q = [Fraction(-1, 4), Fraction(0), Fraction(0)]
TH0_Q = [
    [Fraction(19, 24), Fraction(-5, 24), Fraction(-5, 24)],
    [Fraction(-11, 24), Fraction(13, 24), Fraction(-11, 24)],
    [Fraction(-11, 24), Fraction(-11, 24), Fraction(13, 24)],
]

H_RINGS = [Fraction(1, 500), Fraction(1, 150), Fraction(1, 50), Fraction(1, 20), Fraction(1, 8)]
U_RAYS = [
    Fraction(1, 3), Fraction(5, 12), Fraction(1, 2), Fraction(7, 12), Fraction(2, 3),
    Fraction(3, 4), Fraction(5, 6), Fraction(11, 12), Fraction(1), Fraction(11, 10), Fraction(6, 5),
]


def ray_hmax(u_q):
    if u_q <= Fraction(1, 2):
        return Fraction(1, 6) / (1 - u_q)
    return Fraction(1, 6) / u_q


def f2p(f):
    return [int(f.numerator), int(f.denominator)]


def round_q(x, den):
    return Fraction(int(round(x * den)), den)


def best_ts_for_tri(verts, nu, shifts):
    TH = TH0 + np.array(shifts)[:, None]
    B_unit = 0.5 * (TH - nu[None, :]) ** 2
    C_mu = 0.5 * (TH - MU[None, :]) ** 2
    Ls = []
    for (d, h) in verts:
        a = np.array([1 / 6 + d - h, 5 / 12 + 1.5 * d, 5 / 12 - 2.5 * d])
        Ls.append((C_mu @ a)[:, None] + h * B_unit)
    Ls = np.array(Ls)
    ts_best = []
    worst_all = -1e18
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        p = Ls[:, i, :].ravel()
        q = Ls[:, j, :].ravel()
        cands = [0.0, 1.0]
        for a_idx in range(9):
            for b_idx in range(a_idx + 1, 9):
                denom = (p[a_idx] - q[a_idx]) - (p[b_idx] - q[b_idx])
                if abs(denom) > 1e-14:
                    t = (q[b_idx] - q[a_idx]) / denom
                    if 0.0 < t < 1.0:
                        cands.append(t)
        tb = min(cands, key=lambda t: float(np.max(q + t * (p - q))))
        vb = float(np.max(q + tb * (p - q)))
        ts_best.append(tb)
        if vb > worst_all:
            worst_all = vb
    return worst_all, ts_best


def verify_tri_exact(verts_q, nu_q, sh_q, ts_q, target_q):
    th_q = [[TH0_Q[k][j] + sh_q[k] for j in range(3)] for k in range(3)]
    for (d, h) in verts_q:
        a_q = [Fraction(1, 6) + d - h, Fraction(5, 12) + Fraction(3, 2) * d, Fraction(5, 12) - Fraction(5, 2) * d]
        A_q = [Fraction(1, 2) * sum(a_q[j] * (th_q[k][j] - MU_Q[j]) ** 2 for j in range(3)) for k in range(3)]
        L_q = [[A_q[k] + Fraction(1, 2) * h * (th_q[k][m] - nu_q[m]) ** 2 for m in range(3)] for k in range(3)]
        for idx_p, (i, j) in enumerate([(0, 1), (0, 2), (1, 2)]):
            t = ts_q[idx_p]
            if not (0 <= t <= 1):
                return False
            for m in range(3):
                if t * L_q[i][m] + (1 - t) * L_q[j][m] > target_q:
                    return False
    return True


def build_tri_tree(verts_q, depth, stats):
    stats["max_d"] = max(stats["max_d"], depth)
    verts_f = [(float(d), float(h)) for (d, h) in verts_q]
    dm = sum(v[0] for v in verts_f) / 3.0
    hm = sum(v[1] for v in verts_f) / 3.0
    am = np.array([1 / 6 + dm - hm, 5 / 12 + 1.5 * dm, 5 / 12 - 2.5 * dm])
    W = float(np.sum(am))
    sh0 = -np.sum(am[None, :] * (TH0 - MU[None, :]), axis=1) / max(W, 1e-9)
    um = dm / max(hm, 1e-9)

    cands = [
        (np.array([-11 / 24, 1 / 24 + min(4 * dm / (24 * max(hm, 1e-9)), 0.5),
                   1 / 24 - min(4 * dm / (24 * max(hm, 1e-9)), 0.5)]), np.zeros(3)),
        (np.array([-11 / 24, 1 / 24 + min(4 * dm / (24 * max(hm, 1e-9)), 0.5),
                   1 / 24 - min(4 * dm / (24 * max(hm, 1e-9)), 0.5)]), sh0),
        (np.array([-0.25 + 0.6 * min(um, 1.0), -0.45, 0.45]), np.zeros(3)),
        (np.array([-0.25 + 0.6 * min(um, 1.0), -0.45, 0.45]), sh0),
        (np.array([-0.15, 0.21, -0.16]), sh0),
        (np.array([-0.35, 0.22, -0.15]), sh0),
        (np.array([0.05, -0.45, 0.10]), sh0),
        (np.array([-0.15, 0.21, -0.16]), np.zeros(3)),
        (np.array([-0.24, 0.20, -0.15]), np.zeros(3)),
    ]
    best_v = 1e18
    best_p = None
    best_ts = None
    for nu0, s0 in cands:
        v, ts = best_ts_for_tri(verts_f, nu0, s0)
        if v < best_v:
            best_v = v
            best_p = np.concatenate([nu0, s0])
            best_ts = ts

    if best_v > TGT_F - 2e-6:
        dirs = [np.eye(6)[k] for k in range(6)] + [
            np.array([0, 1, -1, 0, 0, 0]),
            np.array([0, 1, 1, 0, 0, 0]),
            np.array([0, 0, 0, 0, 1, -1]),
        ]
        step = 0.08
        for _ in range(11):
            improved = True
            while improved:
                improved = False
                for dv in dirs:
                    for sgn in (-1, 1):
                        cand = best_p + sgn * step * dv
                        v, ts = best_ts_for_tri(verts_f, cand[:3], cand[3:])
                        if v < best_v - 1e-10:
                            best_v = v
                            best_p = cand
                            best_ts = ts
                            improved = True
            step *= 0.5

    if best_v <= TGT_F - 1e-7:
        for den in (200, 1000, 5000, 20000):
            nu_q = [round_q(x, den) for x in best_p[:3]]
            sh_q = [round_q(x, den) for x in best_p[3:]]
            ts_q = [min(Fraction(1), max(Fraction(0), round_q(x, den))) for x in best_ts]
            if verify_tri_exact(verts_q, nu_q, sh_q, ts_q, TARGET):
                stats["leaves"] += 1
                return ["L", [f2p(x) for x in nu_q], [f2p(x) for x in sh_q], [f2p(x) for x in ts_q]]

    if depth >= 12:
        raise RuntimeError(f"Failed at depth {depth}, v={best_v:.8f}, verts={verts_f}")

    bi, bj, bl = 0, 1, -1.0
    for i in range(3):
        for j in range(i + 1, 3):
            L = (verts_f[i][0] - verts_f[j][0]) ** 2 + (verts_f[i][1] - verts_f[j][1]) ** 2
            if L > bl:
                bl, bi, bj = L, i, j
    mid_q = ((verts_q[bi][0] + verts_q[bj][0]) / 2, (verts_q[bi][1] + verts_q[bj][1]) / 2)
    v1 = list(verts_q); v1[bj] = mid_q
    v2 = list(verts_q); v2[bi] = mid_q
    return ["S", bi, bj, build_tri_tree(v1, depth + 1, stats), build_tri_tree(v2, depth + 1, stats)]


def main():
    t0 = time.time()
    O = (Fraction(0), Fraction(0))
    sectors = []
    stats = {"leaves": 0, "max_d": 0}
    print(f"Building tree-structured exact-rational K=3 Face 2 certificate for E*(3) <= {TARGET} ({float(TARGET):.8f})...", flush=True)
    for k in range(len(U_RAYS) - 1):
        u1, u2 = U_RAYS[k], U_RAYS[k + 1]
        l_before = stats["leaves"]
        tris = []
        # Tip triangle [O, (u1*h0, h0), (u2*h0, h0)]
        h0 = H_RINGS[0]
        tris.append(build_tri_tree([O, (u1 * h0, h0), (u2 * h0, h0)], 0, stats))
        # Concentric rings
        for ri in range(len(H_RINGS) - 1):
            ha, hb = H_RINGS[ri], H_RINGS[ri + 1]
            A1 = (u1 * ha, ha); A2 = (u2 * ha, ha)
            B1 = (u1 * hb, hb); B2 = (u2 * hb, hb)
            tris.append(build_tri_tree([A1, A2, B2], 0, stats))
            tris.append(build_tri_tree([A1, B2, B1], 0, stats))
        # Outer ring to boundary
        ha = H_RINGS[-1]
        A1 = (u1 * ha, ha); A2 = (u2 * ha, ha)
        P1 = (u1 * ray_hmax(u1), ray_hmax(u1)); P2 = (u2 * ray_hmax(u2), ray_hmax(u2))
        tris.append(build_tri_tree([A1, A2, P2], 0, stats))
        tris.append(build_tri_tree([A1, P2, P1], 0, stats))
        sectors.append({"k": k, "u1": f2p(u1), "u2": f2p(u2), "trees": tris})
        print(f"  Sector {k:2d} u in [{u1}, {u2}]: +{stats['leaves'] - l_before} leaves (total={stats['leaves']}, max_d={stats['max_d']})", flush=True)

    cert = {
        "target": f2p(TARGET),
        "h_rings": [f2p(x) for x in H_RINGS],
        "u_rays": [f2p(x) for x in U_RAYS],
        "sectors": sectors,
        "stats": stats,
    }
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "k3_converse_certificate.json")
    with open(out, "w", encoding="utf-8") as fp:
        json.dump(cert, fp, separators=(",", ":"))
    print(f"SAVED {out} ({os.path.getsize(out) / 1024:.1f} KB, {stats['leaves']} leaves, max_d={stats['max_d']}) in {time.time() - t0:.2f}s!", flush=True)


if __name__ == "__main__":
    main()

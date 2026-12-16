"""
PARALLEL PRODUCTION EXACT-RATIONAL CERTIFICATE BUILDER FOR E*(4) = 3/32!
Builds compact recursive exact-rational proof trees for:
  1. Tail B2 (h in [0, 6/5], d2 in [0, 1], d3 >= 5/2, p4 in [0, 1/5])
  2. Compact Core Slices 0, 1, 2, 3 (h in [0, 6/5], d2 in [0, 1], d3 in [0, 5/2])
  3. Compact Core Interior (h in [0, 6/5], d2 in [0, 1], d3 in [0, 5/2])

Every leaf dual (lam, f) is rounded to exact integers (D_LAM = 10000, D_F = 100000)
and verified with >= 2e-6 safety margin BEFORE acceptance.
Saves the complete certificate to `verification/small_k/k4_certificate.json.gz`,
which is independently verified with ZERO floats in `verify_k4_exact_proof.py`!
"""
import gzip
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

ALPHA = 11.0 / 25.0
K1 = 11.0 / 25.0
K2 = 13.0 / 25.0
CMAX = 11.0 / 25.0
B4 = 3.0 / 32.0

D_LAM = 10000
D_F = 100000
MARGIN = 2e-6

DMU_DR = np.array([
    [1.0, 0.0, 0.0, 0.0],
    [1.0, 1.0, 0.0, 0.0],
    [1.0, 1.0, 1.0, 0.0],
])


def c1_val(d2, d3):
    return min(0.25 + K1 * (d2 + 0.5 * d3), CMAX)


def a_val(h, d2, d3):
    return min(0.25 + K2 * (h + d2 + 0.5 * d3), CMAX)


def box_U_verts(h0, h1, d20, d21, d30, d31):
    return np.array(
        [[h + d2 + d3, d2 + d3, d3, 0.0]
         for h in (h0, h1) for d2 in (d20, d21) for d3 in (d30, d31)],
        dtype=float,
    )


def proj_simplex(y):
    u = np.sort(y)[::-1]
    cssv = np.cumsum(u) - 1.0
    rho = int(np.sum(u - cssv / np.arange(1, len(y) + 1) > 0)) - 1
    theta = cssv[rho] / (rho + 1.0)
    return np.maximum(y - theta, 0.0)


def round_dual_to_ints(lam, f):
    """Round (lam, f) to exact integers (lam_int, f_off_int) and return their exact float counterparts."""
    K = len(lam)
    # Exact nonnegative integer rounding summing to D_LAM:
    raw = np.maximum(lam, 0.0)
    raw = raw / max(float(np.sum(raw)), 1e-15) * D_LAM
    li = np.floor(raw).astype(int)
    rem = D_LAM - int(np.sum(li))
    if rem > 0:
        order = np.argsort(-(raw - li))
        for k in range(rem):
            li[order[k]] += 1
    assert int(np.sum(li)) == D_LAM and int(np.min(li)) >= 0
    lam_q = li.astype(float) / D_LAM

    # Exact non-positive integer off-diagonal rounding with denominator D_F:
    f_off = []
    f_q = np.zeros((K, K), dtype=float)
    for i in range(K):
        row_sum = 0
        for j in range(K):
            if i == j:
                continue
            v = min(0, int(round(float(f[i, j]) * D_F)))
            f_off.append(v)
            f_q[i, j] = v / D_F
            row_sum += v
        f_q[i, i] = (-row_sum) / D_F
    return li.tolist(), f_off, lam_q, f_q


def exact_opt_lam_K(p, alpha=ALPHA):
    K = len(p)
    v = p * (1.0 - p)
    sumW = K * (alpha / 4.0) + (1.0 - alpha)
    best_val = -1e9
    best_lam = np.full(K, 1.0 / K)
    for mask in range(1, 1 << K):
        A = [j for j in range(K) if (mask >> j) & 1]
        if any(p[j] < 1e-12 for j in A):
            continue
        notA = [j for j in range(K) if j not in A]
        nA = float(len(A))
        s_inv = sum(1.0 / p[j] for j in A)
        s_p = sum(p[j] for j in A)
        s_notp = sum(p[j] for j in notA)
        rhs1 = sumW - len(notA) * (alpha / 4.0) - sum(0.5 * sumW * (1.0 - p[j]) for j in A)
        rhs2 = -(alpha / 4.0) * s_notp - sum(0.5 * sumW * v[j] for j in A)
        det = -nA * nA + s_inv * (s_p - 1.0)
        if abs(det) < 1e-14:
            continue
        Wbar = (-nA * rhs1 + s_inv * rhs2) / det
        kap2 = (-(s_p - 1.0) * rhs1 + nA * rhs2) / det
        W = np.full(K, alpha / 4.0)
        ok = True
        for j in A:
            wj = Wbar + 0.5 * sumW * (1.0 - p[j]) - kap2 / p[j]
            if wj < alpha / 4.0 - 1e-10:
                ok = False
                break
            W[j] = wj
        if not ok:
            continue
        lam = np.maximum((W - alpha / 4.0) / (1.0 - alpha), 0.0)
        sl = float(np.sum(lam))
        if sl <= 1e-12:
            continue
        lam /= sl
        W = alpha / 4.0 + (1.0 - alpha) * lam
        Wb = float(np.dot(p, W))
        val = 0.5 * float(np.dot(W, v)) - (0.5 / sumW) * float(np.dot(p, (W - Wb)**2))
        if val > best_val:
            best_val = val
            best_lam = lam
    return best_lam


def make_cu_rows(mu, alpha=ALPHA):
    K = len(mu)
    cu_rows = np.zeros((K, K))
    for r in range(K):
        others = sorted([(mu[j] + 1.0, j) for j in range(K) if j != r], reverse=True)
        bc = 1e9
        bz = mu[r]
        for m in range(K):
            z = (mu[r] + sum(x[0] for x in others[:m])) / (1.0 + m)
            cost = (z - mu[r])**2 + sum(max(0.0, x[0] - z)**2 for x in others)
            if cost < bc:
                bc = cost
                bz = z
        for j in range(K):
            if j != r:
                cu_rows[r, j] = (alpha / 4.0) * min(0.0, bz - 1.0 - mu[j])
        cu_rows[r, r] = -np.sum(cu_rows[r, :])
    return cu_rows


def build_opt_candidates_4(p, mu, alpha=ALPHA, mu_lo=None):
    mu_t = mu - np.mean(mu)
    lam_opt = exact_opt_lam_K(p, alpha)
    L_list = []
    F_list = []
    eye4 = np.eye(4)

    W = alpha / 4.0 + (1.0 - alpha) * lam_opt
    pW = float(np.dot(p, W))
    term_j = (alpha / 4.0) * (p - 0.25 - mu_t) + W * (-p + pW)
    F = term_j[None, :] - W[:, None] * W[None, :]
    F = np.minimum(F, 0.0)
    np.fill_diagonal(F, 0.0)
    np.fill_diagonal(F, -np.sum(F, axis=1))
    L_list.append(lam_opt)
    F_list.append(F)

    w = proj_simplex((p * W - (alpha / 4.0) * (p - 0.25 - mu_t)) / max(pW, 1e-12))
    L_list.append(lam_opt)
    F_list.append(W[:, None] * (eye4 - w[None, :]))

    cu_rows = make_cu_rows(mu, alpha)
    L_list.append(lam_opt)
    F_list.append(cu_rows)
    cu_lo = make_cu_rows(mu_lo, alpha) if mu_lo is not None else None
    if cu_lo is not None:
        L_list.append(lam_opt)
        F_list.append(cu_lo)

    for ks, ds in [([0, 1, 2], [3]), ([0, 1], [2, 3])]:
        kk = len(ks)
        pk = p[ks]
        pks = float(np.sum(pk))
        qk = pk / pks if pks > 1e-12 else np.full(kk, 1.0 / kk)
        muk = mu[ks]
        mukt = muk - np.mean(muk)
        lk = exact_opt_lam_K(qk, alpha)
        sumWk = kk * (alpha / 4.0) + (1.0 - alpha)
        Wk = alpha / 4.0 + (1.0 - alpha) * lk
        qW = float(np.dot(qk, Wk))
        tj = (alpha / 4.0) * (qk - 1.0 / kk - mukt) + Wk * (-qk + qW / sumWk)
        Fk = tj[None, :] - (Wk[:, None] / sumWk) * Wk[None, :]
        Fk = np.minimum(Fk, 0.0)
        np.fill_diagonal(Fk, 0.0)
        np.fill_diagonal(Fk, -np.sum(Fk, axis=1))
        lam4 = np.zeros(4)
        lam4[ks] = lk
        F4 = np.zeros((4, 4))
        for ri, r in enumerate(ks):
            for ci, c in enumerate(ks):
                F4[r, c] = Fk[ri, ci]
        L_list.append(lam4)
        F_list.append(F4.copy())
        for r in ds:
            F4[r, :] = cu_rows[r, :]
        L_list.append(lam4)
        F_list.append(F4.copy())
        if cu_lo is not None:
            for sc_cu in (1.0, 0.5, 0.25):
                F4s = F4.copy()
                for r in ds:
                    F4s[r, :] = sc_cu * cu_lo[r, :]
                L_list.append(lam4)
                F_list.append(F4s)

    top2 = np.argsort(p)[-2:]
    lp = np.zeros(4)
    lp[top2[0]] = 0.5
    lp[top2[1]] = 0.5
    Wp = alpha / 4.0 + (1.0 - alpha) * lp
    pWp = float(np.dot(p, Wp))
    wp_r1 = proj_simplex((p * Wp - (alpha / 4.0) * (p - 0.25 - mu_t)) / max(pWp, 1e-12))
    L_list.append(lp)
    F_list.append(Wp[:, None] * (eye4 - wp_r1[None, :]))

    return np.array(L_list, float), np.array(F_list, float)


def build_opt_candidates_3(q, mu, alpha=ALPHA):
    mu_t = mu - np.mean(mu)
    lam_opt = exact_opt_lam_K(q, alpha)
    sumW3 = 3.0 * (alpha / 4.0) + (1.0 - alpha)
    L_list = []
    F_list = []
    for lam in (lam_opt, np.full(3, 1.0 / 3.0), np.array([0.5, 0.5, 0.0])):
        W = alpha / 4.0 + (1.0 - alpha) * lam
        qW = float(np.dot(q, W))
        tj = (alpha / 4.0) * (q - 1.0 / 3.0 - mu_t) + W * (-q + qW / sumW3)
        F = tj[None, :] - (W[:, None] / sumW3) * W[None, :]
        F = np.minimum(F, 0.0)
        np.fill_diagonal(F, 0.0)
        np.fill_diagonal(F, -np.sum(F, axis=1))
        L_list.append(lam)
        F_list.append(F)
    cu3 = make_cu_rows(mu, alpha)
    L_list.append(lam_opt)
    F_list.append(cu3)
    # {0, 1} embedded + row 2 C_unif
    p2 = q[:2]
    s2 = float(np.sum(p2))
    q2 = p2 / s2 if s2 > 1e-12 else np.array([0.5, 0.5])
    m2t = mu[:2] - np.mean(mu[:2])
    sumW2 = 2.0 * (alpha / 4.0) + (1.0 - alpha)
    W2 = np.full(2, alpha / 4.0 + 0.5 * (1.0 - alpha))
    qW2 = float(np.dot(q2, W2))
    tj2 = (alpha / 4.0) * (q2 - 0.5 - m2t) + W2 * (-q2 + qW2 / sumW2)
    F2 = tj2[None, :] - (W2[:, None] / sumW2) * W2[None, :]
    F2 = np.minimum(F2, 0.0)
    np.fill_diagonal(F2, 0.0)
    np.fill_diagonal(F2, -np.sum(F2, axis=1))
    F3 = np.zeros((3, 3))
    F3[:2, :2] = F2
    L_list.append(np.array([0.5, 0.5, 0.0]))
    F_list.append(F3.copy())
    F3[2, :] = cu3[2, :]
    L_list.append(np.array([0.5, 0.5, 0.0]))
    F_list.append(F3)
    return np.array(L_list, float), np.array(F_list, float)


def eval_coupled_linear_batch(idx, dc_dr, c_verts, T_tau, V_u, rhos, LAMS, FS, alpha=ALPHA):
    M = LAMS.shape[0]
    W = alpha / 4.0 + (1.0 - alpha) * LAMS
    diagF = FS[:, [0, 1, 2, 3], [0, 1, 2, 3]]
    c_vec = diagF - 0.5 * np.sum((FS * FS) / W[:, None, :], axis=2)
    quad_w = (2.0 / alpha) - 0.5 / W

    others = [j for j in range(4) if j != idx]
    E = np.zeros((3, 4))
    E[:, idx] = 1.0
    for m, j in enumerate(others):
        E[:, j] = -T_tau[:, m]
    fbar_e = np.einsum("bi,mij->mbj", E, FS)
    quad_e = np.sum(quad_w[:, None, :] * (fbar_e * fbar_e), axis=2)

    pen = np.zeros((M, 3))
    for r in range(3):
        ar = dc_dr[r]
        if ar != 0.0:
            H_rr = -2.0 * ar * (fbar_e @ DMU_DR[r]) - 2.0 * (ar * ar) * quad_e
            pen += 0.5 * np.maximum(H_rr, 0.0) * (rhos[r] * rhos[r])

    rem = 1.0 - c_verts
    P_all = np.zeros((3, 8, 4))
    P_all[:, :, idx] = c_verts[None, :]
    for m, j in enumerate(others):
        P_all[:, :, j] = T_tau[:, m:m+1] * rem[None, :]

    fbar_v = np.einsum("bui,mij->mbuj", P_all, FS)
    term1 = np.einsum("bui,mi->mbu", P_all, c_vec)
    term2 = np.einsum("mbuj,uj->mbu", fbar_v, V_u)
    term3 = np.einsum("mj,mbuj->mbu", quad_w, fbar_v * fbar_v)
    vals = term1 - term2 - term3 - pen[:, :, None]
    return np.min(vals, axis=(1, 2)), vals


def eval_coupled_box_batch(idx, T_tau, h0, h1, d20, d21, d30, d31, LAMS, FS, alpha=ALPHA):
    V_u = box_U_verts(h0, h1, d20, d21, d30, d31)
    rhos = (0.5 * (h1 - h0), 0.5 * (d21 - d20), 0.5 * (d31 - d30))
    if idx == 0:
        c_lo = 0.25 + K1 * (d20 + 0.5 * d30)
        c_hi = 0.25 + K1 * (d21 + 0.5 * d31)
        dc_dr = (0.0, K1, 0.5 * K1)
        c_lin = np.array([0.25 + K1 * (d2 + 0.5 * d3) for h in (h0, h1) for d2 in (d20, d21) for d3 in (d30, d31)])
    else:
        c_lo = 0.25 + K2 * (h0 + d20 + 0.5 * d30)
        c_hi = 0.25 + K2 * (h1 + d21 + 0.5 * d31)
        dc_dr = (K2, K2, 0.5 * K2)
        c_lin = np.array([0.25 + K2 * (h + d2 + 0.5 * d3) for h in (h0, h1) for d2 in (d20, d21) for d3 in (d30, d31)])
    c_sat = np.full(8, CMAX)
    if c_hi <= CMAX + 1e-14:
        return eval_coupled_linear_batch(idx, dc_dr, c_lin, T_tau, V_u, rhos, LAMS, FS, alpha)
    elif c_lo >= CMAX - 1e-14:
        return eval_coupled_linear_batch(idx, (0.0, 0.0, 0.0), c_sat, T_tau, V_u, rhos, LAMS, FS, alpha)
    else:
        if c_hi > 0.99:
            return np.full(LAMS.shape[0], -1e9), None
        v1, vals1 = eval_coupled_linear_batch(idx, dc_dr, c_lin, T_tau, V_u, rhos, LAMS, FS, alpha)
        v2, vals2 = eval_coupled_linear_batch(idx, (0.0, 0.0, 0.0), c_sat, T_tau, V_u, rhos, LAMS, FS, alpha)
        return np.minimum(v1, v2), np.minimum(vals1, vals2)


def in_giant_origin_slice(idx, c_lo, c_hi, T, h1, d21, d31):
    # Slightly conservative tolerance -1e-11 so float check NEVER passes a cell that fails exact Fraction check!
    if h1 + 2.0 * d21 + 3.0 * d31 > 0.36 - 1e-11:
        return False
    mq = max(
        abs(c_lo - 0.25), abs(c_hi - 0.25),
        float(np.max(np.abs((1.0 - c_lo) * T - 0.25))),
        float(np.max(np.abs((1.0 - c_hi) * T - 0.25))),
    )
    return mq <= 0.09 - 1e-11


def in_corner_slice(c_lo, T, h1, d21, d31):
    if h1 > 0.20 - 1e-11 or d21 > 0.05 - 1e-11 or d31 > 0.10 - 1e-11:
        return False
    rem_max = 1.0 - c_lo
    for m in range(3):
        oth = [r for r in range(3) if r != m]
        if (float(np.max(T[:, oth[0]])) * rem_max <= 0.05 - 1e-11
                and float(np.max(T[:, oth[1]])) * rem_max <= 0.05 - 1e-11):
            return True
    return False


def longest_edge_tri(T):
    best = (0, 1)
    blen = -1.0
    for i in range(3):
        for j in range(i + 1, 3):
            L = float(np.linalg.norm(T[i] - T[j]))
            if L > blen:
                blen = L
                best = (i, j)
    return best


def build_slice_subtree(idx, T, h0, h1, d20, d21, d30, d31, depth, stats):
    stats["max_d"] = max(stats["max_d"], depth)
    c_lo = c1_val(d20, d30) if idx == 0 else a_val(h0, d20, d30)
    c_hi = c1_val(d21, d31) if idx == 0 else a_val(h1, d21, d31)

    if in_giant_origin_slice(idx, c_lo, c_hi, T, h1, d21, d31):
        stats["center"] += 1
        return ["C"]
    if in_corner_slice(c_lo, T, h1, d21, d31):
        stats["corner"] += 1
        return ["K"]

    taum = np.mean(T, axis=0)
    hm, d2m, d3m = 0.5 * (h0 + h1), 0.5 * (d20 + d21), 0.5 * (d30 + d31)
    tau_a = taum.copy()
    ha, d2a, d3a = hm, d2m, d3m
    best_v = -1e9
    best_lam = None
    best_f = None
    best_vals = None
    hs = (h0, h1); d2s = (d20, d21); d3s = (d30, d31)

    for attempt in range(3):
        ca = c1_val(d2a, d3a) if idx == 0 else a_val(ha, d2a, d3a)
        pa = [(1.0 - ca) * tau_a[0], (1.0 - ca) * tau_a[1], (1.0 - ca) * tau_a[2]]
        pa.insert(idx, ca)
        pa = np.array(pa, float)
        ua = np.array([ha + d2a + d3a, d2a + d3a, d3a, 0.0])
        LAMS, FS = build_opt_candidates_4(pa, ua)
        lbs, vals = eval_coupled_box_batch(idx, T, h0, h1, d20, d21, d30, d31, LAMS, FS)
        m = int(np.argmax(lbs))
        v = float(lbs[m])
        if v > best_v:
            best_v = v
            best_lam = LAMS[m]
            best_f = FS[m]
            best_vals = vals[m] if vals is not None else None
        if best_v >= B4 + MARGIN:
            # Verify exact rounded integer dual ALSO passes >= B4 + MARGIN!
            li, foff, lq, fq = round_dual_to_ints(best_lam, best_f)
            vq = float(eval_coupled_box_batch(idx, T, h0, h1, d20, d21, d30, d31, lq[None, :], fq[None, :, :])[0][0])
            if vq >= B4 + MARGIN:
                stats["dual"] += 1
                return ["D", li, foff]
        if best_vals is None:
            break
        V4 = best_vals.reshape(3, 2, 2, 2)
        wb, wih, wid2, wid3 = np.unravel_index(int(np.argmin(V4)), V4.shape)
        w = 0.35 if attempt == 0 else 0.25
        tau_a = (1.0 - w) * tau_a + w * T[wb]
        ha = (1.0 - w) * ha + w * hs[wih]
        d2a = (1.0 - w) * d2a + w * d2s[wid2]
        d3a = (1.0 - w) * d3a + w * d3s[wid3]

    if depth >= 30:
        raise RuntimeError(f"Slice {idx} hit max depth 30 at sl={best_v-B4:+.7f} h=[{h0},{h1}] d2=[{d20},{d21}] d3=[{d30},{d31}]")

    # Fair 3D-vs-3D sensitivity split (ZERO stalling on saturation planes!)
    lam_b = best_lam[None, :]
    f_b = best_f[None, :, :]
    Tmid = np.array([taum, taum, taum])
    vmid = float(eval_coupled_box_batch(idx, Tmid, hm, hm, d2m, d2m, d3m, d3m, lam_b, f_b)[0][0])
    vT = float(eval_coupled_box_batch(idx, T, hm, hm, d2m, d2m, d3m, d3m, lam_b, f_b)[0][0])
    vU = float(eval_coupled_box_batch(idx, Tmid, h0, h1, d20, d21, d30, d31, lam_b, f_b)[0][0])
    t_diam = max(float(np.linalg.norm(T[a] - T[b])) for a in range(3) for b in range(a + 1, 3))
    u_diam = max(h1 - h0, d21 - d20, d31 - d30)
    drop_T = max(vmid - vT, 0.0) + 1e-4 * t_diam
    drop_U = max(vmid - vU, 0.0) + 1e-4 * u_diam
    if drop_T > drop_U and t_diam > 1e-5:
        ch = "T"
    else:
        vh = float(eval_coupled_box_batch(idx, Tmid, h0, h1, d2m, d2m, d3m, d3m, lam_b, f_b)[0][0])
        vd2 = float(eval_coupled_box_batch(idx, Tmid, hm, hm, d20, d21, d3m, d3m, lam_b, f_b)[0][0])
        vd3 = float(eval_coupled_box_batch(idx, Tmid, hm, hm, d2m, d2m, d30, d31, lam_b, f_b)[0][0])
        sc = {
            "h": max(vmid - vh, 0.0) + 1e-4 * (h1 - h0),
            "d2": max(vmid - vd2, 0.0) + 1e-4 * (d21 - d20),
            "d3": max(vmid - vd3, 0.0) + 1e-4 * (d31 - d30),
        }
        c_lin_lo = (0.25 + K1 * (d20 + 0.5 * d30)) if idx == 0 else (0.25 + K2 * (h0 + d20 + 0.5 * d30))
        c_lin_hi = (0.25 + K1 * (d21 + 0.5 * d31)) if idx == 0 else (0.25 + K2 * (h1 + d21 + 0.5 * d31))
        if c_lin_lo < CMAX - 1e-12 and c_lin_hi > CMAX + 1e-12:
            strad_pen = 0.1 * (c_lin_hi - c_lin_lo)
            if idx == 0:
                ax_s = "d2" if (d21 - d20) >= 0.5 * (d31 - d30) else "d3"
            else:
                ax_s = max([("h", h1 - h0), ("d2", d21 - d20), ("d3", 0.5 * (d31 - d30))], key=lambda x: x[1])[0]
            sc[ax_s] += strad_pen
        ch = max(sc.items(), key=lambda x: x[1])[0]

    if ch == "T":
        ei, ej = longest_edge_tri(T)
        mid = 0.5 * (T[ei] + T[ej])
        T1 = T.copy(); T1[ej] = mid
        T2 = T.copy(); T2[ei] = mid
        L = build_slice_subtree(idx, T1, h0, h1, d20, d21, d30, d31, depth + 1, stats)
        R = build_slice_subtree(idx, T2, h0, h1, d20, d21, d30, d31, depth + 1, stats)
        return ["S", ["T", ei, ej], L, R]
    elif ch == "h":
        L = build_slice_subtree(idx, T, h0, hm, d20, d21, d30, d31, depth + 1, stats)
        R = build_slice_subtree(idx, T, hm, h1, d20, d21, d30, d31, depth + 1, stats)
        return ["S", "h", L, R]
    elif ch == "d2":
        L = build_slice_subtree(idx, T, h0, h1, d20, d2m, d30, d31, depth + 1, stats)
        R = build_slice_subtree(idx, T, h0, h1, d2m, d21, d30, d31, depth + 1, stats)
        return ["S", "d2", L, R]
    else:
        L = build_slice_subtree(idx, T, h0, h1, d20, d21, d30, d3m, depth + 1, stats)
        R = build_slice_subtree(idx, T, h0, h1, d20, d21, d3m, d31, depth + 1, stats)
        return ["S", "d3", L, R]


def worker_slice(idx):
    t0 = time.time()
    # Exact rational cuts (stored as [num, den] in JSON too!)
    h_cuts_q = [(0, 1), (2, 25), (1, 5), (2, 5), (6, 5)]
    d2_cuts_q = [(0, 1), (1, 20), (1, 10), (1, 4), (1, 2), (1, 1)]
    d3_cuts_q = [(0, 1), (1, 50), (1, 10), (1, 2), (1, 1), (5, 2)]
    stats = {"dual": 0, "center": 0, "corner": 0, "max_d": 0}
    blocks = []
    T0 = np.eye(3)
    for ih in range(len(h_cuts_q) - 1):
        h0 = h_cuts_q[ih][0] / h_cuts_q[ih][1]; h1 = h_cuts_q[ih + 1][0] / h_cuts_q[ih + 1][1]
        for id2 in range(len(d2_cuts_q) - 1):
            d20 = d2_cuts_q[id2][0] / d2_cuts_q[id2][1]; d21 = d2_cuts_q[id2 + 1][0] / d2_cuts_q[id2 + 1][1]
            for id3 in range(len(d3_cuts_q) - 1):
                d30 = d3_cuts_q[id3][0] / d3_cuts_q[id3][1]; d31 = d3_cuts_q[id3 + 1][0] / d3_cuts_q[id3 + 1][1]
                tree = build_slice_subtree(idx, T0, h0, h1, d20, d21, d30, d31, 0, stats)
                blocks.append((ih, id2, id3, tree))
    dt = time.time() - t0
    print(f"  [DONE] Slice {idx}: dual={stats['dual']}, center={stats['center']}, corner={stats['corner']}, max_d={stats['max_d']} ({dt:.1f}s)", flush=True)
    return ("slice", idx, {"h_cuts": h_cuts_q, "d2_cuts": d2_cuts_q, "d3_cuts": d3_cuts_q, "blocks": blocks, "stats": stats})


# ---- COUPLED 3-REGIME INTERIOR WORKER (ZERO ILLEGAL VERTICES, ZERO O(du) BLOAT!) ----
def _mk_v(b0, b1, b2):
    return np.array([b0, b1, b2], dtype=float)

INT_V1 = _mk_v([1, 0, 0, 0], [0, 0, 0, 0], [-3, 1, 1, 1])
INT_V2 = _mk_v([0, 1, 0, 0], [1, -1, 0, 0], [0, -2, 1, 1])
INT_V3 = _mk_v([0, 0, 1, 0], [1, 0, -1, 0], [0, 1, -2, 1])
INT_V4 = _mk_v([0, 0, 0, 1], [1, 0, 0, -1], [0, 1, 1, -2])

INT_U2 = _mk_v([0, 1, 0, 0], [0, 0, 0, 0], [0, -2, 1, 1])
INT_U3 = _mk_v([0, 0, 1, 0], [0, 0, 0, 0], [0, 1, -2, 1])
INT_U4 = _mk_v([0, 0, 0, 1], [0, 0, 0, 0], [0, 1, 1, -2])

INT_Q2 = _mk_v([1, 0, 0, 0], [0, 0, 0, 0], [-2, 0, 1, 1])
INT_Q3 = _mk_v([1, 0, 0, 0], [0, 0, 0, 0], [-2, 1, 0, 1])
INT_Q4 = _mk_v([1, 0, 0, 0], [0, 0, 0, 0], [-2, 1, 1, 0])

INT_Z1 = _mk_v([0, 0, 1, 0], [1, 0, -1, 0], [0, 1, -1, 0])
INT_Z2 = _mk_v([0, 1, 0, 0], [1, -1, 0, 0], [0, -1, 1, 0])
INT_Z3 = _mk_v([0, 0, 0, 1], [1, 0, 0, -1], [0, 0, 1, -1])
INT_Z4 = _mk_v([0, 0, 1, 0], [1, 0, -1, 0], [0, 0, -1, 1])
INT_Z5 = _mk_v([0, 1, 0, 0], [1, -1, 0, 0], [0, -1, 0, 1])
INT_Z6 = _mk_v([0, 0, 0, 1], [1, 0, 0, -1], [0, 1, 0, -1])

PIECE_R1 = np.array([INT_V1, INT_V2, INT_V3, INT_V4])
PIECE_R2 = np.array([INT_U2, INT_U3, INT_U4, INT_V2, INT_V3, INT_V4])
PIECES_R3 = [
    np.array([INT_U2, INT_U3, INT_U4, INT_Q2, INT_Q3, INT_Q4]),
    np.array([INT_Q4, INT_Q4, INT_Q2, INT_Z1, INT_Z2, INT_Z3]),
    np.array([INT_Q4, INT_Q2, INT_Q2, INT_Z1, INT_Z3, INT_Z4]),
    np.array([INT_Q4, INT_Q2, INT_Q3, INT_Z1, INT_Z4, INT_Z5]),
    np.array([INT_Q4, INT_Q3, INT_Q3, INT_Z1, INT_Z5, INT_Z6]),
]


def eval_coupled_verts_mode(B_verts, c1_mode, a_mode, h0, h1, d20, d21, d30, d31, LAMS, FS):
    M = LAMS.shape[0]
    nv = B_verts.shape[0]
    W = ALPHA / 4.0 + (1.0 - ALPHA) * LAMS
    diagF = FS[:, [0, 1, 2, 3], [0, 1, 2, 3]]
    c_vec = diagF - 0.5 * np.sum((FS * FS) / W[:, None, :], axis=2)
    quad_w = (2.0 / ALPHA) - 0.5 / W
    V_u = box_U_verts(h0, h1, d20, d21, d30, d31)
    rhos = (0.5 * (h1 - h0), 0.5 * (d21 - d20), 0.5 * (d31 - d30))
    dc1 = (0.0, K1, 0.5 * K1) if c1_mode == "lin" else (0.0, 0.0, 0.0)
    da = (K2, K2, 0.5 * K2) if a_mode == "lin" else (0.0, 0.0, 0.0)
    c1_v = np.array([0.25 + K1 * (d2 + 0.5 * d3) if c1_mode == "lin" else CMAX
                     for h in (h0, h1) for d2 in (d20, d21) for d3 in (d30, d31)])
    a_v = np.array([0.25 + K2 * (h + d2 + 0.5 * d3) if a_mode == "lin" else CMAX
                    for h in (h0, h1) for d2 in (d20, d21) for d3 in (d30, d31)])
    P_all = (B_verts[:, 0:1, :]
             + B_verts[:, 1:2, :] * c1_v[None, :, None]
             + B_verts[:, 2:3, :] * a_v[None, :, None])
    pen = np.zeros((M, nv))
    for r in range(3):
        if dc1[r] != 0.0 or da[r] != 0.0:
            E_r = B_verts[:, 1, :] * dc1[r] + B_verts[:, 2, :] * da[r]
            fbar_e = np.einsum("bi,mij->mbj", E_r, FS)
            quad_e = np.sum(quad_w[:, None, :] * (fbar_e * fbar_e), axis=2)
            H_rr = -2.0 * (fbar_e @ DMU_DR[r]) - 2.0 * quad_e
            pen += 0.5 * np.maximum(H_rr, 0.0) * (rhos[r] * rhos[r])
    fbar_v = np.einsum("bui,mij->mbuj", P_all, FS)
    term1 = np.einsum("bui,mi->mbu", P_all, c_vec)
    term2 = np.einsum("mbuj,uj->mbu", fbar_v, V_u)
    term3 = np.einsum("mj,mbuj->mbu", quad_w, fbar_v * fbar_v)
    vals = term1 - term2 - term3 - pen[:, :, None]
    return np.min(vals, axis=(1, 2)), vals


def eval_coupled_piece(B_verts, h0, h1, d20, d21, d30, d31, LAMS, FS):
    c1_lo = 0.25 + K1 * (d20 + 0.5 * d30); c1_hi = 0.25 + K1 * (d21 + 0.5 * d31)
    a_lo = 0.25 + K2 * (h0 + d20 + 0.5 * d30); a_hi = 0.25 + K2 * (h1 + d21 + 0.5 * d31)
    c1_modes = ["lin"] if c1_hi <= CMAX + 1e-14 else (["sat"] if c1_lo >= CMAX - 1e-14 else ["lin", "sat"])
    a_modes = ["lin"] if a_hi <= CMAX + 1e-14 else (["sat"] if a_lo >= CMAX - 1e-14 else ["lin", "sat"])
    modes = [(cm, am) for cm in c1_modes for am in a_modes if not (cm == "sat" and am == "lin")]
    best_lb = None; best_vals = None
    for cm, am in modes:
        lb, vals = eval_coupled_verts_mode(B_verts, cm, am, h0, h1, d20, d21, d30, d31, LAMS, FS)
        if best_lb is None:
            best_lb, best_vals = lb, vals
        else:
            best_lb = np.minimum(best_lb, lb)
            best_vals = np.minimum(best_vals, vals)
    return best_lb, best_vals


def eval_piece_pts(B_verts, h, d2, d3):
    c1 = c1_val(d2, d3); a = a_val(h, d2, d3)
    return B_verts[:, 0, :] + B_verts[:, 1, :] * c1 + B_verts[:, 2, :] * a


def build_interior_piece_tree(regime, pt, Bv, h0, h1, d20, d21, d30, d31, depth, stats):
    al = a_val(h0, d20, d30); ah = a_val(h1, d21, d31)
    c1l = c1_val(d20, d30); c1h = c1_val(d21, d31)
    # Conservative out-of-regime pruning (strict margin 1e-11 for exact Fraction verifier!)
    if regime == 1 and al > 1.0 / 3.0 + 1e-11:
        stats["empty"] += 1
        return ["E"]
    if regime == 2 and (ah < 1.0 / 3.0 - 1e-11 or c1l + 2.0 * al > 1.0 + 1e-11):
        stats["empty"] += 1
        return ["E"]
    if regime == 3 and c1h + 2.0 * ah < 1.0 - 1e-11:
        stats["empty"] += 1
        return ["E"]

    stats["max_d"] = max(stats["max_d"], depth)
    if h1 + 2.0 * d21 + 3.0 * d31 <= 0.36 - 1e-11:
        ok_c = True
        for c1v in (c1l, c1h):
            for av in (al, ah):
                Pv = Bv[:, 0, :] + Bv[:, 1, :] * c1v + Bv[:, 2, :] * av
                if float(np.max(np.abs(Pv - 0.25))) > 0.09 - 1e-11:
                    ok_c = False; break
            if not ok_c:
                break
        if ok_c:
            stats["center"] += 1
            return ["C"]

    hm, d2m, d3m = 0.5 * (h0 + h1), 0.5 * (d20 + d21), 0.5 * (d30 + d31)
    Pm = eval_piece_pts(Bv, hm, d2m, d3m)
    pa = np.clip(np.mean(Pm, axis=0), 0.0, 1.0)
    pa /= max(float(np.sum(pa)), 1e-12)
    ha, d2a, d3a = hm, d2m, d3m
    hs, d2s, d3s = (h0, h1), (d20, d21), (d30, d31)
    u_lo = np.array([h0 + d20 + d30, d20 + d30, d30, 0.0])
    best_v = -1e9; best_lam = None; best_f = None; best_vals = None
    for attempt in range(3):
        ua = np.array([ha + d2a + d3a, d2a + d3a, d3a, 0.0])
        LAMS, FS = build_opt_candidates_4(pa, ua, mu_lo=u_lo)
        lbs, vals = eval_coupled_piece(Bv, h0, h1, d20, d21, d30, d31, LAMS, FS)
        m = int(np.argmax(lbs)); v = float(lbs[m])
        if v > best_v:
            best_v = v; best_lam = LAMS[m]; best_f = FS[m]; best_vals = vals[m]
        if best_v >= B4 + MARGIN:
            li, foff, lq, fq = round_dual_to_ints(best_lam, best_f)
            vq = float(eval_coupled_piece(Bv, h0, h1, d20, d21, d30, d31, lq[None, :], fq[None, :, :])[0][0])
            if vq >= B4 + MARGIN:
                stats["dual"] += 1
                return ["D", li, foff]
        V4 = best_vals.reshape(Bv.shape[0], 2, 2, 2)
        wb, wih, wid2, wid3 = np.unravel_index(int(np.argmin(V4)), V4.shape)
        w = 0.35 if attempt == 0 else 0.25
        pw = eval_piece_pts(Bv, hs[wih], d2s[wid2], d3s[wid3])[wb]
        pw = np.clip(pw, 0.0, 1.0)
        if float(np.sum(pw)) > 1e-12:
            pw /= float(np.sum(pw))
            pa = (1.0 - w) * pa + w * pw
        ha = (1.0 - w) * ha + w * hs[wih]
        d2a = (1.0 - w) * d2a + w * d2s[wid2]
        d3a = (1.0 - w) * d3a + w * d3s[wid3]

    if depth >= 30:
        raise RuntimeError(f"Interior r={regime} pt={pt} hit depth 30 at sl={best_v-B4:+.7f} h=[{h0},{h1}] d2=[{d20},{d21}] d3=[{d30},{d31}]")

    lam_b = best_lam[None, :]; f_b = best_f[None, :, :]
    Bmid = np.mean(Bv, axis=0, keepdims=True)
    vmid = float(eval_coupled_piece(Bmid, hm, hm, d2m, d2m, d3m, d3m, lam_b, f_b)[0][0])
    vP = float(eval_coupled_piece(Bv, hm, hm, d2m, d2m, d3m, d3m, lam_b, f_b)[0][0])
    vU = float(eval_coupled_piece(Bmid, h0, h1, d20, d21, d30, d31, lam_b, f_b)[0][0])
    p_diam = max(float(np.linalg.norm(Pm[i] - Pm[j])) for i in range(len(Pm)) for j in range(i + 1, len(Pm)))
    u_diam = max(h1 - h0, d21 - d20, d31 - d30)
    drop_P = max(vmid - vP, 0.0) + 1e-4 * p_diam
    drop_U = max(vmid - vU, 0.0) + 1e-4 * u_diam
    reg_viol = 0.0
    if regime == 1:
        reg_viol = max(0.0, ah - 1.0 / 3.0)
    elif regime == 2:
        reg_viol = max(0.0, 1.0 / 3.0 - al, c1h + 2.0 * ah - 1.0)
    else:
        reg_viol = max(0.0, 1.0 - (c1l + 2.0 * al))
    if reg_viol > 0.015:
        ch = max([("h", h1 - h0), ("d2", d21 - d20), ("d3", 0.5 * (d31 - d30))], key=lambda x: x[1])[0]
    elif drop_P > drop_U and p_diam > 1e-5:
        ch = "P"
    else:
        vh = float(eval_coupled_piece(Bmid, h0, h1, d2m, d2m, d3m, d3m, lam_b, f_b)[0][0])
        vd2 = float(eval_coupled_piece(Bmid, hm, hm, d20, d21, d3m, d3m, lam_b, f_b)[0][0])
        vd3 = float(eval_coupled_piece(Bmid, hm, hm, d2m, d2m, d30, d31, lam_b, f_b)[0][0])
        sc = {
            "h": max(vmid - vh, 0.0) + 1e-4 * (h1 - h0),
            "d2": max(vmid - vd2, 0.0) + 1e-4 * (d21 - d20),
            "d3": max(vmid - vd3, 0.0) + 1e-4 * (d31 - d30),
        }
        if reg_viol > 0.0:
            ax_r = max([("h", h1 - h0), ("d2", d21 - d20), ("d3", 0.5 * (d31 - d30))], key=lambda x: x[1])[0]
            sc[ax_r] += 0.1 * reg_viol
        a_ll = 0.25 + K2 * (h0 + d20 + 0.5 * d30); a_hh = 0.25 + K2 * (h1 + d21 + 0.5 * d31)
        if a_ll < CMAX - 1e-12 and a_hh > CMAX + 1e-12:
            ax_s = max([("h", h1 - h0), ("d2", d21 - d20), ("d3", 0.5 * (d31 - d30))], key=lambda x: x[1])[0]
            sc[ax_s] += 0.1 * (a_hh - a_ll)
        c1_ll = 0.25 + K1 * (d20 + 0.5 * d30); c1_hh = 0.25 + K1 * (d21 + 0.5 * d31)
        if c1_ll < CMAX - 1e-12 and c1_hh > CMAX + 1e-12:
            ax_s = "d2" if (d21 - d20) >= 0.5 * (d31 - d30) else "d3"
            sc[ax_s] += 0.1 * (c1_hh - c1_ll)
        ch = max(sc.items(), key=lambda x: x[1])[0]

    if ch == "P":
        if pt == "tet":
            bi, bj, bl = 0, 1, -1.0
            for i in range(4):
                for j in range(i + 1, 4):
                    L = float(np.linalg.norm(Pm[i] - Pm[j]))
                    if L > bl:
                        bl, bi, bj = L, i, j
            mid = 0.5 * (Bv[bi] + Bv[bj])
            B1 = Bv.copy(); B1[bj] = mid
            B2 = Bv.copy(); B2[bi] = mid
            return ["S", ["TET", bi, bj],
                    build_interior_piece_tree(regime, pt, B1, h0, h1, d20, d21, d30, d31, depth + 1, stats),
                    build_interior_piece_tree(regime, pt, B2, h0, h1, d20, d21, d30, d31, depth + 1, stats)]
        else:
            h_len = max(float(np.linalg.norm(Pm[i + 3] - Pm[i])) for i in range(3))
            bi, bj, tl = 0, 1, -1.0
            for i in range(3):
                for j in range(i + 1, 3):
                    L = max(float(np.linalg.norm(Pm[i] - Pm[j])), float(np.linalg.norm(Pm[i + 3] - Pm[j + 3])))
                    if L > tl:
                        tl, bi, bj = L, i, j
            if h_len >= tl:
                M0 = 0.5 * (Bv[0] + Bv[3]); M1 = 0.5 * (Bv[1] + Bv[4]); M2 = 0.5 * (Bv[2] + Bv[5])
                B1 = np.array([Bv[0], Bv[1], Bv[2], M0, M1, M2])
                B2 = np.array([M0, M1, M2, Bv[3], Bv[4], Bv[5]])
                return ["S", ["PT"],
                        build_interior_piece_tree(regime, pt, B1, h0, h1, d20, d21, d30, d31, depth + 1, stats),
                        build_interior_piece_tree(regime, pt, B2, h0, h1, d20, d21, d30, d31, depth + 1, stats)]
            else:
                mb = 0.5 * (Bv[bi] + Bv[bj]); mt = 0.5 * (Bv[bi + 3] + Bv[bj + 3])
                B1 = Bv.copy(); B1[bj] = mb; B1[bj + 3] = mt
                B2 = Bv.copy(); B2[bi] = mb; B2[bi + 3] = mt
                return ["S", ["PE", bi, bj],
                        build_interior_piece_tree(regime, pt, B1, h0, h1, d20, d21, d30, d31, depth + 1, stats),
                        build_interior_piece_tree(regime, pt, B2, h0, h1, d20, d21, d30, d31, depth + 1, stats)]
    elif ch == "h":
        return ["S", "h",
                build_interior_piece_tree(regime, pt, Bv, h0, hm, d20, d21, d30, d31, depth + 1, stats),
                build_interior_piece_tree(regime, pt, Bv, hm, h1, d20, d21, d30, d31, depth + 1, stats)]
    elif ch == "d2":
        return ["S", "d2",
                build_interior_piece_tree(regime, pt, Bv, h0, h1, d20, d2m, d30, d31, depth + 1, stats),
                build_interior_piece_tree(regime, pt, Bv, h0, h1, d2m, d21, d30, d31, depth + 1, stats)]
    else:
        return ["S", "d3",
                build_interior_piece_tree(regime, pt, Bv, h0, h1, d20, d21, d30, d3m, depth + 1, stats),
                build_interior_piece_tree(regime, pt, Bv, h0, h1, d20, d21, d3m, d31, depth + 1, stats)]


INT_H_CUTS_Q = [(0, 1), (1, 50), (2, 25), (1, 5), (2, 5), (6, 5)]
INT_D2_CUTS_Q = [(0, 1), (1, 50), (2, 25), (1, 5), (19, 44), (1, 1)]
INT_D3_CUTS_Q = [(0, 1), (1, 50), (2, 25), (1, 4), (1, 2), (19, 26), (19, 22), (5, 2)]


def worker_interior_layer(ih):
    t0 = time.time()
    h0 = INT_H_CUTS_Q[ih][0] / INT_H_CUTS_Q[ih][1]
    h1 = INT_H_CUTS_Q[ih + 1][0] / INT_H_CUTS_Q[ih + 1][1]
    stats = {"dual": 0, "center": 0, "empty": 0, "max_d": 0}
    blocks = []
    for id2 in range(len(INT_D2_CUTS_Q) - 1):
        d20 = INT_D2_CUTS_Q[id2][0] / INT_D2_CUTS_Q[id2][1]
        d21 = INT_D2_CUTS_Q[id2 + 1][0] / INT_D2_CUTS_Q[id2 + 1][1]
        for id3 in range(len(INT_D3_CUTS_Q) - 1):
            d30 = INT_D3_CUTS_Q[id3][0] / INT_D3_CUTS_Q[id3][1]
            d31 = INT_D3_CUTS_Q[id3 + 1][0] / INT_D3_CUTS_Q[id3 + 1][1]
            al = a_val(h0, d20, d30); ah = a_val(h1, d21, d31)
            c1l = c1_val(d20, d30); c1h = c1_val(d21, d31)
            if h1 + 2.0 * d21 + 3.0 * d31 <= 0.36 - 1e-11 and ah <= 0.28 - 1e-11:
                stats["center"] += 1
                blocks.append((ih, id2, id3, ["C"]))
                continue
            r1 = build_interior_piece_tree(1, "tet", PIECE_R1, h0, h1, d20, d21, d30, d31, 0, stats) if al <= 1.0 / 3.0 + 1e-11 else None
            r2 = build_interior_piece_tree(2, "prism", PIECE_R2, h0, h1, d20, d21, d30, d31, 0, stats) if (ah >= 1.0 / 3.0 - 1e-11 and c1l + 2.0 * al <= 1.0 + 1e-11) else None
            r3 = [build_interior_piece_tree(3, "prism", Bp, h0, h1, d20, d21, d30, d31, 0, stats) for Bp in PIECES_R3] if c1h + 2.0 * ah >= 1.0 - 1e-11 else None
            blocks.append((ih, id2, id3, ["R", r1, r2, r3]))
    dt = time.time() - t0
    print(f"  [DONE] Interior layer {ih}: dual={stats['dual']}, center={stats['center']}, empty={stats['empty']}, max_d={stats['max_d']} ({dt:.1f}s)", flush=True)
    return ("interior_layer", ih, {"blocks": blocks, "stats": stats})


# ---- TAIL B2 WORKER (h in [0, 6/5], d2 in [0, 1], d3 >= 5/2, p4 in [0, 1/5]) ----
C4_LB = 1617.0 / 3200.0


def eval_b2_persp_batch(Vp4, Vu3, LAMS3, FS3):
    W = ALPHA / 4.0 + (1.0 - ALPHA) * LAMS3
    diagF = FS3[:, [0, 1, 2], [0, 1, 2]]
    c_vec = diagF - 0.5 * np.sum((FS3 * FS3) / W[:, None, :], axis=2)
    quad_w = (2.0 / ALPHA) - 0.5 / W
    P3 = Vp4[:, :3]
    p4 = Vp4[:, 3]
    Psum = 1.0 - p4
    fbar = np.einsum("vi,mij->mvj", P3, FS3)
    t1 = C4_LB * p4[None, :] + np.einsum("vi,mi->mv", P3, c_vec)
    t3 = np.einsum("mj,mvj->mv", quad_w, fbar * fbar) / Psum[None, :]
    base_v = t1 - t3
    vals = base_v[:, :, None] - np.einsum("mvj,uj->mvu", fbar, Vu3)
    return np.min(vals, axis=(1, 2))


def build_b2_tri(Vp, h0, h1, d0, d1, depth, stats):
    stats["max_d"] = max(stats["max_d"], depth)
    Vu = np.array([[h0 + d0, d0, 0.0], [h0 + d1, d1, 0.0], [h1 + d0, d0, 0.0], [h1 + d1, d1, 0.0]])
    pmid = np.mean(Vp, axis=0)
    qm = pmid[:3] / np.sum(pmid[:3])
    umid = np.mean(Vu, axis=0)
    LAMS, FS = build_opt_candidates_3(qm, umid)
    lbs = eval_b2_persp_batch(Vp, Vu, LAMS, FS)
    m = int(np.argmax(lbs))
    if float(lbs[m]) >= B4 + MARGIN:
        li, foff, lq, fq = round_dual_to_ints(LAMS[m], FS[m])
        vq = float(eval_b2_persp_batch(Vp, Vu, lq[None, :], fq[None, :, :])[0])
        if vq >= B4 + MARGIN:
            stats["dual"] += 1
            return ["D", li, foff]
    p_diam = max(float(np.linalg.norm(Vp[a] - Vp[b])) for a in range(3) for b in range(a + 1, 3))
    dh = h1 - h0; dd = d1 - d0
    if dh >= max(dd, 1.5 * p_diam):
        hm = 0.5 * (h0 + h1)
        return ["S", "h", build_b2_tri(Vp, h0, hm, d0, d1, depth + 1, stats),
                build_b2_tri(Vp, hm, h1, d0, d1, depth + 1, stats)]
    elif dd >= 1.5 * p_diam:
        dm = 0.5 * (d0 + d1)
        return ["S", "d2", build_b2_tri(Vp, h0, h1, d0, dm, depth + 1, stats),
                build_b2_tri(Vp, h0, h1, dm, d1, depth + 1, stats)]
    else:
        ei, ej = longest_edge_tri(Vp)
        mid = 0.5 * (Vp[ei] + Vp[ej])
        V1 = Vp.copy(); V1[ej] = mid
        V2 = Vp.copy(); V2[ei] = mid
        return ["S", ["P", ei, ej], build_b2_tri(V1, h0, h1, d0, d1, depth + 1, stats),
                build_b2_tri(V2, h0, h1, d0, d1, depth + 1, stats)]


def clip_b2_int_f(x0, x1, y0, y1, z0, z1):
    lo_s, hi_s = 0.8, 1.0
    xs, ys, zs = (x0, x1), (y0, y1), (z0, z1)
    verts = []
    for x in xs:
        for y in ys:
            for z in zs:
                s = x + y + z
                if lo_s - 1e-12 <= s <= hi_s + 1e-12:
                    verts.append([x, y, z, max(0.0, 1.0 - s)])
    for target in (lo_s, hi_s):
        for y in ys:
            for z in zs:
                x = target - y - z
                if x0 - 1e-12 <= x <= x1 + 1e-12:
                    verts.append([min(max(x, x0), x1), y, z, max(0.0, 1.0 - target)])
        for x in xs:
            for z in zs:
                y = target - x - z
                if y0 - 1e-12 <= y <= y1 + 1e-12:
                    verts.append([x, min(max(y, y0), y1), z, max(0.0, 1.0 - target)])
        for x in xs:
            for y in ys:
                z = target - x - y
                if z0 - 1e-12 <= z <= z1 + 1e-12:
                    verts.append([x, y, min(max(z, z0), z1), max(0.0, 1.0 - target)])
    if not verts:
        return None
    return np.unique(np.round(np.array(verts, float), 12), axis=0)


def build_b2_int(x0, x1, y0, y1, z0, z1, h0, h1, d0, d1, depth, stats):
    Vp = clip_b2_int_f(x0, x1, y0, y1, z0, z1)
    if Vp is None:
        if x0 + y0 + z0 > 1.0 + 1e-11 or x1 + y1 + z1 < 0.8 - 1e-11:
            stats["empty"] += 1
            return ["E"]
        Vp = np.array([[x0, y0, z0, max(0.0, 1.0 - x0 - y0 - z0)]])
    stats["max_d"] = max(stats["max_d"], depth)
    Vu = np.array([[h0 + d0, d0, 0.0], [h0 + d1, d1, 0.0], [h1 + d0, d0, 0.0], [h1 + d1, d1, 0.0]])
    pmid = np.mean(Vp, axis=0)
    qm = pmid[:3] / np.sum(pmid[:3])
    umid = np.mean(Vu, axis=0)
    LAMS, FS = build_opt_candidates_3(qm, umid)
    lbs = eval_b2_persp_batch(Vp, Vu, LAMS, FS)
    m = int(np.argmax(lbs))
    if float(lbs[m]) >= B4 + MARGIN:
        li, foff, lq, fq = round_dual_to_ints(LAMS[m], FS[m])
        vq = float(eval_b2_persp_batch(Vp, Vu, lq[None, :], fq[None, :, :])[0])
        if vq >= B4 + MARGIN:
            stats["dual"] += 1
            return ["D", li, foff]
    dims = [("x", x1 - x0), ("y", y1 - y0), ("z", z1 - z0), ("h", h1 - h0), ("d2", d1 - d0)]
    ch = max(dims, key=lambda t: t[1])[0]
    if ch == "x":
        m = 0.5 * (x0 + x1)
        return ["S", "x", build_b2_int(x0, m, y0, y1, z0, z1, h0, h1, d0, d1, depth + 1, stats),
                build_b2_int(m, x1, y0, y1, z0, z1, h0, h1, d0, d1, depth + 1, stats)]
    elif ch == "y":
        m = 0.5 * (y0 + y1)
        return ["S", "y", build_b2_int(x0, x1, y0, m, z0, z1, h0, h1, d0, d1, depth + 1, stats),
                build_b2_int(x0, x1, m, y1, z0, z1, h0, h1, d0, d1, depth + 1, stats)]
    elif ch == "z":
        m = 0.5 * (z0 + z1)
        return ["S", "z", build_b2_int(x0, x1, y0, y1, z0, m, h0, h1, d0, d1, depth + 1, stats),
                build_b2_int(x0, x1, y0, y1, m, z1, h0, h1, d0, d1, depth + 1, stats)]
    elif ch == "h":
        m = 0.5 * (h0 + h1)
        return ["S", "h", build_b2_int(x0, x1, y0, y1, z0, z1, h0, m, d0, d1, depth + 1, stats),
                build_b2_int(x0, x1, y0, y1, z0, z1, m, h1, d0, d1, depth + 1, stats)]
    else:
        m = 0.5 * (d0 + d1)
        return ["S", "d2", build_b2_int(x0, x1, y0, y1, z0, z1, h0, h1, d0, m, depth + 1, stats),
                build_b2_int(x0, x1, y0, y1, z0, z1, h0, h1, m, d1, depth + 1, stats)]


def worker_tail_b2(_):
    t0 = time.time()
    stats = {"dual": 0, "empty": 0, "max_d": 0}
    c = CMAX
    tris = []
    for idx in range(3):
        oth = [j for j in range(3) if j != idx]
        def mk(p3v, pav):
            v = [0.0, 0.0, 0.0, p3v]
            v[idx] = c; v[oth[0]] = pav; v[oth[1]] = 1.0 - c - p3v - pav
            return v
        A = mk(0.0, 0.0); B = mk(0.0, 1.0 - c); C = mk(0.2, 0.0); D = mk(0.2, 0.8 - c)
        t_a = build_b2_tri(np.array([A, B, D]), 0.0, 1.2, 0.0, 1.0, 0, stats)
        t_b = build_b2_tri(np.array([A, C, D]), 0.0, 1.2, 0.0, 1.0, 0, stats)
        tris.append((idx, "a", t_a))
        tris.append((idx, "b", t_b))
    int_tree = build_b2_int(0.0, c, 0.0, c, 0.0, c, 0.0, 1.2, 0.0, 1.0, 0, stats)
    dt = time.time() - t0
    print(f"  [DONE] Tail B2: dual={stats['dual']}, empty={stats['empty']}, max_d={stats['max_d']} ({dt:.1f}s)", flush=True)
    return ("tail_b2", 0, {"tris": tris, "interior": int_tree, "stats": stats})


def main():
    t0 = time.time()
    print("=" * 72, flush=True)
    print("BUILDING COMPLETE EXACT-RATIONAL CERTIFICATE FOR E*(4) = 3/32 (10 PARALLEL TASKS)", flush=True)
    print("=" * 72, flush=True)
    cert = {"params": {"alpha": [11, 25], "k1": [11, 25], "k2": [13, 25], "cmax": [11, 25], "D_LAM": D_LAM, "D_F": D_F}}
    cert["slices"] = {}
    int_blocks = []
    int_stats = {"dual": 0, "center": 0, "empty": 0, "max_d": 0}
    with ProcessPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(worker_tail_b2, None)]
        for idx in range(4):
            futs.append(ex.submit(worker_slice, idx))
        for ih in range(len(INT_H_CUTS_Q) - 1):
            futs.append(ex.submit(worker_interior_layer, ih))
        for f in futs:
            kind, idx, data = f.result()
            if kind == "slice":
                cert["slices"][str(idx)] = data
            elif kind == "interior_layer":
                int_blocks.extend(data["blocks"])
                for k in ("dual", "center", "empty"):
                    int_stats[k] += data["stats"][k]
                int_stats["max_d"] = max(int_stats["max_d"], data["stats"]["max_d"])
            else:
                cert[kind] = data
    cert["interior"] = {
        "mode": "coupled_3regime",
        "h_cuts": INT_H_CUTS_Q,
        "d2_cuts": INT_D2_CUTS_Q,
        "d3_cuts": INT_D3_CUTS_Q,
        "blocks": int_blocks,
        "stats": int_stats,
    }

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "k4_certificate.json.gz")
    with gzip.open(out_path, "wt", encoding="utf-8") as fp:
        json.dump(cert, fp, separators=(",", ":"))
    size_mb = os.path.getsize(out_path) / (1024 * 1024)
    print(f"\nSAVED COMPLETE CERTIFICATE: {out_path} ({size_mb:.2f} MB) in {time.time() - t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()

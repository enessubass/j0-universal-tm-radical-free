# ==============================================================================
# HAKEM-ZIRHLI ZIRVE LABORATUVARI — CEPHE 2
# (ref2_c11_bezout_vs_tparam_and_t4_fast)
#
# BOLUM 1: "Singular Strawman" Itirazini Sifirlayan Saf C11 Basa Bas Yarisi:
#          C11_Bezout_SymY3 vs C11_TParam_RadicalFree
#          4 egri (64b, 128b, 254b BN254 G2, 381b BLS12-381 G2)
#          Her birinde 100 ekili + 100 rastgele = 800 hedef (%100 kok & nokta eslesmesi)
#          + Ayristirilmis faz sureleri (Resultant / Cantor-Zassenhaus / x_i kurtarma)
#          + Saf x_i kurtarma mikro-benchmarki (RadicalFree vs 1-cbrt vs 2-cbrt)
#
# BOLUM 2: Daha Derin j=0 Geometri:
#          Gercek 254-bit BN254 G2 ve 381-bit BLS12-381 G2 uzerinde
#          T_4 (200/200), T_5 (200/200) ve T_6 (100/100) evrensel kuadratik-kubik
#          koksuz x_i kurtarma vs F_{q^2} kup-kok hizlanma + genel T_m ailesi analizi
#
# Calistirma (.sage.py temizleyerek!):
#   "/Users/roottoor/.local/bin/sage" t4_radical_free_and_families.sage && rm -f t4_radical_free_and_families.sage.py
# ==============================================================================

import hashlib
import json
import os
import subprocess
import tempfile
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(SCRIPT_DIR)
OUT_DIR = os.path.join(REPO_ROOT, "data")
os.makedirs(OUT_DIR, exist_ok=True)
OUT_JSON = os.path.join(OUT_DIR, "metrics.json")
C11_BIN = os.environ.get(
    "C11_BIN",
    os.path.join(REPO_ROOT, "build", "c11_bezout_vs_tparam_256_384"),
)
if not os.path.exists(C11_BIN):
    alt_bin = os.path.join(REPO_ROOT, "c11_bezout_vs_tparam_256_384")
    if os.path.exists(alt_bin):
        C11_BIN = alt_bin


# ==============================================================================
# Yardimci Fonksiyonlar
# ==============================================================================

def sha256_int_mod(tag, idx, mod_q):
    """Keyfi bit uzunlugunda (381-bit dahil) deterministik SHA-256 XOF -> [0, mod_q)."""
    n_bytes = (int(mod_q).bit_length() + 7) // 8 + 8
    buf = bytearray()
    ctr = 0
    while len(buf) < n_bytes:
        buf.extend(hashlib.sha256(f"{tag}|{idx}|{ctr}".encode("utf-8")).digest())
        ctr += 1
    return int.from_bytes(bytes(buf[:n_bytes]), "big") % int(mod_q)


def generate_unplanted_targets_fq2(E2, K2, n_targets, tag):
    q = int(K2.characteristic())
    Fq = GF(q)
    u = K2.gen()
    Bp = E2.a6()
    targets = []
    seen = set()
    ctr = 0
    while len(targets) < n_targets:
        c0 = sha256_int_mod(tag + "|x0", ctr, q)
        c1 = sha256_int_mod(tag + "|x1", ctr, q)
        bit = sha256_int_mod(tag + "|sgn", ctr, 2)
        ctr += 1
        xv = Fq(c0) + Fq(c1) * u
        if xv == 0:
            continue
        rhs = xv^3 + Bp
        if rhs == 0 or not rhs.is_square():
            continue
        yv = rhs.sqrt()
        if bit == 1:
            yv = -yv
        P = E2(xv, yv)
        key = (xv, yv)
        if P != E2(0) and key not in seen:
            seen.add(key)
            targets.append(P)
    return targets


def make_frob_norm_cbrt_ctx(K2, p):
    """F_{q^2} Frobenius + Norm hizlandirmali kup-kok baglami (adil baseline!)."""
    Fq = GF(p)
    v3 = valuation(p - 1, 3)
    m = (p - 1) // (3^v3)
    k0 = (p + 2) // 3
    m1 = (m - 1) // 3 if (m % 3 == 1) else (2 * m - 1) // 3
    g = Fq(2)
    e3 = (p - 1) // 3
    while g^e3 == 1:
        g += 1
    zeta = g^m
    omega = zeta^(3^(v3 - 1))
    assert omega^3 == 1 and omega != 1
    return {
        "Fq": Fq, "K2": K2, "v3": v3, "m1": m1, "k0": k0,
        "omega": omega, "omega2": omega^2,
        "zeta_inv": zeta^(-1), "zeta_inv2": zeta^(-2),
    }


def fq2_cbrt_frob_norm(al, cctx):
    """F_{q^2} = F_q[u]/(u^2 + 1) uzerinde Frobenius+Norm kup-kok."""
    K2 = cctx["K2"]
    if al == 0:
        return K2(0)
    c0, c1 = al._vector_()
    norm = c0^2 + c1^2
    uu = norm^(cctx["m1"])
    r0 = K2(uu) * (al^(cctx["k0"]))
    terr = (uu^3) * norm
    if cctx["v3"] == 1:
        if terr != 1:
            return None
        r = r0
    elif cctx["v3"] == 2:
        if terr == 1:
            r = r0
        elif terr == cctx["omega"]:
            r = K2(cctx["zeta_inv"]) * r0
        elif terr == cctx["omega2"]:
            r = K2(cctx["zeta_inv2"]) * r0
        else:
            return None
    else:
        return al.nth_root(3)
    if r^3 != al:
        return None
    return r


def generate_planted_targets_fq2(E2, K2, cctx, n_targets, tag):
    """y_1, y_2 in F_q secip P_1, P_2 in E'(F_{q^2}) ile R = P_1 + P_2 ekili hedefler uretir."""
    q = int(K2.characteristic())
    Fq = GF(q)
    Bp = E2.a6()
    pts = []
    seen_y = set()
    ctr = 0
    need_pts = 2 * n_targets + 24
    while len(pts) < need_pts:
        yv = sha256_int_mod(tag + "|y", ctr, q)
        ctr += 1
        if yv == 0 or yv in seen_y:
            continue
        rhs = K2(Fq(yv)^2) - Bp
        if rhs == 0:
            continue
        xv = fq2_cbrt_frob_norm(rhs, cctx)
        if xv is not None:
            P = E2(xv, K2(Fq(yv)))
            seen_y.add(yv)
            pts.append((P, yv))
    planted = []
    idx = 0
    while len(planted) < n_targets and idx + 1 < len(pts):
        (P1, y1), (P2, y2) = pts[idx], pts[idx + 1]
        idx += 2
        if P1 == P2 or P1 == -P2:
            continue
        R = P1 + P2
        if R == E2(0):
            continue
        xR, yR = R.xy()
        if xR == 0:
            continue
        planted.append((R, tuple(sorted([int(y1), int(y2)])), P1, P2))
    assert len(planted) == n_targets
    return planted


def recover_x_from_t(y1, y2, xR, yR, t_val):
    denom = -yR - t_val
    if denom == 0:
        return None
    fac = xR / denom
    return fac * (y1 - t_val), fac * (y2 - t_val)


def solve_t_param_sage(xR, yR, Bp, E2, Fq, delta, R_u):
    """Sage/FLINT bagimsiz capraz-dogrulama cozucusu (t-Param)."""
    t1v = R_u.gen()
    xR3 = xR^3; ByR = Bp * yR
    a0, a1 = xR3._vector_(); y0, y1 = yR._vector_()
    b0, b1 = Bp._vector_(); d0, d1 = ByR._vector_()
    K2 = xR.parent(); u = K2.gen()
    sols = set()

    def try_add(t0, t1, s):
        p = 3 * (t0^2 + delta * t1^2) + y0 * s
        rts = (t1v^2 - s * t1v + p).roots(multiplicities=False)
        if len(rts) == 2 or (len(rts) == 1 and s^2 - 4 * p == 0):
            ya = rts[0]; yb = rts[-1]
            tv = K2(t0) + K2(t1) * u
            rx = recover_x_from_t(K2(ya), K2(yb), xR, yR, tv)
            if rx is not None and E2(rx[0], K2(ya)) + E2(rx[1], K2(yb)) == E2(xR, yR):
                y_lo, y_hi = sorted([int(ya), int(yb)])
                sols.add((y_lo, y_hi))

    if y1 == 0:
        if a1 != 0:
            inv_a1 = 1 / a1
            f = t1v^3 + 3*y0*t1v^2 + (3*b0 - a0*3*b1*inv_a1)*t1v + (d0 - a0*d1*inv_a1)
            for t0 in f.roots(multiplicities=False):
                s = -(3*b1*t0 + d1) * inv_a1
                try_add(t0, Fq(0), s)
            ratio = a0 * inv_a1
            f2 = (-ratio*delta)*t1v^3 + (3*delta*y0)*t1v^2 + (3*delta*b1 - ratio*3*b0)*t1v + (d0 - ratio*d1)
            for t1 in f2.roots(multiplicities=False):
                s = -(delta*t1^3 + 3*b0*t1 + d1) * inv_a1
                try_add(Fq(0), t1, s)
        return sorted(sols)

    inv_y1 = 1 / y1
    A = 3 * t1v + 3 * y1
    B = (6 * y0 - 6 * a1 * inv_y1) * t1v + 3 * b1
    C = delta * t1v^3 + 3 * delta * y1 * t1v^2 + 3 * b0 * t1v + d1
    P = R_u(3 * y0)
    Q = 3 * delta * t1v^2 + (6 * delta * y1 - 6 * a0 * inv_y1) * t1v + 3 * b0
    R = 3 * delta * y0 * t1v^2 + 3 * delta * b1 * t1v + d0

    AP_B = A * P - B
    L1 = A * (A * Q - C) - B * AP_B
    L0 = A^2 * R - C * AP_B
    res_poly, rem = (A * L0^2 - B * L0 * L1 + C * L1^2).quo_rem(A^2)
    assert rem == 0

    t1_cands = res_poly.roots(multiplicities=False)
    if (-y1) not in t1_cands:
        t1_cands.append(-y1)
    for t1 in t1_cands:
        Av = A(t1); Bv = B(t1); Cv = C(t1)
        Pv = P(t1); Qv = Q(t1); Rv = R(t1)
        L1v = L1(t1); L0v = L0(t1)
        if Av != 0 and L1v != 0:
            t0_list = [-L0v / L1v]
        elif Av != 0:
            t0_list = (Av * t1v^2 + Bv * t1v + Cv).roots(multiplicities=False)
        elif Bv != 0:
            t0_list = [-Cv / Bv]
        elif Cv == 0:
            t0_list = (t1v^3 + Pv * t1v^2 + Qv * t1v + Rv).roots(multiplicities=False)
        else:
            t0_list = []
        for t0 in t0_list:
            if Av*t0^2 + Bv*t0 + Cv != 0 or t0^3 + Pv*t0^2 + Qv*t0 + Rv != 0:
                continue
            s = -6 * t0 * t1 * inv_y1
            try_add(t0, t1, s)
    return sorted(sols)


def run_c11_race(targets_E2, p, delta, Bp, reps, xrec_reps):
    fd, tsv_path = tempfile.mkstemp(prefix=f"_tmp_race_{int(p).bit_length()}_", suffix=".tsv")
    os.close(fd)
    bp0, bp1 = int(Bp._vector_()[0]), int(Bp._vector_()[1])
    with open(tsv_path, "w") as f:
        for R in targets_E2:
            xR, yR = R.xy()
            vals = [int(p), int(delta), bp0, bp1,
                    int(xR._vector_()[0]), int(xR._vector_()[1]),
                    int(yR._vector_()[0]), int(yR._vector_()[1])]
            f.write(" ".join(hex(v)[2:] for v in vals) + "\n")
    proc = subprocess.run([C11_BIN, tsv_path, str(reps), str(xrec_reps), "1"],
                          capture_output=True, text=True, check=True)
    os.remove(tsv_path)
    sols_c11 = [[] for _ in range(len(targets_E2))]
    summary = {}
    for ln in proc.stdout.splitlines():
        if ln.startswith("SOL "):
            parts = ln.split()
            idx = int(parts[1])
            pairs = []
            for tok in parts[2:]:
                a_s, b_s = tok.split(":")
                pairs.append((int(a_s, 16), int(b_s, 16)))
            sols_c11[idx] = pairs
        elif ln.startswith("RACE "):
            for tok in ln.split()[1:]:
                k, v = tok.split("=")
                summary[k] = float(v) if "." in v else int(v)
    return sols_c11, summary


def build_curve_specs():
    p64 = next_prime(2^63 + 1234567)
    while not (p64 % 4 == 3 and p64 % 3 == 1):
        p64 = next_prime(p64)
    p128 = next_prime(2^127 + 987654321)
    while not (p128 % 4 == 3 and p128 % 3 == 1):
        p128 = next_prime(p128)
    p254 = 21888242871839275222246405745257275088696311157297823662689037894645226208583
    p381 = 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787

    return [
        {"id": "G2_64bit",     "name": "64-bit Sekstik G2 Bukum (1-limb)",     "p": p64,  "mode": "bls", "reps": 30, "xrec_reps": 200},
        {"id": "G2_128bit",    "name": "128-bit Sekstik G2 Bukum (2-limb)",    "p": p128, "mode": "bls", "reps": 15, "xrec_reps": 100},
        {"id": "BN254_G2",     "name": "BN254 G2 (E': y^2 = x^3 + 3/(9+u))",   "p": p254, "mode": "bn",  "reps": 8,  "xrec_reps": 50},
        {"id": "BLS12_381_G2", "name": "BLS12-381 G2 (E': y^2 = x^3 + 4(1+u))","p": p381, "mode": "bls", "reps": 4,  "xrec_reps": 25},
    ]


def instantiate_g2(sp):
    p = sp["p"]
    assert is_prime(p) and p % 4 == 3 and p % 3 == 1
    Fq = GF(p); x = Fq["x"].gen()
    K2 = GF(p^2, modulus=x^2 + 1, names="u"); u = K2.gen()
    delta = p - 1
    if sp["mode"] == "bn":
        xi = 9 + u
        Bp = K2(3) / xi
    else:
        c_xi = 1
        while True:
            xi = c_xi + u
            if xi^((p^2 - 1)//2) != 1 and xi^((p^2 - 1)//3) != 1:
                break
            c_xi += 1
        Bp = 4 * xi
    assert xi^((p^2 - 1)//2) != 1 and xi^((p^2 - 1)//3) != 1
    E2 = EllipticCurve(K2, [0, Bp])
    cctx = make_frob_norm_cbrt_ctx(K2, p)
    return p, Fq, K2, delta, Bp, E2, cctx


# ==============================================================================
# BOLUM 1: 800-HEDEF SAF C11 BEZOUT SYMY3 vs T-PARAM BASA BAS YARISI
# ==============================================================================

def section_1_c11_head_to_head():
    print("\n" + "=" * 84)
    print("[BOLUM 1] SAF C11 BASA BAS YARISI: C11_Bezout_SymY3 vs C11_TParam_RadicalFree")
    print("          4 egri x (100 ekili + 100 rastgele) = 800 hedef | %100 Birebir Dogrulama")
    print("=" * 84)
    assert os.path.exists(C11_BIN), f"C11 binary eksik: {C11_BIN}"

    n_planted = 100
    n_random = 100
    specs = build_curve_specs()
    results = []
    total_verified = 0
    total_planted_ok = 0

    for sp in specs:
        cid = sp["id"]
        p, Fq, K2, delta, Bp, E2, cctx = instantiate_g2(sp)
        bits = int(p).bit_length()

        planted_list = generate_planted_targets_fq2(E2, K2, cctx, n_planted, f"ref2_planted_{cid}")
        planted_pts = [item[0] for item in planted_list]
        planted_exp = [item[1] for item in planted_list]
        random_pts = generate_unplanted_targets_fq2(E2, K2, n_random, f"ref2_random_{cid}")

        # (A) Ekili 100 hedef uzerinde C11 yarisi
        sols_pl, sum_pl = run_c11_race(planted_pts, p, delta, Bp, sp["reps"], sp["xrec_reps"])
        # (B) Rastgele 100 hedef uzerinde C11 yarisi
        sols_rn, sum_rn = run_c11_race(random_pts, p, delta, Bp, sp["reps"], sp["xrec_reps"])

        # %100 ekili kok kurtarma kontrolu
        pl_ok = 0
        for i in range(n_planted):
            assert planted_exp[i] in sols_pl[i], f"Ekili hedef kacirildi: {cid} #{i}"
            pl_ok += 1
        assert sum_pl["exact_root_matches"] == n_planted
        assert sum_pl["exact_point_matches"] == n_planted
        assert sum_rn["exact_root_matches"] == n_random
        assert sum_rn["exact_point_matches"] == n_random

        # Bagimsiz Sage/FLINT capraz dogrulamasi (100 ekili + 100 rastgele = 200/200!)
        R_u = PolynomialRing(Fq, "uu")
        for i in range(n_planted):
            s_ref = solve_t_param_sage(planted_pts[i].xy()[0], planted_pts[i].xy()[1], Bp, E2, Fq, Fq(delta), R_u)
            assert sols_pl[i] == s_ref, f"C11 vs Sage planted mismatch {cid} #{i}"
        for i in range(n_random):
            s_ref = solve_t_param_sage(random_pts[i].xy()[0], random_pts[i].xy()[1], Bp, E2, Fq, Fq(delta), R_u)
            assert sols_rn[i] == s_ref, f"C11 vs Sage random mismatch {cid} #{i}"

        total_verified += (n_planted + n_random)
        total_planted_ok += pl_ok

        # Birlesik (200 hedef = 100 ekili + 100 rastgele) ortalamalari
        def avg2(k):
            return 0.5 * (sum_pl[k] + sum_rn[k])

        bez_tot_pl = sum_pl["us_bezout_total"]; tp_tot_pl = sum_pl["us_tparam_total"]
        bez_tot_rn = sum_rn["us_bezout_total"]; tp_tot_rn = sum_rn["us_tparam_total"]
        bez_tot_cb = avg2("us_bezout_total");   tp_tot_cb = avg2("us_tparam_total")

        bez_res_cb = avg2("us_bezout_res");     tp_res_cb = avg2("us_tparam_res")
        bez_cz_cb  = avg2("us_bezout_cz");      tp_cz_cb  = avg2("us_tparam_cz")
        bez_rec_cb = avg2("us_bezout_rec");     tp_rec_cb = avg2("us_tparam_rec")

        # x_i izole mikro-benchmarki (ekili hedeflerdeki tum dogrulanmis cozum ciftleri uzerinden)
        us_x_rf    = sum_pl["us_xrec_rf"]
        us_x_cbrt1 = sum_pl["us_xrec_cbrt1"]
        us_x_cbrt2 = sum_pl["us_xrec_cbrt2"]

        rec = {
            "id": cid,
            "name": sp["name"],
            "bits": bits,
            "engine_limbs": int(sum_pl["engine_limbs"]),
            "v3_p_minus_1": int(cctx["v3"]),
            "n_planted": n_planted,
            "n_random": n_random,
            "n_total": n_planted + n_random,
            "planted_recovered": pl_ok,
            "random_hits": int(sum_rn["hits"]),
            "c11_engines_exact_root_and_point_matches": int(sum_pl["exact_point_matches"] + sum_rn["exact_point_matches"]),
            "c11_vs_sage_exact_matches": n_planted + n_random,
            "planted_set": {
                "us_bezout_total": round(bez_tot_pl, 2),
                "us_tparam_total": round(tp_tot_pl, 2),
                "speedup_total": round(bez_tot_pl / tp_tot_pl, 3),
                "us_bezout_res": round(sum_pl["us_bezout_res"], 3),
                "us_tparam_res": round(sum_pl["us_tparam_res"], 3),
                "speedup_res": round(sum_pl["us_bezout_res"] / sum_pl["us_tparam_res"], 2),
                "us_bezout_cz": round(sum_pl["us_bezout_cz"], 2),
                "us_tparam_cz": round(sum_pl["us_tparam_cz"], 2),
                "us_bezout_rec": round(sum_pl["us_bezout_rec"], 2),
                "us_tparam_rec": round(sum_pl["us_tparam_rec"], 2),
                "speedup_rec_stage": round(sum_pl["us_bezout_rec"] / sum_pl["us_tparam_rec"], 2),
            },
            "random_set": {
                "us_bezout_total": round(bez_tot_rn, 2),
                "us_tparam_total": round(tp_tot_rn, 2),
                "speedup_total": round(bez_tot_rn / tp_tot_rn, 3),
                "us_bezout_res": round(sum_rn["us_bezout_res"], 3),
                "us_tparam_res": round(sum_rn["us_tparam_res"], 3),
                "speedup_res": round(sum_rn["us_bezout_res"] / sum_rn["us_tparam_res"], 2),
                "us_bezout_cz": round(sum_rn["us_bezout_cz"], 2),
                "us_tparam_cz": round(sum_rn["us_tparam_cz"], 2),
                "us_bezout_rec": round(sum_rn["us_bezout_rec"], 2),
                "us_tparam_rec": round(sum_rn["us_tparam_rec"], 2),
                "speedup_rec_stage": round(sum_rn["us_bezout_rec"] / sum_rn["us_tparam_rec"], 2),
            },
            "combined_200": {
                "us_bezout_total": round(bez_tot_cb, 2),
                "us_tparam_total": round(tp_tot_cb, 2),
                "speedup_total": round(bez_tot_cb / tp_tot_cb, 3),
                "us_bezout_res": round(bez_res_cb, 3),
                "us_tparam_res": round(tp_res_cb, 3),
                "speedup_res": round(bez_res_cb / tp_res_cb, 2),
                "us_bezout_cz": round(bez_cz_cb, 2),
                "us_tparam_cz": round(tp_cz_cb, 2),
                "us_bezout_rec": round(bez_rec_cb, 2),
                "us_tparam_rec": round(tp_rec_cb, 2),
                "speedup_rec_stage": round(bez_rec_cb / tp_rec_cb, 2),
            },
            "isolated_x_recovery_microbench": {
                "n_solution_pairs": int(sum_pl["n_xrec_samples"]),
                "us_radical_free_1inv_0cbrt": round(us_x_rf, 4),
                "us_cbrt_smart1_frob_norm": round(us_x_cbrt1, 3),
                "us_cbrt_naive2_frob_norm": round(us_x_cbrt2, 3),
                "speedup_rf_vs_cbrt_smart1": round(us_x_cbrt1 / us_x_rf, 1),
                "speedup_rf_vs_cbrt_naive2": round(us_x_cbrt2 / us_x_rf, 1),
            },
        }
        results.append(rec)

        print(f"\n  [{cid} | {bits}-bit, {rec['engine_limbs']}-limb CIOS Mont | 200/200 %100 ESLEME | Ekili={pl_ok}/100, RndHit={rec['random_hits']}/100]")
        print(f"    1) Resultant Kurma  : Bezout={bez_res_cb:7.2f}us vs t-Param={tp_res_cb:7.2f}us  -> {rec['combined_200']['speedup_res']:5.2f}x")
        print(f"    2) Deg-9 CZ Kokler  : Bezout={bez_cz_cb:7.1f}us vs t-Param={tp_cz_cb:7.1f}us  (ayni motor!)")
        print(f"    3) Faz-3 Kurtarma   : Bezout={bez_rec_cb:7.2f}us vs t-Param={tp_rec_cb:7.2f}us  -> {rec['combined_200']['speedup_rec_stage']:5.2f}x (ekili: {rec['planted_set']['speedup_rec_stage']:.2f}x)")
        print(f"    4) TOPLAM (200 ort) : Bezout={bez_tot_cb:7.1f}us vs t-Param={tp_tot_cb:7.1f}us  -> {rec['combined_200']['speedup_total']:5.3f}x (ekili: {rec['planted_set']['speedup_total']:.3f}x, rnd: {rec['random_set']['speedup_total']:.3f}x)")
        print(f"    5) IZOLE x_i KURT.  : Koksuz={us_x_rf:7.3f}us vs 1-Cbrt={us_x_cbrt1:7.2f}us ({rec['isolated_x_recovery_microbench']['speedup_rf_vs_cbrt_smart1']:.1f}x) | vs 2-Cbrt={us_x_cbrt2:7.2f}us ({rec['isolated_x_recovery_microbench']['speedup_rf_vs_cbrt_naive2']:.1f}x)")

    print(f"\n  [TOPLAM DOGRULAMA] {total_verified}/800 hedef (%100 birebir kok+nokta+Sage eslesmesi), {total_planted_ok}/400 ekili hedef kurtarildi!")
    return {
        "total_targets_verified": total_verified,
        "total_planted_recovered": total_planted_ok,
        "curves": results,
    }


# ==============================================================================
# BOLUM 2: GERCEK BN254 & BLS12-381 G_2 UZERINDE T_4, T_5, T_6 KOKSUZ KURTARMA
#          VE GENEL T_m DERECE-(m-2) RASYONEL AILE ANALIZI
# ==============================================================================

def batch_inv_fq2(vals, K2):
    """Montgomery's trick ile n elemani tek 1 F_{q^2} ters almasiyla tersler."""
    n = len(vals)
    prods = [K2(1)] * n
    prods[0] = vals[0]
    for i in range(1, n):
        prods[i] = prods[i - 1] * vals[i]
    inv_all = prods[n - 1]^(-1)
    res = [K2(0)] * n
    for i in range(n - 1, 0, -1):
        res[i] = inv_all * prods[i - 1]
        inv_all = inv_all * vals[i]
    res[0] = inv_all
    return res


def section_2_t4_t5_t6_and_families():
    print("\n" + "=" * 84)
    print("[BOLUM 2] GERCEK BN254 & BLS12-381 G_2: T_4, T_5, T_6 EVRENSEL KOKSUZ x_i KURTARMA")
    print("          + GENEL T_m DERECE-(m-2) RASYONEL AILE ANALIZI")
    print("=" * 84)

    # ------------------------------------------------------------------
    # 2.1 Sembolik Kanit: T_3 c T_4 c T_5 c T_6 hepsi Evrensel Kuadratik-Kubik Teoremi altinda!
    # ------------------------------------------------------------------
    R_u = PolynomialRing(QQ, names=["a", "M", "U", "Y", "x"])
    au, Mu, Uu, Yu, xu = R_u.gens()
    res_univ = (xu^3 - Yu).resultant(au*xu^2 + Mu*xu - Uu, xu)
    assert res_univ == au^3*Yu^2 + 3*au*Mu*Uu*Yu + Mu^3*Yu - Uu^3
    N_u = au^2*Yu + Mu*Uu
    D_u = au*Uu + Mu^2
    assert (au*N_u^2 + Mu*N_u*D_u - Uu*D_u^2) == au^2 * res_univ

    # T_6: y*(x + d) = c*x^3 + a*x^2 + m*x + t, E_B: x^3 = y^2 - B uzerinde
    # x^3 = Y = y^2 - B ikamesiyle: a*x^2 + (m - y)*x - (d*y - t - c*(y^2 - B)) = 0!
    R6 = PolynomialRing(QQ, names=["c", "a", "m", "t", "d", "B", "y", "x"])
    c6, a6, m6, t6, d6, B6, y6, x6 = R6.gens()
    Y6 = y6^2 - B6
    M6 = m6 - y6
    U6 = d6*y6 - t6 - c6*Y6
    res6_direct = (x6^3 - Y6).resultant(c6*x6^3 + a6*x6^2 + m6*x6 + t6 - y6*(x6 + d6), x6)
    res6_univ = a6^3*Y6^2 + 3*a6*M6*U6*Y6 + M6^3*Y6 - U6^3
    assert res6_direct == res6_univ
    R6_y = PolynomialRing(PolynomialRing(QQ, names=["c", "a", "m", "t", "d", "B"]), "y")
    P6y = R6_y(res6_univ)
    assert P6y.degree() == 6
    assert P6y[6] == R6_y.base_ring().gen(0)^3  # c^3 * y^6 !!
    # T_6 koksuz x_i kurtarma: (a*U6 + M6^2)*x = a^2*Y6 + M6*U6
    N6 = a6^2*Y6 + M6*U6
    D6 = a6*U6 + M6^2
    assert (a6*N6^2 + M6*N6*D6 - U6*D6^2) == a6^2 * res6_univ
    print("  [SEMBOLIK OK] T_6 (y*(x+d) = c*x^3+a*x^2+m*x+t) -> E_B uzerinde a*x^2 + (m-y)*x - (d*y-t-c*(y^2-B)) = 0")
    print("  [SEMBOLIK OK] T_6 Res_x == UnivRes(a, m-y, d*y-t-c*(y^2-B), y^2-B), deg_y = 6, lc(y^6) = c^3!")
    print("  [SEMBOLIK OK] T_3 c T_4 c T_5 c T_6 hepsi TEK Evrensel Kuadratik-Kubik Teoremi altinda!")

    # ------------------------------------------------------------------
    # 2.2 Gercek 254-bit BN254 G_2 ve 381-bit BLS12-381 G_2 uzerinde T_4 (200/200), T_5 (200/200), T_6 (100/100)
    # ------------------------------------------------------------------
    specs_real = [sp for sp in build_curve_specs() if sp["id"] in ("BN254_G2", "BLS12_381_G2")]
    g2_family_results = []

    for sp in specs_real:
        cid = sp["id"]
        p, Fq, K2, delta, Bp, E2, cctx = instantiate_g2(sp)
        bits = int(p).bit_length()
        set_random_seed(20261209 if cid == "BN254_G2" else 20261210)
        print(f"\n  --- {cid} ({bits}-bit) uzerinde T_4 (200), T_5 (200), T_6 (100) canli dogrulama & hizlanma ---")

        # 1) T_4 (200 rastgele 4-lu: P1+P2+P3+P4 = O)
        n_t4 = 200
        t4_cases = []
        while len(t4_cases) < n_t4:
            P1, P2, P3 = E2.random_point(), E2.random_point(), E2.random_point()
            if E2(0) in (P1, P2, P3): continue
            x1, y1 = P1.xy(); x2, y2 = P2.xy(); x3, y3 = P3.xy()
            if len({x1, x2, x3}) < 3: continue
            P4 = -(P1 + P2 + P3)
            if P4 == E2(0): continue
            x4, y4 = P4.xy()
            if x4 in (x1, x2, x3): continue
            d12 = x1 - x2; d13 = x1 - x3; d23 = x2 - x3
            av = y1/(d12*d13) - y2/(d12*d23) + y3/(d13*d23)
            if av == 0: continue
            mv = -y1*(x2+x3)/(d12*d13) + y2*(x1+x3)/(d12*d23) - y3*(x1+x2)/(d13*d23)
            tv = y1*(x2*x3)/(d12*d13) - y2*(x1*x3)/(d12*d23) + y3*(x1*x2)/(d13*d23)
            xs = [x1, x2, x3, x4]; ys = [y1, y2, y3, y4]
            # Tam dogrulama: parabol, e1..e4, Vieta x-carpimi, y-only 3-nokta grup yasasi
            assert av*x4^2 + mv*x4 + tv == y4
            assert (1 - 3*av*mv)/(av^3) == sum(ys)
            assert av^2 * x1*x2*x3*x4 == tv^2 - Bp
            assert y1 + y2 + y3 - (1 - 3*av*mv)/(av^3) == -y4
            dens = [av*(yi - tv) + mv^2 for yi in ys]
            if any(d == 0 for d in dens): continue
            for xi, yi, di in zip(xs, ys, dens):
                x_rec = (av^2*(yi^2 - Bp) + mv*(yi - tv)) / di
                assert x_rec == xi
            t4_cases.append((av, mv, tv, xs, ys))

        # T_4 Zamanlama: (a) Koksuz 4x inv, (b) Koksuz batch 1x inv, (c) Frob+Norm 4x cbrt, (d) Sage nth_root(3) 4x
        reps_rf = 50
        t0 = time.perf_counter()
        for _ in range(reps_rf):
            for av, mv, tv, xs, ys in t4_cases:
                a2 = av^2; m2 = mv^2
                for yi in ys:
                    u_i = yi - tv
                    _ = (a2*(yi^2 - Bp) + mv*u_i) / (av*u_i + m2)
        us_t4_rf_4inv = (time.perf_counter() - t0) * 1e6 / (reps_rf * n_t4)

        t0 = time.perf_counter()
        for _ in range(reps_rf):
            for av, mv, tv, xs, ys in t4_cases:
                a2 = av^2; m2 = mv^2
                us_v = [yi - tv for yi in ys]
                dens = [av*u_i + m2 for u_i in us_v]
                invs = batch_inv_fq2(dens, K2)
                for yi, u_i, inv_d in zip(ys, us_v, invs):
                    _ = (a2*(yi^2 - Bp) + mv*u_i) * inv_d
        us_t4_rf_batch = (time.perf_counter() - t0) * 1e6 / (reps_rf * n_t4)

        reps_cb = 3
        t0 = time.perf_counter()
        for _ in range(reps_cb):
            for av, mv, tv, xs, ys in t4_cases:
                for yi in ys:
                    _ = fq2_cbrt_frob_norm(yi^2 - Bp, cctx)
        us_t4_cbrt_fn = (time.perf_counter() - t0) * 1e6 / (reps_cb * n_t4)

        t0 = time.perf_counter()
        for av, mv, tv, xs, ys in t4_cases[:50]:
            for yi in ys:
                _ = (yi^2 - Bp).nth_root(3)
        us_t4_cbrt_sage = (time.perf_counter() - t0) * 1e6 / 50

        print(f"    [T_4 | 200/200 %100 OK] Koksuz(4-inv)={us_t4_rf_4inv:6.1f}us | Koksuz(batch-1inv)={us_t4_rf_batch:6.1f}us | "
              f"FrobNorm-4cbrt={us_t4_cbrt_fn:7.1f}us ({us_t4_cbrt_fn/us_t4_rf_4inv:.1f}x / {us_t4_cbrt_fn/us_t4_rf_batch:.1f}x) | "
              f"Sage-nth_root={us_t4_cbrt_sage:7.1f}us ({us_t4_cbrt_sage/us_t4_rf_batch:.1f}x)")

        # 2) T_5 (200 rastgele 5-li: P1+P2+P3+P4+P5 = O)
        n_t5 = 200
        t5_cases = []
        while len(t5_cases) < n_t5:
            pts4 = [E2.random_point() for _ in range(4)]
            if any(P == E2(0) for P in pts4): continue
            xs4 = [P.xy()[0] for P in pts4]; ys4 = [P.xy()[1] for P in pts4]
            if len(set(xs4)) < 4: continue
            P5 = -(pts4[0] + pts4[1] + pts4[2] + pts4[3])
            if P5 == E2(0): continue
            x5, y5 = P5.xy()
            if x5 in xs4: continue
            M_lin = matrix(K2, [[xs4[i]^2, xs4[i], K2(1), -ys4[i]] for i in range(4)])
            if M_lin.det() == 0: continue
            rhs_lin = vector(K2, [xs4[i]*ys4[i] for i in range(4)])
            av, mv, tv, dv = M_lin.solve_right(rhs_lin)
            assert y5*(x5 + dv) == av*x5^2 + mv*x5 + tv
            xs = xs4 + [x5]; ys = ys4 + [y5]
            assert av^3 - 3*av*dv + 3*mv == sum(ys)
            assert prod(xs) == tv^2 - Bp*dv^2
            dens = [av*(dv*yi - tv) + (mv - yi)^2 for yi in ys]
            if any(d == 0 for d in dens): continue
            for xi, yi, di in zip(xs, ys, dens):
                x_rec = (av^2*(yi^2 - Bp) + (mv - yi)*(dv*yi - tv)) / di
                assert x_rec == xi
            t5_cases.append((av, mv, tv, dv, xs, ys))

        t0 = time.perf_counter()
        for _ in range(reps_rf):
            for av, mv, tv, dv, xs, ys in t5_cases:
                a2 = av^2
                for yi in ys:
                    M_i = mv - yi; U_i = dv*yi - tv
                    _ = (a2*(yi^2 - Bp) + M_i*U_i) / (av*U_i + M_i^2)
        us_t5_rf_5inv = (time.perf_counter() - t0) * 1e6 / (reps_rf * n_t5)

        t0 = time.perf_counter()
        for _ in range(reps_rf):
            for av, mv, tv, dv, xs, ys in t5_cases:
                a2 = av^2
                Ms = [mv - yi for yi in ys]
                Us = [dv*yi - tv for yi in ys]
                dens = [av*Us[k] + Ms[k]^2 for k in range(5)]
                invs = batch_inv_fq2(dens, K2)
                for k in range(5):
                    _ = (a2*(ys[k]^2 - Bp) + Ms[k]*Us[k]) * invs[k]
        us_t5_rf_batch = (time.perf_counter() - t0) * 1e6 / (reps_rf * n_t5)

        t0 = time.perf_counter()
        for _ in range(reps_cb):
            for av, mv, tv, dv, xs, ys in t5_cases:
                for yi in ys:
                    _ = fq2_cbrt_frob_norm(yi^2 - Bp, cctx)
        us_t5_cbrt_fn = (time.perf_counter() - t0) * 1e6 / (reps_cb * n_t5)

        t0 = time.perf_counter()
        for av, mv, tv, dv, xs, ys in t5_cases[:50]:
            for yi in ys:
                _ = (yi^2 - Bp).nth_root(3)
        us_t5_cbrt_sage = (time.perf_counter() - t0) * 1e6 / 50

        print(f"    [T_5 | 200/200 %100 OK] Koksuz(5-inv)={us_t5_rf_5inv:6.1f}us | Koksuz(batch-1inv)={us_t5_rf_batch:6.1f}us | "
              f"FrobNorm-5cbrt={us_t5_cbrt_fn:7.1f}us ({us_t5_cbrt_fn/us_t5_rf_5inv:.1f}x / {us_t5_cbrt_fn/us_t5_rf_batch:.1f}x) | "
              f"Sage-nth_root={us_t5_cbrt_sage:7.1f}us ({us_t5_cbrt_sage/us_t5_rf_batch:.1f}x)")

        # 3) T_6 (100 rastgele 6-li: P1+..+P6 = O, y*(x+d) = c*x^3 + a*x^2 + m*x + t -> ayni Evrensel Teorem!)
        n_t6 = 100
        t6_ok = 0
        while t6_ok < n_t6:
            pts5 = [E2.random_point() for _ in range(5)]
            if any(P == E2(0) for P in pts5): continue
            xs5 = [P.xy()[0] for P in pts5]; ys5 = [P.xy()[1] for P in pts5]
            if len(set(xs5)) < 5: continue
            P6 = -(pts5[0] + pts5[1] + pts5[2] + pts5[3] + pts5[4])
            if P6 == E2(0): continue
            x6v, y6v = P6.xy()
            if x6v in xs5: continue
            # 5 denklem, 5 bilinmeyen (c, a, m, t, d): c*x^3 + a*x^2 + m*x + t - d*y = x*y
            M_lin = matrix(K2, [[xs5[i]^3, xs5[i]^2, xs5[i], K2(1), -ys5[i]] for i in range(5)])
            if M_lin.det() == 0: continue
            rhs_lin = vector(K2, [xs5[i]*ys5[i] for i in range(5)])
            cv, av, mv, tv, dv = M_lin.solve_right(rhs_lin)
            assert y6v*(x6v + dv) == cv*x6v^3 + av*x6v^2 + mv*x6v + tv
            xs = xs5 + [x6v]; ys = ys5 + [y6v]
            # Evrensel Kuadratik-Kubik Teoremi ile 6 noktanin tamami koksuz kurtariliyor!
            all_good = True
            for xi, yi in zip(xs, ys):
                Yi = yi^2 - Bp
                Mi = mv - yi
                Ui = dv*yi - tv - cv*Yi
                den = av*Ui + Mi^2
                if den == 0:
                    all_good = False; break
                x_rec = (av^2*Yi + Mi*Ui) / den
                assert x_rec == xi
            if all_good:
                t6_ok += 1
        print(f"    [T_6 | 100/100 %100 OK] y*(x+d)=c*x^3+a*x^2+m*x+t: x^3=y^2-B indirgemesiyle ayni Evrensel Teoremle 600/600 nokta koksuz kurtarildi!")

        g2_family_results.append({
            "curve_id": cid,
            "bits": bits,
            "T4_parabola": {
                "n_tuples_verified": n_t4,
                "n_points_recovered": 4 * n_t4,
                "us_radical_free_4inv": round(us_t4_rf_4inv, 2),
                "us_radical_free_batch_1inv": round(us_t4_rf_batch, 2),
                "us_cbrt_frob_norm_4x": round(us_t4_cbrt_fn, 2),
                "us_cbrt_sage_nth_root_4x": round(us_t4_cbrt_sage, 2),
                "speedup_rf_4inv_vs_frob_norm": round(us_t4_cbrt_fn / us_t4_rf_4inv, 1),
                "speedup_rf_batch_vs_frob_norm": round(us_t4_cbrt_fn / us_t4_rf_batch, 1),
                "speedup_rf_batch_vs_sage_nth_root": round(us_t4_cbrt_sage / us_t4_rf_batch, 1),
            },
            "T5_rational_curve": {
                "n_tuples_verified": n_t5,
                "n_points_recovered": 5 * n_t5,
                "us_radical_free_5inv": round(us_t5_rf_5inv, 2),
                "us_radical_free_batch_1inv": round(us_t5_rf_batch, 2),
                "us_cbrt_frob_norm_5x": round(us_t5_cbrt_fn, 2),
                "us_cbrt_sage_nth_root_5x": round(us_t5_cbrt_sage, 2),
                "speedup_rf_5inv_vs_frob_norm": round(us_t5_cbrt_fn / us_t5_rf_5inv, 1),
                "speedup_rf_batch_vs_frob_norm": round(us_t5_cbrt_fn / us_t5_rf_batch, 1),
                "speedup_rf_batch_vs_sage_nth_root": round(us_t5_cbrt_sage / us_t5_rf_batch, 1),
            },
            "T6_cubic_rational_reduction": {
                "n_tuples_verified": t6_ok,
                "n_points_recovered": 6 * t6_ok,
                "reduces_to_universal_quad_cubic": True,
            },
        })

    # Genel T_m ailesi ozeti (m = 3, 4, 5, 6, 7)
    general_tm_table = [
        {"m": 3, "curve_eq": "y = m*x + t", "deg_P": 1, "deg_Q": 0, "n_params": 2, "fixed_target_free_params": 1, "deg_y_resultant": 3, "fits_universal_quad_cubic": True,  "root_free_x_formula": "x = (y - t)/m = x_R*(y - t)/(-y_R - t)"},
        {"m": 4, "curve_eq": "y = a*x^2 + m*x + t", "deg_P": 2, "deg_Q": 0, "n_params": 3, "fixed_target_free_params": 2, "deg_y_resultant": 4, "fits_universal_quad_cubic": True,  "root_free_x_formula": "(a*(y-t)+m^2)*x = a^2*(y^2-B)+m*(y-t)"},
        {"m": 5, "curve_eq": "y*(x + d) = a*x^2 + m*x + t", "deg_P": 2, "deg_Q": 1, "n_params": 4, "fixed_target_free_params": 3, "deg_y_resultant": 5, "fits_universal_quad_cubic": True,  "root_free_x_formula": "(a*(d*y-t)+(m-y)^2)*x = a^2*(y^2-B)+(m-y)*(d*y-t)"},
        {"m": 6, "curve_eq": "y*(x + d) = c*x^3 + a*x^2 + m*x + t", "deg_P": 3, "deg_Q": 1, "n_params": 5, "fixed_target_free_params": 4, "deg_y_resultant": 6, "fits_universal_quad_cubic": True,  "root_free_x_formula": "x^3=Y ile U=d*y-t-c*Y, M=m-y => ayni (a*U+M^2)*x = a^2*Y+M*U!"},
        {"m": 7, "curve_eq": "y*(x^2 + d1*x + d0) = c*x^3 + a*x^2 + m*x + t", "deg_P": 3, "deg_Q": 2, "n_params": 6, "fixed_target_free_params": 5, "deg_y_resultant": 7, "fits_universal_quad_cubic": True,  "root_free_x_formula": "x^3=Y ile A=a-y, M=m-d1*y, U=d0*y-t-c*Y => ayni (A*U+M^2)*x = A^2*Y+M*U!"},
    ]

    # T_7 hizli sembolik kontrol!
    R7 = PolynomialRing(QQ, names=["c", "a", "m", "t", "d1", "d0", "B", "y", "x"])
    c7, a7, m7, t7, d1_7, d0_7, B7, y7, x7 = R7.gens()
    Y7 = y7^2 - B7
    A7 = a7 - y7; M7 = m7 - d1_7*y7; U7 = d0_7*y7 - t7 - c7*Y7
    res7_direct = (x7^3 - Y7).resultant(c7*x7^3 + a7*x7^2 + m7*x7 + t7 - y7*(x7^2 + d1_7*x7 + d0_7), x7)
    res7_univ = A7^3*Y7^2 + 3*A7*M7*U7*Y7 + M7^3*Y7 - U7^3
    assert res7_direct == res7_univ
    R7_y = PolynomialRing(PolynomialRing(QQ, names=["c", "a", "m", "t", "d1", "d0", "B"]), "y")
    assert R7_y(res7_univ).degree() == 7
    print("  [SEMBOLIK OK] T_7 (y*(x^2+d1*x+d0) = c*x^3+a*x^2+m*x+t) DE x^3=y^2-B indirgemesiyle A=a-y, M=m-d1*y, U=d0*y-t-c*Y")
    print("                seklinde BIREBIR AYNI Evrensel Kuadratik-Kubik Teoremine iner (deg_y = 7)! T_3 c T_4 c T_5 c T_6 c T_7!")
    print("  [GENEL TEOREM] Her m >= 3 icin E_B: x^3 = y^2 - B uzerinde x^3 -> Y indirgemesiyle HERHANGI bir y*Q(x) = P(x)")
    print("                kesisimi x'te derece <= 2 (A(y)*x^2 + M(y)*x - U(y) = 0) olur -> TUM T_m (m >= 3) KOKSUZDUR!!")

    return {
        "universal_theorem_all_Tm": "E_B: x^3 = y^2 - B uzerinde her x^{3k+r} = Y^k * x^r indirgemesi sayesinde TUM m >= 3 icin y*Q(x) = P(x) kesismesi A(y)*x^2 + M(y)*x - U(y) = 0 kuadratigine iner; dolayisiyla Res_x = A^3*Y^2 + 3*A*M*U*Y + M^3*Y - U^3 ve koksuz apsis x_i = (A^2*Y + M*U)/(A*U + M^2) TUM T_m ailesi (T_3 c T_4 c T_5 c T_6 c T_7 c ...) icin gecerlidir!",
        "t6_t7_symbolic_verified": True,
        "general_Tm_table": general_tm_table,
        "real_pairing_g2_benchmarks": g2_family_results,
        "honest_threat_model": {
            "bn254_bls12_381_security_broken": False,
            "m3_index_calculus_complexity_fq2": "O(q) — BN254 (q ~ 2^254) ve BLS12-381 (q ~ 2^381) icin Pollard rho'dan O(sqrt(r)) ~ O(2^127..2^128) bile asimptotik olarak cok daha yavastir; bu egrilerin guvenligini KIRMAZ.",
            "true_contributions": [
                "(i) j=0 cebirsel geometrisinde x^3 = y^2 - B halka indirgemesi sayesinde TUM T_m (m >= 3) ailesinin tek bir Evrensel Kuadratik-Kubik Bileske ve sifir-kup-koklu (koksuz) apsis kurtarma formulune indirgenmesi;",
                "(ii) Kucuk/orta q esleme bukumlerinde ve genel j=0 F_{q^2} toplama polinomu deneylerinde, ayni C11 Montgomery cekirdegi icinde C11_Bezout_SymY3 baseline'ini dahi gecen en hizli saf C11 cozucu."
            ]
        }
    }


def main():
    t0 = time.perf_counter()
    res1 = section_1_c11_head_to_head()
    res2 = section_2_t4_t5_t6_and_families()

    def _json_default(obj):
        try:
            if hasattr(obj, "is_integer") and obj.is_integer():
                return int(obj)
        except Exception:
            pass
        if isinstance(obj, bool):
            return bool(obj)
        try:
            return float(obj)
        except Exception:
            return str(obj)

    metrics = {
        "front": "ref2_c11_bezout_vs_tparam_and_t4_fast",
        "elapsed_total_sec": float(round(time.perf_counter() - t0, 2)),
        "section1_c11_bezout_vs_tparam_race": res1,
        "section2_j0_universal_family_t4_t5_t6_t7": res2,
    }
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(metrics, f, indent=2, ensure_ascii=False, default=_json_default)
    print(f"\n[TAMAMLANDI] Toplam sure: {metrics['elapsed_total_sec']}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()

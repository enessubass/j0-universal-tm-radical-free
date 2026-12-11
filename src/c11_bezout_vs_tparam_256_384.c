/*
 * c11_bezout_vs_tparam_256_384.c
 *
 * Hakem-Zirhli Saf C11 Basa Bas Yarisi:
 *   Motor 1 (Adil C11 Baseline): C11_Bezout_SymY3
 *     - T_3(s, p; y_R) = 0'in F_{q^2} reel/sanal bilesenleri (H_0 deg-3 in p, H_1 deg-2 in p)
 *     - Bolmesiz simetrik 3x3 Bezout determinanti -> derece-9 tek-degiskenli R_SymY(s)
 *     - Ortak C11 Cantor-Zassenhaus + 2N-limb lazy reduction ile F_q kok bulma
 *     - Frobenius+Norm+Karatsuba optimize F_{q^2} kup-kok (1-cbrt akilli mod: x_1=(y_1^2-B')^{1/3},
 *       P_2 = R - (w^j x_1, y_1)) ile x_i kurtarma
 *
 *   Motor 2 (Bizim Yontem): C11_TParam_RadicalFree
 *     - Lineer s-elemesi (s = -6 t_0 t_1 / y_{R,1})
 *     - Ayni bolmesiz simetrik 3x3 Bezout determinanti -> derece-9 tek-degiskenli R_t(t_1)
 *     - Birebir ayni C11 Cantor-Zassenhaus ile F_q kok bulma
 *     - Koksuz x_i = x_R * (y_i - t) / (-y_R - t) kurtarma (1 ters alma, 0 kup-kok!)
 *
 * Desteklenen gercek egriler:
 *   - 64-bit  (1-limb CIOS Montgomery)
 *   - 128-bit (2-limb CIOS Montgomery)
 *   - 254-bit BN254 G_2      (4-limb CIOS Montgomery, E': y^2 = x^3 + 3/(9+u))
 *   - 381-bit BLS12-381 G_2  (6-limb CIOS Montgomery, E': y^2 = x^3 + 4(1+u))
 *
 * Derleme:
 *   /usr/bin/clang -O3 -mcpu=apple-m1 -std=c11 -Wall -Wextra -Werror \
 *       -o c11_bezout_vs_tparam_256_384 c11_bezout_vs_tparam_256_384.c
 *
 * Kullanim:
 *   ./c11_bezout_vs_tparam_256_384 <targets_hex.tsv> [bench_reps] [xrec_reps] [dump_sols:0|1]
 */

#define _POSIX_C_SOURCE 199309L

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t u64;
typedef __uint128_t u128;

/* ------------------ Genel Yardimcilar (Hex <-> Limbs) ------------------ */

static int parse_hex_limbs(const char *s, u64 *limbs, int max_limbs) {
    memset(limbs, 0, (size_t)max_limbs * sizeof(u64));
    while (*s && isspace((unsigned char)*s)) s++;
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) s += 2;
    size_t len = strlen(s);
    while (len > 0 && isspace((unsigned char)s[len - 1])) len--;
    if (len == 0) return 0;

    int bitpos = 0;
    for (size_t i = len; i > 0; i--) {
        char c = s[i - 1];
        u64 val;
        if (c >= '0' && c <= '9') val = (u64)(c - '0');
        else if (c >= 'a' && c <= 'f') val = (u64)(c - 'a' + 10);
        else if (c >= 'A' && c <= 'F') val = (u64)(c - 'A' + 10);
        else return 0;
        int limb_idx = bitpos / 64;
        int shift = bitpos % 64;
        if (limb_idx >= max_limbs) {
            if (val != 0) return 0;
        } else {
            limbs[limb_idx] |= (val << shift);
        }
        bitpos += 4;
    }
    return 1;
}

static void print_hex_limbs(const u64 *limbs, int nlimbs) {
    int top = nlimbs - 1;
    while (top > 0 && limbs[top] == 0) top--;
    printf("%llx", (unsigned long long)limbs[top]);
    for (int i = top - 1; i >= 0; i--) {
        printf("%016llx", (unsigned long long)limbs[i]);
    }
}

static int effective_limbs(const u64 *limbs, int max_limbs) {
    int top = max_limbs - 1;
    while (top > 0 && limbs[top] == 0) top--;
    return top + 1;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* ============================================================================
 * COK-LIMBLI CIOS MONTGOMERY + POLINOM + BEZOUT SYMY3 vs T-PARAM SABLONU
 *   N = 1 (64b), N = 2 (128b), N = 4 (256b BN254), N = 6 (384b BLS12-381)
 * ============================================================================ */

#define MAX_DEG 20

#define DEFINE_RACE_ENGINE(SFX, N)                                                              \
                                                                                                \
typedef struct { u64 v[N]; } Fe_##SFX;                                                          \
                                                                                                \
typedef struct {                                                                                \
    Fe_##SFX p;            /* tek asal modul */                                                 \
    Fe_##SFX p_minus2;     /* p - 2 */                                                          \
    Fe_##SFX p_half;       /* (p - 1) / 2 */                                                    \
    Fe_##SFX p_qtr;        /* (p + 1) / 4 (p == 3 mod 4) */                                     \
    Fe_##SFX r_mod;        /* R mod p (= Mont 1) */                                             \
    Fe_##SFX r2_mod;       /* R^2 mod p */                                                      \
    Fe_##SFX inv2_m;       /* 2^{-1} in Mont */                                                 \
    Fe_##SFX three_m;      /* 3 in Mont */                                                      \
    Fe_##SFX four_m;       /* 4 in Mont */                                                      \
    Fe_##SFX six_m;        /* 6 in Mont */                                                      \
    Fe_##SFX nine_m;       /* 9 in Mont */                                                      \
    Fe_##SFX eighteen_m;   /* 18 in Mont */                                                     \
    Fe_##SFX twenty7_m;    /* 27 in Mont */                                                     \
    Fe_##SFX fifty4_m;     /* 54 in Mont */                                                     \
    Fe_##SFX eighty1_m;    /* 81 in Mont */                                                     \
    Fe_##SFX delta_m;      /* delta in Mont */                                                  \
    /* Frobenius + Norm F_{q^2} kup-kok sabitleri (p == 1 mod 3) */                             \
    int v3;                /* v_3(p - 1) >= 1 */                                                \
    Fe_##SFX m_exp;        /* m = (p - 1) / 3^{v3} */                                           \
    Fe_##SFX m1_exp;       /* (m-1)/3 veya (2m-1)/3 */                                          \
    Fe_##SFX k0_exp;       /* (p + 2) / 3 */                                                    \
    Fe_##SFX omega_m;      /* primitive 3rd root of unity in F_q (Mont) */                      \
    Fe_##SFX omega2_m;     /* omega^2 in Mont */                                                \
    Fe_##SFX zeta_m;       /* primitive 3^{v3}-th root of unity in F_q (Mont) */                \
    Fe_##SFX zeta_inv_m;   /* zeta^{-1} in Mont */                                              \
    Fe_##SFX zeta_inv2_m;  /* zeta^{-2} in Mont */                                              \
    u64 n0_inv;            /* -p[0]^{-1} mod 2^64 */                                            \
    int p_mod4_eq3;                                                                             \
    int delta_is_neg1;                                                                          \
    int has_lazy;                                                                               \
} Ctx_##SFX;                                                                                    \
                                                                                                \
static inline int fe_is_zero_##SFX(const Fe_##SFX *a) {                                         \
    u64 acc = 0;                                                                                \
    for (int i = 0; i < N; i++) acc |= a->v[i];                                                 \
    return acc == 0;                                                                            \
}                                                                                               \
                                                                                                \
static inline int fe_eq_##SFX(const Fe_##SFX *a, const Fe_##SFX *b) {                           \
    u64 diff = 0;                                                                               \
    for (int i = 0; i < N; i++) diff |= (a->v[i] ^ b->v[i]);                                    \
    return diff == 0;                                                                           \
}                                                                                               \
                                                                                                \
static inline int fe_cmp_##SFX(const Fe_##SFX *a, const Fe_##SFX *b) {                          \
    for (int i = N - 1; i >= 0; i--) {                                                          \
        if (a->v[i] < b->v[i]) return -1;                                                       \
        if (a->v[i] > b->v[i]) return 1;                                                        \
    }                                                                                           \
    return 0;                                                                                   \
}                                                                                               \
                                                                                                \
static inline Fe_##SFX fe_zero_##SFX(void) {                                                    \
    Fe_##SFX r;                                                                                 \
    for (int i = 0; i < N; i++) r.v[i] = 0;                                                     \
    return r;                                                                                   \
}                                                                                               \
                                                                                                \
static inline Fe_##SFX fp_add_##SFX(Fe_##SFX a, Fe_##SFX b, const Ctx_##SFX *ctx) {             \
    Fe_##SFX r;                                                                                 \
    u128 carry = 0;                                                                             \
    for (int i = 0; i < N; i++) {                                                               \
        u128 s = (u128)a.v[i] + b.v[i] + carry;                                                 \
        r.v[i] = (u64)s;                                                                        \
        carry = s >> 64;                                                                        \
    }                                                                                           \
    if (carry || fe_cmp_##SFX(&r, &ctx->p) >= 0) {                                              \
        u64 borrow = 0;                                                                         \
        for (int i = 0; i < N; i++) {                                                           \
            u128 sub = (u128)ctx->p.v[i] + borrow;                                              \
            u64 ai = r.v[i];                                                                    \
            r.v[i] = (u64)((u128)ai - sub);                                                     \
            borrow = ((u128)ai < sub) ? 1 : 0;                                                  \
        }                                                                                       \
    }                                                                                           \
    return r;                                                                                   \
}                                                                                               \
                                                                                                \
static inline Fe_##SFX fp_sub_##SFX(Fe_##SFX a, Fe_##SFX b, const Ctx_##SFX *ctx) {             \
    Fe_##SFX r;                                                                                 \
    u64 borrow = 0;                                                                             \
    for (int i = 0; i < N; i++) {                                                               \
        u128 sub = (u128)b.v[i] + borrow;                                                       \
        u64 ai = a.v[i];                                                                        \
        r.v[i] = (u64)((u128)ai - sub);                                                         \
        borrow = ((u128)ai < sub) ? 1 : 0;                                                      \
    }                                                                                           \
    if (borrow) {                                                                               \
        u128 carry = 0;                                                                         \
        for (int i = 0; i < N; i++) {                                                           \
            u128 s = (u128)r.v[i] + ctx->p.v[i] + carry;                                        \
            r.v[i] = (u64)s;                                                                    \
            carry = s >> 64;                                                                    \
        }                                                                                       \
    }                                                                                           \
    return r;                                                                                   \
}                                                                                               \
                                                                                                \
static inline Fe_##SFX fp_neg_##SFX(Fe_##SFX a, const Ctx_##SFX *ctx) {                         \
    if (fe_is_zero_##SFX(&a)) return a;                                                         \
    return fp_sub_##SFX(ctx->p, a, ctx);                                                        \
}                                                                                               \
                                                                                                \
/* CIOS Montgomery Carpimi */                                                                   \
static inline Fe_##SFX fp_mul_##SFX(Fe_##SFX a, Fe_##SFX b, const Ctx_##SFX *ctx) {             \
    u64 t[N + 2];                                                                               \
    for (int i = 0; i < N + 2; i++) t[i] = 0;                                                   \
    for (int i = 0; i < N; i++) {                                                               \
        u64 ai = a.v[i];                                                                        \
        u128 carry = 0;                                                                         \
        for (int j = 0; j < N; j++) {                                                           \
            u128 prod = (u128)ai * b.v[j] + t[j] + carry;                                       \
            t[j] = (u64)prod;                                                                   \
            carry = prod >> 64;                                                                 \
        }                                                                                       \
        u128 sum = (u128)t[N] + carry;                                                          \
        t[N] = (u64)sum;                                                                        \
        t[N + 1] = (u64)(sum >> 64);                                                            \
                                                                                                \
        u64 m = t[0] * ctx->n0_inv;                                                             \
        u128 prod0 = (u128)m * ctx->p.v[0] + t[0];                                              \
        carry = prod0 >> 64;                                                                    \
        for (int j = 1; j < N; j++) {                                                           \
            u128 prod = (u128)m * ctx->p.v[j] + t[j] + carry;                                   \
            t[j - 1] = (u64)prod;                                                               \
            carry = prod >> 64;                                                                 \
        }                                                                                       \
        sum = (u128)t[N] + carry;                                                               \
        t[N - 1] = (u64)sum;                                                                    \
        t[N] = t[N + 1] + (u64)(sum >> 64);                                                     \
        t[N + 1] = 0;                                                                           \
    }                                                                                           \
    Fe_##SFX r;                                                                                 \
    for (int i = 0; i < N; i++) r.v[i] = t[i];                                                  \
    if (t[N] || fe_cmp_##SFX(&r, &ctx->p) >= 0) {                                               \
        u64 borrow = 0;                                                                         \
        for (int i = 0; i < N; i++) {                                                           \
            u128 sub = (u128)ctx->p.v[i] + borrow;                                              \
            u64 ri = r.v[i];                                                                    \
            r.v[i] = (u64)((u128)ri - sub);                                                     \
            borrow = ((u128)ri < sub) ? 1 : 0;                                                  \
        }                                                                                       \
    }                                                                                           \
    return r;                                                                                   \
}                                                                                               \
                                                                                                \
static inline Fe_##SFX fp_to_mont_##SFX(Fe_##SFX a, const Ctx_##SFX *ctx) {                     \
    return fp_mul_##SFX(a, ctx->r2_mod, ctx);                                                   \
}                                                                                               \
                                                                                                \
static inline Fe_##SFX fp_from_mont_##SFX(Fe_##SFX a, const Ctx_##SFX *ctx) {                   \
    Fe_##SFX one = fe_zero_##SFX();                                                             \
    one.v[0] = 1;                                                                               \
    return fp_mul_##SFX(a, one, ctx);                                                           \
}                                                                                               \
                                                                                                \
static inline void fe_shr1_##SFX(Fe_##SFX *a) {                                                 \
    for (int i = 0; i < N - 1; i++) {                                                           \
        a->v[i] = (a->v[i] >> 1) | (a->v[i + 1] << 63);                                         \
    }                                                                                           \
    a->v[N - 1] >>= 1;                                                                          \
}                                                                                               \
                                                                                                \
static inline u64 fe_div_u64_##SFX(const Fe_##SFX *a, u64 d, Fe_##SFX *q_out) {                 \
    Fe_##SFX q = fe_zero_##SFX();                                                               \
    u128 rem = 0;                                                                               \
    for (int i = N - 1; i >= 0; i--) {                                                          \
        u128 cur = (rem << 64) | a->v[i];                                                       \
        q.v[i] = (u64)(cur / d);                                                                \
        rem = cur % d;                                                                          \
    }                                                                                           \
    if (q_out) *q_out = q;                                                                      \
    return (u64)rem;                                                                            \
}                                                                                               \
                                                                                                \
static inline int fe_highest_bit_##SFX(const Fe_##SFX *a) {                                     \
    for (int i = N - 1; i >= 0; i--) {                                                          \
        if (a->v[i] != 0) {                                                                     \
            return i * 64 + (63 - __builtin_clzll(a->v[i]));                                    \
        }                                                                                       \
    }                                                                                           \
    return -1;                                                                                  \
}                                                                                               \
                                                                                                \
static inline int fe_get_bit_##SFX(const Fe_##SFX *a, int b) {                                  \
    return (int)((a->v[b >> 6] >> (b & 63)) & 1ULL);                                            \
}                                                                                               \
                                                                                                \
static Fe_##SFX fp_pow_##SFX(Fe_##SFX base, const Fe_##SFX *exp, const Ctx_##SFX *ctx) {        \
    Fe_##SFX res = ctx->r_mod;                                                                  \
    int hb = fe_highest_bit_##SFX(exp);                                                         \
    for (int b = hb; b >= 0; b--) {                                                             \
        res = fp_mul_##SFX(res, res, ctx);                                                      \
        if (fe_get_bit_##SFX(exp, b)) {                                                         \
            res = fp_mul_##SFX(res, base, ctx);                                                 \
        }                                                                                       \
    }                                                                                           \
    return res;                                                                                 \
}                                                                                               \
                                                                                                \
static Fe_##SFX fp_inv_##SFX(Fe_##SFX a_mont, const Ctx_##SFX *ctx) {                           \
    if (fe_is_zero_##SFX(&a_mont)) return fe_zero_##SFX();                                      \
    Fe_##SFX u = a_mont;                                                                        \
    Fe_##SFX v = ctx->p;                                                                        \
    Fe_##SFX x1 = ctx->r2_mod;                                                                  \
    Fe_##SFX x2 = fe_zero_##SFX();                                                              \
    Fe_##SFX one = fe_zero_##SFX(); one.v[0] = 1;                                               \
    while (!fe_eq_##SFX(&u, &one) && !fe_eq_##SFX(&v, &one)) {                                  \
        while ((u.v[0] & 1ULL) == 0) {                                                          \
            fe_shr1_##SFX(&u);                                                                  \
            if ((x1.v[0] & 1ULL) == 0) {                                                        \
                fe_shr1_##SFX(&x1);                                                             \
            } else {                                                                            \
                u128 carry = 0;                                                                 \
                for (int i = 0; i < N; i++) {                                                   \
                    u128 s = (u128)x1.v[i] + ctx->p.v[i] + carry;                               \
                    x1.v[i] = (u64)s;                                                           \
                    carry = s >> 64;                                                            \
                }                                                                               \
                fe_shr1_##SFX(&x1);                                                             \
                if (carry) x1.v[N - 1] |= (1ULL << 63);                                         \
            }                                                                                   \
        }                                                                                       \
        while ((v.v[0] & 1ULL) == 0) {                                                          \
            fe_shr1_##SFX(&v);                                                                  \
            if ((x2.v[0] & 1ULL) == 0) {                                                        \
                fe_shr1_##SFX(&x2);                                                             \
            } else {                                                                            \
                u128 carry = 0;                                                                 \
                for (int i = 0; i < N; i++) {                                                   \
                    u128 s = (u128)x2.v[i] + ctx->p.v[i] + carry;                               \
                    x2.v[i] = (u64)s;                                                           \
                    carry = s >> 64;                                                            \
                }                                                                               \
                fe_shr1_##SFX(&x2);                                                             \
                if (carry) x2.v[N - 1] |= (1ULL << 63);                                         \
            }                                                                                   \
        }                                                                                       \
        if (fe_cmp_##SFX(&u, &v) >= 0) {                                                        \
            u64 bw = 0;                                                                         \
            for (int i = 0; i < N; i++) {                                                       \
                u128 sub = (u128)v.v[i] + bw;                                                   \
                u64 ui = u.v[i];                                                                \
                u.v[i] = (u64)((u128)ui - sub);                                                 \
                bw = ((u128)ui < sub) ? 1 : 0;                                                  \
            }                                                                                   \
            x1 = fp_sub_##SFX(x1, x2, ctx);                                                     \
        } else {                                                                                \
            u64 bw = 0;                                                                         \
            for (int i = 0; i < N; i++) {                                                       \
                u128 sub = (u128)u.v[i] + bw;                                                   \
                u64 vi = v.v[i];                                                                \
                v.v[i] = (u64)((u128)vi - sub);                                                 \
                bw = ((u128)vi < sub) ? 1 : 0;                                                  \
            }                                                                                   \
            x2 = fp_sub_##SFX(x2, x1, ctx);                                                     \
        }                                                                                       \
    }                                                                                           \
    return fe_eq_##SFX(&u, &one) ? x1 : x2;                                                     \
}                                                                                               \
                                                                                                \
static int fp_sqrt_##SFX(Fe_##SFX a, const Ctx_##SFX *ctx, Fe_##SFX *out) {                     \
    if (fe_is_zero_##SFX(&a)) {                                                                 \
        *out = fe_zero_##SFX();                                                                 \
        return 1;                                                                               \
    }                                                                                           \
    if (ctx->p_mod4_eq3) {                                                                      \
        Fe_##SFX r = fp_pow_##SFX(a, &ctx->p_qtr, ctx);                                         \
        Fe_##SFX r2 = fp_mul_##SFX(r, r, ctx);                                                  \
        if (fe_eq_##SFX(&r2, &a)) {                                                             \
            *out = r;                                                                           \
            return 1;                                                                           \
        }                                                                                       \
        return 0;                                                                               \
    }                                                                                           \
    Fe_##SFX leg = fp_pow_##SFX(a, &ctx->p_half, ctx);                                          \
    if (!fe_eq_##SFX(&leg, &ctx->r_mod)) return 0;                                              \
    Fe_##SFX d = ctx->p; d.v[0] -= 1;                                                           \
    int s = 0;                                                                                  \
    while ((d.v[0] & 1ULL) == 0) { fe_shr1_##SFX(&d); s++; }                                    \
    Fe_##SFX d1 = d;                                                                            \
    u128 carry = 1;                                                                             \
    for (int i = 0; i < N; i++) {                                                               \
        u128 sm = (u128)d1.v[i] + carry; d1.v[i] = (u64)sm; carry = sm >> 64;                   \
    }                                                                                           \
    fe_shr1_##SFX(&d1);                                                                         \
    Fe_##SFX neg1 = fp_neg_##SFX(ctx->r_mod, ctx);                                              \
    Fe_##SFX z_m = fp_add_##SFX(ctx->r_mod, ctx->r_mod, ctx);                                   \
    while (!fe_eq_##SFX(&leg, &neg1)) {                                                         \
        leg = fp_pow_##SFX(z_m, &ctx->p_half, ctx);                                             \
        if (fe_eq_##SFX(&leg, &neg1)) break;                                                    \
        z_m = fp_add_##SFX(z_m, ctx->r_mod, ctx);                                               \
    }                                                                                           \
    int m = s;                                                                                  \
    Fe_##SFX c = fp_pow_##SFX(z_m, &d, ctx);                                                    \
    Fe_##SFX t = fp_pow_##SFX(a, &d, ctx);                                                      \
    Fe_##SFX r = fp_pow_##SFX(a, &d1, ctx);                                                     \
    while (!fe_eq_##SFX(&t, &ctx->r_mod)) {                                                     \
        int i = 1;                                                                              \
        Fe_##SFX t2 = fp_mul_##SFX(t, t, ctx);                                                  \
        while (!fe_eq_##SFX(&t2, &ctx->r_mod)) {                                                \
            t2 = fp_mul_##SFX(t2, t2, ctx); i++;                                                \
        }                                                                                       \
        Fe_##SFX b = c;                                                                         \
        for (int k = 0; k < m - i - 1; k++) b = fp_mul_##SFX(b, b, ctx);                        \
        m = i;                                                                                  \
        c = fp_mul_##SFX(b, b, ctx);                                                            \
        t = fp_mul_##SFX(t, c, ctx);                                                            \
        r = fp_mul_##SFX(r, b, ctx);                                                            \
    }                                                                                           \
    *out = r;                                                                                   \
    return 1;                                                                                   \
}                                                                                               \
                                                                                                \
static void ctx_init_##SFX(Ctx_##SFX *ctx, const u64 *p_limbs, const u64 *delta_limbs) {        \
    memset(ctx, 0, sizeof(*ctx));                                                               \
    for (int i = 0; i < N; i++) ctx->p.v[i] = p_limbs[i];                                       \
    u64 inv = 1;                                                                                \
    for (int i = 0; i < 6; i++) inv *= (2ULL - ctx->p.v[0] * inv);                              \
    ctx->n0_inv = (u64)(0ULL - inv);                                                            \
    ctx->p_mod4_eq3 = ((ctx->p.v[0] & 3ULL) == 3ULL);                                           \
    ctx->has_lazy = (ctx->p.v[N - 1] < 0x3D00000000000000ULL);                                  \
    ctx->p_minus2 = ctx->p;                                                                     \
    {                                                                                           \
        u64 bw = 2;                                                                             \
        for (int i = 0; i < N; i++) {                                                           \
            u64 pi = ctx->p_minus2.v[i];                                                        \
            ctx->p_minus2.v[i] = pi - bw;                                                       \
            bw = (pi < bw) ? 1 : 0;                                                             \
        }                                                                                       \
    }                                                                                           \
    ctx->p_half = ctx->p;                                                                       \
    ctx->p_half.v[0] -= 1;                                                                      \
    fe_shr1_##SFX(&ctx->p_half);                                                                \
    ctx->p_qtr = ctx->p;                                                                        \
    if (ctx->p_mod4_eq3) {                                                                      \
        u128 c = 1;                                                                             \
        for (int i = 0; i < N; i++) {                                                           \
            u128 sm = (u128)ctx->p_qtr.v[i] + c;                                                \
            ctx->p_qtr.v[i] = (u64)sm; c = sm >> 64;                                            \
        }                                                                                       \
        fe_shr1_##SFX(&ctx->p_qtr);                                                             \
        if (c) ctx->p_qtr.v[N - 1] |= (1ULL << 63);                                             \
        fe_shr1_##SFX(&ctx->p_qtr);                                                             \
    }                                                                                           \
    Fe_##SFX cur = fe_zero_##SFX();                                                             \
    cur.v[0] = 1;                                                                               \
    for (int b = 0; b < 64 * N; b++) cur = fp_add_##SFX(cur, cur, ctx);                         \
    ctx->r_mod = cur;                                                                           \
    for (int b = 0; b < 64 * N; b++) cur = fp_add_##SFX(cur, cur, ctx);                         \
    ctx->r2_mod = cur;                                                                          \
    Fe_##SFX two_m = fp_add_##SFX(ctx->r_mod, ctx->r_mod, ctx);                                 \
    ctx->three_m = fp_add_##SFX(two_m, ctx->r_mod, ctx);                                        \
    ctx->four_m = fp_add_##SFX(two_m, two_m, ctx);                                              \
    ctx->six_m = fp_add_##SFX(ctx->three_m, ctx->three_m, ctx);                                 \
    ctx->nine_m = fp_add_##SFX(ctx->six_m, ctx->three_m, ctx);                                  \
    ctx->eighteen_m = fp_add_##SFX(ctx->nine_m, ctx->nine_m, ctx);                              \
    ctx->twenty7_m = fp_add_##SFX(ctx->eighteen_m, ctx->nine_m, ctx);                           \
    ctx->fifty4_m = fp_add_##SFX(ctx->twenty7_m, ctx->twenty7_m, ctx);                          \
    ctx->eighty1_m = fp_add_##SFX(ctx->fifty4_m, ctx->twenty7_m, ctx);                          \
    ctx->inv2_m = fp_inv_##SFX(two_m, ctx);                                                     \
    Fe_##SFX d_raw = fe_zero_##SFX();                                                           \
    for (int i = 0; i < N; i++) d_raw.v[i] = delta_limbs[i];                                    \
    ctx->delta_m = fp_to_mont_##SFX(d_raw, ctx);                                                \
    Fe_##SFX neg1_m = fp_neg_##SFX(ctx->r_mod, ctx);                                            \
    ctx->delta_is_neg1 = fe_eq_##SFX(&ctx->delta_m, &neg1_m);                                   \
                                                                                                \
    /* Frobenius + Norm F_{q^2} kup-kok parametreleri (p == 1 mod 3) */                         \
    Fe_##SFX pm1 = ctx->p; pm1.v[0] -= 1;                                                       \
    Fe_##SFX e3;                                                                                \
    fe_div_u64_##SFX(&pm1, 3, &e3);                                                             \
    Fe_##SFX m_cur = pm1;                                                                       \
    int v3 = 0;                                                                                 \
    for (;;) {                                                                                  \
        Fe_##SFX q_tmp;                                                                         \
        u64 r3 = fe_div_u64_##SFX(&m_cur, 3, &q_tmp);                                           \
        if (r3 != 0) break;                                                                     \
        m_cur = q_tmp;                                                                          \
        v3++;                                                                                   \
    }                                                                                           \
    ctx->v3 = v3;                                                                               \
    ctx->m_exp = m_cur;                                                                         \
    /* k0 = (p + 2) / 3 */                                                                      \
    Fe_##SFX pp2 = ctx->p;                                                                      \
    {                                                                                           \
        u128 c = 2;                                                                             \
        for (int i = 0; i < N; i++) {                                                           \
            u128 sm = (u128)pp2.v[i] + c; pp2.v[i] = (u64)sm; c = sm >> 64;                     \
        }                                                                                       \
    }                                                                                           \
    fe_div_u64_##SFX(&pp2, 3, &ctx->k0_exp);                                                    \
    /* m1 = (m - 1)/3 if m%3==1 else (2m - 1)/3 */                                              \
    u64 m_mod3 = fe_div_u64_##SFX(&m_cur, 3, NULL);                                             \
    if (m_mod3 == 1) {                                                                          \
        Fe_##SFX mm1 = m_cur;                                                                   \
        u64 bw = 1;                                                                             \
        for (int i = 0; i < N; i++) {                                                           \
            u64 xi = mm1.v[i]; mm1.v[i] = xi - bw; bw = (xi < bw) ? 1 : 0;                      \
        }                                                                                       \
        fe_div_u64_##SFX(&mm1, 3, &ctx->m1_exp);                                                \
    } else {                                                                                    \
        Fe_##SFX twom = fe_zero_##SFX();                                                        \
        u128 c = 0;                                                                             \
        for (int i = 0; i < N; i++) {                                                           \
            u128 sm = (u128)m_cur.v[i] + m_cur.v[i] + c;                                        \
            twom.v[i] = (u64)sm; c = sm >> 64;                                                  \
        }                                                                                       \
        u64 bw = 1;                                                                             \
        for (int i = 0; i < N; i++) {                                                           \
            u64 xi = twom.v[i]; twom.v[i] = xi - bw; bw = (xi < bw) ? 1 : 0;                    \
        }                                                                                       \
        fe_div_u64_##SFX(&twom, 3, &ctx->m1_exp);                                               \
    }                                                                                           \
    /* Ilkel 3^{v3}-uncu birlik koku zeta ve 3-uncu birlik koku omega */                        \
    Fe_##SFX g_m = two_m;                                                                       \
    for (;;) {                                                                                  \
        Fe_##SFX pw = fp_pow_##SFX(g_m, &e3, ctx);                                              \
        if (!fe_eq_##SFX(&pw, &ctx->r_mod)) break;                                              \
        g_m = fp_add_##SFX(g_m, ctx->r_mod, ctx);                                               \
    }                                                                                           \
    ctx->zeta_m = fp_pow_##SFX(g_m, &ctx->m_exp, ctx);                                          \
    Fe_##SFX om = ctx->zeta_m;                                                                  \
    for (int i = 0; i < v3 - 1; i++) {                                                          \
        Fe_##SFX om2 = fp_mul_##SFX(om, om, ctx);                                               \
        om = fp_mul_##SFX(om2, om, ctx);                                                        \
    }                                                                                           \
    ctx->omega_m = om;                                                                          \
    ctx->omega2_m = fp_mul_##SFX(om, om, ctx);                                                  \
    ctx->zeta_inv_m = fp_inv_##SFX(ctx->zeta_m, ctx);                                           \
    ctx->zeta_inv2_m = fp_mul_##SFX(ctx->zeta_inv_m, ctx->zeta_inv_m, ctx);                     \
}                                                                                               \
                                                                                                \
/* ------------------ F_{q^2} = F_q[u]/(u^2 - delta) (Karatsuba + 2-mul sqr) ------------------ */\
typedef struct { Fe_##SFX c0; Fe_##SFX c1; } Fq2_##SFX;                                         \
                                                                                                \
static inline Fq2_##SFX fq2_add_##SFX(Fq2_##SFX a, Fq2_##SFX b, const Ctx_##SFX *ctx) {         \
    Fq2_##SFX r = {fp_add_##SFX(a.c0, b.c0, ctx), fp_add_##SFX(a.c1, b.c1, ctx)};               \
    return r;                                                                                   \
}                                                                                               \
static inline Fq2_##SFX fq2_sub_##SFX(Fq2_##SFX a, Fq2_##SFX b, const Ctx_##SFX *ctx) {         \
    Fq2_##SFX r = {fp_sub_##SFX(a.c0, b.c0, ctx), fp_sub_##SFX(a.c1, b.c1, ctx)};               \
    return r;                                                                                   \
}                                                                                               \
static inline Fq2_##SFX fq2_neg_##SFX(Fq2_##SFX a, const Ctx_##SFX *ctx) {                      \
    Fq2_##SFX r = {fp_neg_##SFX(a.c0, ctx), fp_neg_##SFX(a.c1, ctx)};                           \
    return r;                                                                                   \
}                                                                                               \
static inline Fq2_##SFX fq2_scale_##SFX(Fq2_##SFX a, Fe_##SFX s, const Ctx_##SFX *ctx) {        \
    Fq2_##SFX r = {fp_mul_##SFX(a.c0, s, ctx), fp_mul_##SFX(a.c1, s, ctx)};                     \
    return r;                                                                                   \
}                                                                                               \
static inline Fq2_##SFX fq2_mul_##SFX(Fq2_##SFX a, Fq2_##SFX b, const Ctx_##SFX *ctx) {         \
    if (ctx->delta_is_neg1) {                                                                   \
        Fe_##SFX t0 = fp_mul_##SFX(a.c0, b.c0, ctx);                                            \
        Fe_##SFX t1 = fp_mul_##SFX(a.c1, b.c1, ctx);                                            \
        Fe_##SFX s0 = fp_add_##SFX(a.c0, a.c1, ctx);                                            \
        Fe_##SFX s1 = fp_add_##SFX(b.c0, b.c1, ctx);                                            \
        Fe_##SFX t2 = fp_mul_##SFX(s0, s1, ctx);                                                \
        Fe_##SFX c0 = fp_sub_##SFX(t0, t1, ctx);                                                \
        Fe_##SFX c1 = fp_sub_##SFX(fp_sub_##SFX(t2, t0, ctx), t1, ctx);                         \
        Fq2_##SFX r = {c0, c1};                                                                 \
        return r;                                                                               \
    }                                                                                           \
    Fe_##SFX t0 = fp_mul_##SFX(a.c0, b.c0, ctx);                                                \
    Fe_##SFX t1 = fp_mul_##SFX(a.c1, b.c1, ctx);                                                \
    Fe_##SFX c0 = fp_add_##SFX(t0, fp_mul_##SFX(ctx->delta_m, t1, ctx), ctx);                   \
    Fe_##SFX c1 = fp_add_##SFX(fp_mul_##SFX(a.c0, b.c1, ctx), fp_mul_##SFX(a.c1, b.c0, ctx), ctx); \
    Fq2_##SFX r = {c0, c1};                                                                     \
    return r;                                                                                   \
}                                                                                               \
static inline Fq2_##SFX fq2_sqr_##SFX(Fq2_##SFX a, const Ctx_##SFX *ctx) {                      \
    if (ctx->delta_is_neg1) {                                                                   \
        Fe_##SFX ab = fp_mul_##SFX(a.c0, a.c1, ctx);                                            \
        Fe_##SFX c0 = fp_mul_##SFX(fp_add_##SFX(a.c0, a.c1, ctx), fp_sub_##SFX(a.c0, a.c1, ctx), ctx); \
        Fe_##SFX c1 = fp_add_##SFX(ab, ab, ctx);                                                \
        Fq2_##SFX r = {c0, c1};                                                                 \
        return r;                                                                               \
    }                                                                                           \
    Fe_##SFX t0 = fp_mul_##SFX(a.c0, a.c0, ctx);                                                \
    Fe_##SFX t1 = fp_mul_##SFX(a.c1, a.c1, ctx);                                                \
    Fe_##SFX ab = fp_mul_##SFX(a.c0, a.c1, ctx);                                                \
    Fe_##SFX c0 = fp_add_##SFX(t0, fp_mul_##SFX(ctx->delta_m, t1, ctx), ctx);                   \
    Fe_##SFX c1 = fp_add_##SFX(ab, ab, ctx);                                                    \
    Fq2_##SFX r = {c0, c1};                                                                     \
    return r;                                                                                   \
}                                                                                               \
static inline Fe_##SFX fq2_norm_##SFX(Fq2_##SFX a, const Ctx_##SFX *ctx) {                      \
    Fe_##SFX n0 = fp_mul_##SFX(a.c0, a.c0, ctx);                                                \
    Fe_##SFX n1 = fp_mul_##SFX(a.c1, a.c1, ctx);                                                \
    if (ctx->delta_is_neg1) return fp_add_##SFX(n0, n1, ctx);                                   \
    return fp_sub_##SFX(n0, fp_mul_##SFX(ctx->delta_m, n1, ctx), ctx);                          \
}                                                                                               \
static inline int fq2_inv_##SFX(Fq2_##SFX a, const Ctx_##SFX *ctx, Fq2_##SFX *out) {            \
    Fe_##SFX norm = fq2_norm_##SFX(a, ctx);                                                     \
    if (fe_is_zero_##SFX(&norm)) return 0;                                                      \
    Fe_##SFX inv_n = fp_inv_##SFX(norm, ctx);                                                   \
    out->c0 = fp_mul_##SFX(a.c0, inv_n, ctx);                                                   \
    out->c1 = fp_mul_##SFX(fp_neg_##SFX(a.c1, ctx), inv_n, ctx);                                \
    return 1;                                                                                   \
}                                                                                               \
static inline int fq2_eq_##SFX(Fq2_##SFX a, Fq2_##SFX b) {                                      \
    return fe_eq_##SFX(&a.c0, &b.c0) && fe_eq_##SFX(&a.c1, &b.c1);                              \
}                                                                                               \
static inline int fq2_is_zero_##SFX(Fq2_##SFX a) {                                              \
    return fe_is_zero_##SFX(&a.c0) && fe_is_zero_##SFX(&a.c1);                                  \
}                                                                                               \
static Fq2_##SFX fq2_pow_##SFX(Fq2_##SFX base, const Fe_##SFX *exp, const Ctx_##SFX *ctx) {     \
    Fq2_##SFX res = {ctx->r_mod, fe_zero_##SFX()};                                              \
    int hb = fe_highest_bit_##SFX(exp);                                                         \
    for (int b = hb; b >= 0; b--) {                                                             \
        res = fq2_sqr_##SFX(res, ctx);                                                          \
        if (fe_get_bit_##SFX(exp, b)) {                                                         \
            res = fq2_mul_##SFX(res, base, ctx);                                                \
        }                                                                                       \
    }                                                                                           \
    return res;                                                                                 \
}                                                                                               \
                                                                                                \
/* Frobenius + Norm optimize F_{q^2} kup-kok (v3 == 1, v3 == 2 ve genel v3 >= 2) */             \
static int fq2_cbrt_##SFX(Fq2_##SFX al, const Ctx_##SFX *ctx, Fq2_##SFX *out) {                 \
    if (fq2_is_zero_##SFX(al)) {                                                                \
        out->c0 = fe_zero_##SFX(); out->c1 = fe_zero_##SFX();                                   \
        return 1;                                                                               \
    }                                                                                           \
    Fe_##SFX norm = fq2_norm_##SFX(al, ctx);                                                    \
    Fe_##SFX u_f = fp_pow_##SFX(norm, &ctx->m1_exp, ctx);                                       \
    Fq2_##SFX ak0 = fq2_pow_##SFX(al, &ctx->k0_exp, ctx);                                       \
    Fq2_##SFX r0 = fq2_scale_##SFX(ak0, u_f, ctx);                                              \
    Fe_##SFX u3 = fp_mul_##SFX(fp_mul_##SFX(u_f, u_f, ctx), u_f, ctx);                          \
    Fe_##SFX terr = fp_mul_##SFX(u3, norm, ctx);                                                \
    Fq2_##SFX r = r0;                                                                           \
    if (ctx->v3 == 1) {                                                                         \
        if (!fe_eq_##SFX(&terr, &ctx->r_mod)) return 0;                                         \
    } else if (ctx->v3 == 2) {                                                                  \
        if (fe_eq_##SFX(&terr, &ctx->r_mod)) {                                                  \
            /* r = r0 */                                                                        \
        } else if (fe_eq_##SFX(&terr, &ctx->omega_m)) {                                         \
            r = fq2_scale_##SFX(r0, ctx->zeta_inv_m, ctx);                                      \
        } else if (fe_eq_##SFX(&terr, &ctx->omega2_m)) {                                        \
            r = fq2_scale_##SFX(r0, ctx->zeta_inv2_m, ctx);                                     \
        } else {                                                                                \
            return 0;                                                                           \
        }                                                                                       \
    } else {                                                                                    \
        /* Genel v3 >= 3 icin F_q icinde AMM duzeltmesi: terr * z^3 == 1 */                     \
        Fe_##SFX c = ctx->zeta_m;                                                               \
        int s = ctx->v3;                                                                        \
        Fe_##SFX t = terr;                                                                      \
        Fe_##SFX z_acc = ctx->r_mod;                                                            \
        while (!fe_eq_##SFX(&t, &ctx->r_mod)) {                                                 \
            int i = 0;                                                                          \
            Fe_##SFX tmp = t;                                                                   \
            while (!fe_eq_##SFX(&tmp, &ctx->r_mod)) {                                           \
                Fe_##SFX tmp2 = fp_mul_##SFX(tmp, tmp, ctx);                                    \
                tmp = fp_mul_##SFX(tmp2, tmp, ctx);                                             \
                i++;                                                                            \
                if (i >= s) return 0;                                                           \
            }                                                                                   \
            Fe_##SFX b = c;                                                                     \
            for (int k = 0; k < s - i - 1; k++) {                                               \
                Fe_##SFX b2 = fp_mul_##SFX(b, b, ctx);                                          \
                b = fp_mul_##SFX(b2, b, ctx);                                                   \
            }                                                                                   \
            Fe_##SFX b3 = fp_mul_##SFX(fp_mul_##SFX(b, b, ctx), b, ctx);                        \
            /* t'yi b3 veya b3^2 ile dusur */                                                   \
            Fe_##SFX t_try = fp_mul_##SFX(t, b3, ctx);                                          \
            Fe_##SFX chk = t_try;                                                               \
            for (int k = 0; k < i - 1; k++) {                                                   \
                Fe_##SFX chk2 = fp_mul_##SFX(chk, chk, ctx);                                    \
                chk = fp_mul_##SFX(chk2, chk, ctx);                                             \
            }                                                                                   \
            if (fe_eq_##SFX(&chk, &ctx->r_mod)) {                                               \
                t = t_try;                                                                      \
                z_acc = fp_mul_##SFX(z_acc, b, ctx);                                            \
            } else {                                                                            \
                Fe_##SFX b2 = fp_mul_##SFX(b, b, ctx);                                          \
                Fe_##SFX b6 = fp_mul_##SFX(b3, b3, ctx);                                        \
                t = fp_mul_##SFX(t, b6, ctx);                                                   \
                z_acc = fp_mul_##SFX(z_acc, b2, ctx);                                           \
            }                                                                                   \
            c = b3;                                                                             \
            s = i;                                                                              \
        }                                                                                       \
        r = fq2_scale_##SFX(r0, z_acc, ctx);                                                    \
    }                                                                                           \
    Fq2_##SFX r3 = fq2_mul_##SFX(fq2_sqr_##SFX(r, ctx), r, ctx);                                \
    if (!fq2_eq_##SFX(r3, al)) return 0;                                                        \
    *out = r;                                                                                   \
    return 1;                                                                                   \
}                                                                                               \
                                                                                                \
/* Nokta dogrulama: P1=(x1, y1) + P2=(x2, y2) == R=(xR, yR) ve E' uzerinde */                   \
static int verify_sum_##SFX(Fq2_##SFX x1, Fe_##SFX y1, Fq2_##SFX x2, Fe_##SFX y2,               \
                            Fq2_##SFX xR, Fq2_##SFX yR, Fq2_##SFX Bp, const Ctx_##SFX *ctx) {   \
    Fq2_##SFX Y1 = {y1, fe_zero_##SFX()};                                                       \
    Fq2_##SFX Y2 = {y2, fe_zero_##SFX()};                                                       \
    Fq2_##SFX x1_3 = fq2_mul_##SFX(fq2_sqr_##SFX(x1, ctx), x1, ctx);                            \
    Fq2_##SFX x2_3 = fq2_mul_##SFX(fq2_sqr_##SFX(x2, ctx), x2, ctx);                            \
    if (!fq2_eq_##SFX(fq2_sqr_##SFX(Y1, ctx), fq2_add_##SFX(x1_3, Bp, ctx))) return 0;          \
    if (!fq2_eq_##SFX(fq2_sqr_##SFX(Y2, ctx), fq2_add_##SFX(x2_3, Bp, ctx))) return 0;          \
    Fq2_##SFX lam;                                                                              \
    if (fq2_eq_##SFX(x1, x2)) {                                                                 \
        if (!fq2_eq_##SFX(Y1, Y2) || fe_is_zero_##SFX(&y1)) return 0;                           \
        Fq2_##SFX num = fq2_scale_##SFX(fq2_sqr_##SFX(x1, ctx), ctx->three_m, ctx);             \
        Fq2_##SFX den = fq2_add_##SFX(Y1, Y1, ctx);                                             \
        Fq2_##SFX inv_den;                                                                      \
        if (!fq2_inv_##SFX(den, ctx, &inv_den)) return 0;                                       \
        lam = fq2_mul_##SFX(num, inv_den, ctx);                                                 \
    } else {                                                                                    \
        Fq2_##SFX num = fq2_sub_##SFX(Y2, Y1, ctx);                                             \
        Fq2_##SFX den = fq2_sub_##SFX(x2, x1, ctx);                                             \
        Fq2_##SFX inv_den;                                                                      \
        if (!fq2_inv_##SFX(den, ctx, &inv_den)) return 0;                                       \
        lam = fq2_mul_##SFX(num, inv_den, ctx);                                                 \
    }                                                                                           \
    Fq2_##SFX x3 = fq2_sub_##SFX(fq2_sub_##SFX(fq2_sqr_##SFX(lam, ctx), x1, ctx), x2, ctx);     \
    Fq2_##SFX y3 = fq2_sub_##SFX(fq2_mul_##SFX(lam, fq2_sub_##SFX(x1, x3, ctx), ctx), Y1, ctx); \
    return fq2_eq_##SFX(x3, xR) && fq2_eq_##SFX(y3, yR);                                        \
}                                                                                               \
                                                                                                \
/* P2 = R - P1 = R + (x1, -y1) hesapla (akilli 1-cbrt modu icin) */                             \
static int ec_sub_R_minus_P1_##SFX(Fq2_##SFX xR, Fq2_##SFX yR, Fq2_##SFX x1, Fe_##SFX y1,       \
                                   const Ctx_##SFX *ctx, Fq2_##SFX *x2_out, Fq2_##SFX *y2_out) {\
    Fq2_##SFX negY1 = {fp_neg_##SFX(y1, ctx), fe_zero_##SFX()};                                 \
    Fq2_##SFX lam;                                                                              \
    if (fq2_eq_##SFX(xR, x1)) {                                                                 \
        if (!fq2_eq_##SFX(yR, negY1) || fq2_is_zero_##SFX(yR)) return 0;                        \
        Fq2_##SFX num = fq2_scale_##SFX(fq2_sqr_##SFX(xR, ctx), ctx->three_m, ctx);             \
        Fq2_##SFX den = fq2_add_##SFX(yR, yR, ctx);                                             \
        Fq2_##SFX inv_den;                                                                      \
        if (!fq2_inv_##SFX(den, ctx, &inv_den)) return 0;                                       \
        lam = fq2_mul_##SFX(num, inv_den, ctx);                                                 \
    } else {                                                                                    \
        Fq2_##SFX num = fq2_sub_##SFX(negY1, yR, ctx);                                          \
        Fq2_##SFX den = fq2_sub_##SFX(x1, xR, ctx);                                             \
        Fq2_##SFX inv_den;                                                                      \
        if (!fq2_inv_##SFX(den, ctx, &inv_den)) return 0;                                       \
        lam = fq2_mul_##SFX(num, inv_den, ctx);                                                 \
    }                                                                                           \
    Fq2_##SFX x2 = fq2_sub_##SFX(fq2_sub_##SFX(fq2_sqr_##SFX(lam, ctx), xR, ctx), x1, ctx);     \
    Fq2_##SFX y2 = fq2_sub_##SFX(fq2_mul_##SFX(lam, fq2_sub_##SFX(xR, x2, ctx), ctx), yR, ctx); \
    *x2_out = x2; *y2_out = y2;                                                                 \
    return 1;                                                                                   \
}                                                                                               \
                                                                                                \
/* ------------------ F_q[x] Polinom Aritmetigi (deg <= 20) ------------------ */               \
typedef struct {                                                                                \
    int deg;                                                                                    \
    Fe_##SFX c[MAX_DEG + 1];                                                                    \
} Poly_##SFX;                                                                                   \
                                                                                                \
static inline void poly_trim_##SFX(Poly_##SFX *p) {                                             \
    while (p->deg >= 0 && fe_is_zero_##SFX(&p->c[p->deg])) p->deg--;                            \
}                                                                                               \
static inline Poly_##SFX poly_zero_##SFX(void) {                                                \
    Poly_##SFX p;                                                                               \
    p.deg = -1;                                                                                 \
    memset(p.c, 0, sizeof(p.c));                                                                \
    return p;                                                                                   \
}                                                                                               \
static inline Poly_##SFX poly_const_##SFX(Fe_##SFX v) {                                         \
    Poly_##SFX p = poly_zero_##SFX();                                                           \
    if (!fe_is_zero_##SFX(&v)) { p.deg = 0; p.c[0] = v; }                                       \
    return p;                                                                                   \
}                                                                                               \
static Poly_##SFX poly_add_##SFX(const Poly_##SFX *a, const Poly_##SFX *b, const Ctx_##SFX *ctx) {\
    Poly_##SFX r = poly_zero_##SFX();                                                           \
    int d = (a->deg > b->deg) ? a->deg : b->deg;                                                \
    for (int i = 0; i <= d; i++) {                                                              \
        Fe_##SFX av = (i <= a->deg) ? a->c[i] : fe_zero_##SFX();                                \
        Fe_##SFX bv = (i <= b->deg) ? b->c[i] : fe_zero_##SFX();                                \
        r.c[i] = fp_add_##SFX(av, bv, ctx);                                                     \
    }                                                                                           \
    r.deg = d;                                                                                  \
    poly_trim_##SFX(&r);                                                                        \
    return r;                                                                                   \
}                                                                                               \
static Poly_##SFX poly_sub_##SFX(const Poly_##SFX *a, const Poly_##SFX *b, const Ctx_##SFX *ctx) {\
    Poly_##SFX r = poly_zero_##SFX();                                                           \
    int d = (a->deg > b->deg) ? a->deg : b->deg;                                                \
    for (int i = 0; i <= d; i++) {                                                              \
        Fe_##SFX av = (i <= a->deg) ? a->c[i] : fe_zero_##SFX();                                \
        Fe_##SFX bv = (i <= b->deg) ? b->c[i] : fe_zero_##SFX();                                \
        r.c[i] = fp_sub_##SFX(av, bv, ctx);                                                     \
    }                                                                                           \
    r.deg = d;                                                                                  \
    poly_trim_##SFX(&r);                                                                        \
    return r;                                                                                   \
}                                                                                               \
static Poly_##SFX poly_mul_##SFX(const Poly_##SFX *a, const Poly_##SFX *b, const Ctx_##SFX *ctx) {\
    Poly_##SFX r = poly_zero_##SFX();                                                           \
    if (a->deg < 0 || b->deg < 0) return r;                                                     \
    r.deg = a->deg + b->deg;                                                                    \
    for (int i = 0; i <= a->deg; i++) {                                                         \
        if (fe_is_zero_##SFX(&a->c[i])) continue;                                               \
        for (int j = 0; j <= b->deg; j++) {                                                     \
            if (fe_is_zero_##SFX(&b->c[j])) continue;                                           \
            Fe_##SFX pr = fp_mul_##SFX(a->c[i], b->c[j], ctx);                                  \
            r.c[i + j] = fp_add_##SFX(r.c[i + j], pr, ctx);                                     \
        }                                                                                       \
    }                                                                                           \
    poly_trim_##SFX(&r);                                                                        \
    return r;                                                                                   \
}                                                                                               \
static void poly_divmod_##SFX(const Poly_##SFX *a, const Poly_##SFX *b, const Ctx_##SFX *ctx,   \
                              Poly_##SFX *quo, Poly_##SFX *rem) {                               \
    Poly_##SFX r = *a;                                                                          \
    Poly_##SFX qu = poly_zero_##SFX();                                                          \
    if (b->deg < 0) { if (quo) *quo = qu; if (rem) *rem = r; return; }                          \
    if (r.deg >= b->deg) {                                                                      \
        Fe_##SFX inv_lc = fp_inv_##SFX(b->c[b->deg], ctx);                                      \
        qu.deg = r.deg - b->deg;                                                                \
        for (int i = r.deg - b->deg; i >= 0; i--) {                                             \
            Fe_##SFX cf = r.c[i + b->deg];                                                      \
            if (fe_is_zero_##SFX(&cf)) continue;                                                \
            Fe_##SFX k = fp_mul_##SFX(cf, inv_lc, ctx);                                         \
            qu.c[i] = k;                                                                        \
            for (int j = 0; j <= b->deg; j++) {                                                 \
                r.c[i + j] = fp_sub_##SFX(r.c[i + j], fp_mul_##SFX(k, b->c[j], ctx), ctx);      \
            }                                                                                   \
        }                                                                                       \
        r.deg = b->deg - 1;                                                                     \
        poly_trim_##SFX(&r);                                                                    \
        poly_trim_##SFX(&qu);                                                                   \
    }                                                                                           \
    if (quo) *quo = qu;                                                                         \
    if (rem) *rem = r;                                                                          \
}                                                                                               \
static Poly_##SFX poly_mod_##SFX(const Poly_##SFX *a, const Poly_##SFX *b, const Ctx_##SFX *ctx) {\
    Poly_##SFX rem;                                                                             \
    poly_divmod_##SFX(a, b, ctx, NULL, &rem);                                                   \
    return rem;                                                                                 \
}                                                                                               \
static Poly_##SFX poly_monic_##SFX(const Poly_##SFX *a, const Ctx_##SFX *ctx) {                 \
    Poly_##SFX r = *a;                                                                          \
    poly_trim_##SFX(&r);                                                                        \
    if (r.deg < 0) return r;                                                                    \
    Fe_##SFX inv_lc = fp_inv_##SFX(r.c[r.deg], ctx);                                            \
    for (int i = 0; i <= r.deg; i++) r.c[i] = fp_mul_##SFX(r.c[i], inv_lc, ctx);                \
    return r;                                                                                   \
}                                                                                               \
static Poly_##SFX poly_gcd_##SFX(Poly_##SFX a, Poly_##SFX b, const Ctx_##SFX *ctx) {            \
    poly_trim_##SFX(&a); poly_trim_##SFX(&b);                                                   \
    while (b.deg >= 0) {                                                                        \
        Poly_##SFX r = poly_mod_##SFX(&a, &b, ctx);                                             \
        a = b; b = r;                                                                           \
    }                                                                                           \
    return poly_monic_##SFX(&a, ctx);                                                           \
}                                                                                               \
static Fe_##SFX poly_eval_##SFX(const Poly_##SFX *p, Fe_##SFX x, const Ctx_##SFX *ctx) {        \
    if (p->deg < 0) return fe_zero_##SFX();                                                     \
    Fe_##SFX acc = p->c[p->deg];                                                                \
    for (int i = p->deg - 1; i >= 0; i--) {                                                     \
        acc = fp_add_##SFX(fp_mul_##SFX(acc, x, ctx), p->c[i], ctx);                            \
    }                                                                                           \
    return acc;                                                                                 \
}                                                                                               \
                                                                                                \
/* Ortak bolmesiz simetrik 3x3 Bezout determinanti: Res_z(z^3 + P2 z^2 + P1 z + P0, Q2 z^2 + Q1 z + Q0) */\
static Poly_##SFX poly_bezout_3x3_##SFX(const Poly_##SFX *P2, const Poly_##SFX *P1, const Poly_##SFX *P0, \
                                        const Poly_##SFX *Q2, const Poly_##SFX *Q1, const Poly_##SFX *Q0, \
                                        const Ctx_##SFX *ctx) {                                 \
    /* M11 = Q0 + P2*Q1 - P1*Q2 */                                                              \
    Poly_##SFX p2q1 = poly_mul_##SFX(P2, Q1, ctx);                                              \
    Poly_##SFX p1q2 = poly_mul_##SFX(P1, Q2, ctx);                                              \
    Poly_##SFX M11 = poly_add_##SFX(Q0, &p2q1, ctx);                                            \
    M11 = poly_sub_##SFX(&M11, &p1q2, ctx);                                                     \
    /* M12 = P2*Q0 - P0*Q2 */                                                                   \
    Poly_##SFX p2q0 = poly_mul_##SFX(P2, Q0, ctx);                                              \
    Poly_##SFX p0q2 = poly_mul_##SFX(P0, Q2, ctx);                                              \
    Poly_##SFX M12 = poly_sub_##SFX(&p2q0, &p0q2, ctx);                                         \
    /* M22 = P1*Q0 - P0*Q1 */                                                                   \
    Poly_##SFX p1q0 = poly_mul_##SFX(P1, Q0, ctx);                                              \
    Poly_##SFX p0q1 = poly_mul_##SFX(P0, Q1, ctx);                                              \
    Poly_##SFX M22 = poly_sub_##SFX(&p1q0, &p0q1, ctx);                                         \
    /* det = Q2*(M11*M22 - M12^2) - Q1*(Q1*M22 - Q0*M12) + Q0*(Q1*M12 - Q0*M11) */              \
    Poly_##SFX m11m22 = poly_mul_##SFX(&M11, &M22, ctx);                                        \
    Poly_##SFX m12sq  = poly_mul_##SFX(&M12, &M12, ctx);                                        \
    Poly_##SFX t0_in  = poly_sub_##SFX(&m11m22, &m12sq, ctx);                                   \
    Poly_##SFX t0     = poly_mul_##SFX(Q2, &t0_in, ctx);                                        \
                                                                                                \
    Poly_##SFX q1m22 = poly_mul_##SFX(Q1, &M22, ctx);                                           \
    Poly_##SFX q0m12 = poly_mul_##SFX(Q0, &M12, ctx);                                           \
    Poly_##SFX t1_in = poly_sub_##SFX(&q1m22, &q0m12, ctx);                                     \
    Poly_##SFX t1    = poly_mul_##SFX(Q1, &t1_in, ctx);                                         \
                                                                                                \
    Poly_##SFX q1m12 = poly_mul_##SFX(Q1, &M12, ctx);                                           \
    Poly_##SFX q0m11 = poly_mul_##SFX(Q0, &M11, ctx);                                           \
    Poly_##SFX t2_in = poly_sub_##SFX(&q1m12, &q0m11, ctx);                                     \
    Poly_##SFX t2    = poly_mul_##SFX(Q0, &t2_in, ctx);                                         \
                                                                                                \
    Poly_##SFX res = poly_sub_##SFX(&t0, &t1, ctx);                                             \
    res = poly_add_##SFX(&res, &t2, ctx);                                                       \
    return res;                                                                                 \
}                                                                                               \
                                                                                                \
/* 2N-limb lazy akümülator */                                                                   \
static inline void wide_mul_add_##SFX(u64 *acc, const Fe_##SFX *a, const Fe_##SFX *b) {         \
    for (int i = 0; i < N; i++) {                                                               \
        u64 ai = a->v[i];                                                                       \
        u128 carry = 0;                                                                         \
        for (int j = 0; j < N; j++) {                                                           \
            u128 prod = (u128)ai * b->v[j] + acc[i + j] + carry;                                \
            acc[i + j] = (u64)prod;                                                             \
            carry = prod >> 64;                                                                 \
        }                                                                                       \
        int k = i + N;                                                                          \
        while (carry && k < 2 * N) {                                                            \
            u128 s = (u128)acc[k] + carry;                                                      \
            acc[k] = (u64)s;                                                                    \
            carry = s >> 64;                                                                    \
            k++;                                                                                \
        }                                                                                       \
    }                                                                                           \
}                                                                                               \
static inline void wide_add_self_##SFX(u64 *acc) {                                              \
    u64 carry = 0;                                                                              \
    for (int i = 0; i < 2 * N; i++) {                                                           \
        u64 v = acc[i];                                                                         \
        acc[i] = (v << 1) | carry;                                                              \
        carry = v >> 63;                                                                        \
    }                                                                                           \
}                                                                                               \
static inline Fe_##SFX wide_mont_reduce_##SFX(const u64 *acc, const Ctx_##SFX *ctx) {           \
    u64 t[2 * N + 1];                                                                           \
    for (int i = 0; i < 2 * N; i++) t[i] = acc[i];                                              \
    t[2 * N] = 0;                                                                               \
    for (int i = 0; i < N; i++) {                                                               \
        u64 m = t[i] * ctx->n0_inv;                                                             \
        u128 carry = 0;                                                                         \
        for (int j = 0; j < N; j++) {                                                           \
            u128 prod = (u128)m * ctx->p.v[j] + t[i + j] + carry;                               \
            t[i + j] = (u64)prod;                                                               \
            carry = prod >> 64;                                                                 \
        }                                                                                       \
        int k = i + N;                                                                          \
        while (carry && k <= 2 * N) {                                                           \
            u128 s = (u128)t[k] + carry;                                                        \
            t[k] = (u64)s;                                                                      \
            carry = s >> 64;                                                                    \
            k++;                                                                                \
        }                                                                                       \
    }                                                                                           \
    Fe_##SFX r;                                                                                 \
    for (int i = 0; i < N; i++) r.v[i] = t[i + N];                                              \
    u64 top = t[2 * N];                                                                         \
    while (top || fe_cmp_##SFX(&r, &ctx->p) >= 0) {                                             \
        u64 borrow = 0;                                                                         \
        for (int i = 0; i < N; i++) {                                                           \
            u128 sub = (u128)ctx->p.v[i] + borrow;                                              \
            u64 ri = r.v[i];                                                                    \
            r.v[i] = (u64)((u128)ri - sub);                                                     \
            borrow = ((u128)ri < sub) ? 1 : 0;                                                  \
        }                                                                                       \
        top -= borrow;                                                                          \
    }                                                                                           \
    return r;                                                                                   \
}                                                                                               \
                                                                                                \
static Poly_##SFX poly_sqr_mod_monic_##SFX(const Poly_##SFX *p, const Poly_##SFX *f,            \
                                           const Ctx_##SFX *ctx) {                              \
    if (p->deg < 0) return poly_zero_##SFX();                                                   \
    int dp = p->deg;                                                                            \
    int df = f->deg;                                                                            \
    int d2 = 2 * dp;                                                                            \
    if (ctx->has_lazy && df <= 9) {                                                             \
        u64 tw[MAX_DEG + 1][2 * N];                                                             \
        memset(tw, 0, (size_t)(d2 + 1) * (2 * N) * sizeof(u64));                                \
        for (int i = 0; i <= dp; i++) {                                                         \
            if (fe_is_zero_##SFX(&p->c[i])) continue;                                           \
            for (int j = i + 1; j <= dp; j++) {                                                 \
                if (fe_is_zero_##SFX(&p->c[j])) continue;                                       \
                wide_mul_add_##SFX(tw[i + j], &p->c[i], &p->c[j]);                              \
            }                                                                                   \
        }                                                                                       \
        for (int k = 1; k < d2; k++) wide_add_self_##SFX(tw[k]);                                \
        for (int i = 0; i <= dp; i++) {                                                         \
            if (fe_is_zero_##SFX(&p->c[i])) continue;                                           \
            wide_mul_add_##SFX(tw[2 * i], &p->c[i], &p->c[i]);                                  \
        }                                                                                       \
        Fe_##SFX f_neg[10];                                                                     \
        for (int j = 0; j < df; j++) f_neg[j] = fp_neg_##SFX(f->c[j], ctx);                     \
        for (int k = d2; k >= df; k--) {                                                        \
            Fe_##SFX c = wide_mont_reduce_##SFX(tw[k], ctx);                                    \
            if (fe_is_zero_##SFX(&c)) continue;                                                 \
            int off = k - df;                                                                   \
            for (int j = 0; j < df; j++) {                                                      \
                if (fe_is_zero_##SFX(&f_neg[j])) continue;                                      \
                wide_mul_add_##SFX(tw[off + j], &c, &f_neg[j]);                                 \
            }                                                                                   \
        }                                                                                       \
        Poly_##SFX r = poly_zero_##SFX();                                                       \
        int rd = (d2 < df) ? d2 : (df - 1);                                                     \
        for (int i = 0; i <= rd; i++) r.c[i] = wide_mont_reduce_##SFX(tw[i], ctx);              \
        r.deg = rd;                                                                             \
        poly_trim_##SFX(&r);                                                                    \
        return r;                                                                               \
    }                                                                                           \
    Fe_##SFX t[MAX_DEG + 1];                                                                    \
    for (int i = 0; i <= d2; i++) t[i] = fe_zero_##SFX();                                       \
    for (int i = 0; i <= dp; i++) {                                                             \
        if (fe_is_zero_##SFX(&p->c[i])) continue;                                               \
        for (int j = i + 1; j <= dp; j++) {                                                     \
            if (fe_is_zero_##SFX(&p->c[j])) continue;                                           \
            Fe_##SFX pr = fp_mul_##SFX(p->c[i], p->c[j], ctx);                                  \
            t[i + j] = fp_add_##SFX(t[i + j], pr, ctx);                                         \
        }                                                                                       \
    }                                                                                           \
    for (int k = 1; k < d2; k++) t[k] = fp_add_##SFX(t[k], t[k], ctx);                          \
    for (int i = 0; i <= dp; i++) {                                                             \
        if (fe_is_zero_##SFX(&p->c[i])) continue;                                               \
        Fe_##SFX sq = fp_mul_##SFX(p->c[i], p->c[i], ctx);                                      \
        t[2 * i] = fp_add_##SFX(t[2 * i], sq, ctx);                                             \
    }                                                                                           \
    for (int k = d2; k >= df; k--) {                                                            \
        Fe_##SFX c = t[k];                                                                      \
        if (fe_is_zero_##SFX(&c)) continue;                                                     \
        int off = k - df;                                                                       \
        for (int j = 0; j < df; j++) {                                                          \
            if (fe_is_zero_##SFX(&f->c[j])) continue;                                           \
            t[off + j] = fp_sub_##SFX(t[off + j], fp_mul_##SFX(c, f->c[j], ctx), ctx);          \
        }                                                                                       \
    }                                                                                           \
    Poly_##SFX r = poly_zero_##SFX();                                                           \
    int rd = (d2 < df) ? d2 : (df - 1);                                                         \
    for (int i = 0; i <= rd; i++) r.c[i] = t[i];                                                \
    r.deg = rd;                                                                                 \
    poly_trim_##SFX(&r);                                                                        \
    return r;                                                                                   \
}                                                                                               \
                                                                                                \
static Poly_##SFX poly_mul_lin_mod_monic_##SFX(const Poly_##SFX *p, Fe_##SFX a, int has_a,      \
                                               const Poly_##SFX *f, const Ctx_##SFX *ctx) {     \
    if (p->deg < 0) return poly_zero_##SFX();                                                   \
    int df = f->deg;                                                                            \
    Fe_##SFX t[MAX_DEG + 1];                                                                    \
    for (int i = 0; i <= df; i++) t[i] = fe_zero_##SFX();                                       \
    for (int i = 0; i <= p->deg; i++) t[i + 1] = p->c[i];                                       \
    if (has_a) {                                                                                \
        for (int i = 0; i <= p->deg; i++) {                                                     \
            if (!fe_is_zero_##SFX(&p->c[i])) {                                                  \
                t[i] = fp_add_##SFX(t[i], fp_mul_##SFX(p->c[i], a, ctx), ctx);                  \
            }                                                                                   \
        }                                                                                       \
    }                                                                                           \
    Fe_##SFX top = t[df];                                                                       \
    if (!fe_is_zero_##SFX(&top)) {                                                              \
        for (int j = 0; j < df; j++) {                                                          \
            if (!fe_is_zero_##SFX(&f->c[j])) {                                                  \
                t[j] = fp_sub_##SFX(t[j], fp_mul_##SFX(top, f->c[j], ctx), ctx);                \
            }                                                                                   \
        }                                                                                       \
    }                                                                                           \
    Poly_##SFX r = poly_zero_##SFX();                                                           \
    r.deg = df - 1;                                                                             \
    for (int i = 0; i < df; i++) r.c[i] = t[i];                                                 \
    poly_trim_##SFX(&r);                                                                        \
    return r;                                                                                   \
}                                                                                               \
                                                                                                \
static Poly_##SFX poly_pow_lin_mod_##SFX(Fe_##SFX a, int has_a, const Fe_##SFX *exp,            \
                                         const Poly_##SFX *f, const Ctx_##SFX *ctx) {           \
    Poly_##SFX res = poly_const_##SFX(ctx->r_mod);                                              \
    int hb = fe_highest_bit_##SFX(exp);                                                         \
    for (int b = hb; b >= 0; b--) {                                                             \
        res = poly_sqr_mod_monic_##SFX(&res, f, ctx);                                           \
        if (fe_get_bit_##SFX(exp, b)) {                                                         \
            res = poly_mul_lin_mod_monic_##SFX(&res, a, has_a, f, ctx);                         \
        }                                                                                       \
    }                                                                                           \
    return res;                                                                                 \
}                                                                                               \
                                                                                                \
static void cz_split_##SFX(const Poly_##SFX *f_in, const Ctx_##SFX *ctx,                        \
                           Fe_##SFX *roots, int *n_roots, u64 *rng_state) {                     \
    Poly_##SFX f = poly_monic_##SFX(f_in, ctx);                                                 \
    if (f.deg <= 0) return;                                                                     \
    if (f.deg == 1) {                                                                           \
        roots[(*n_roots)++] = fp_neg_##SFX(f.c[0], ctx);                                        \
        return;                                                                                 \
    }                                                                                           \
    if (f.deg == 2) {                                                                           \
        Fe_##SFX b = f.c[1], c = f.c[0];                                                        \
        Fe_##SFX disc = fp_sub_##SFX(fp_mul_##SFX(b, b, ctx), fp_mul_##SFX(ctx->four_m, c, ctx), ctx); \
        Fe_##SFX sq;                                                                            \
        if (fp_sqrt_##SFX(disc, ctx, &sq)) {                                                    \
            Fe_##SFX r1 = fp_mul_##SFX(fp_sub_##SFX(sq, b, ctx), ctx->inv2_m, ctx);             \
            Fe_##SFX r2 = fp_mul_##SFX(fp_neg_##SFX(fp_add_##SFX(b, sq, ctx), ctx), ctx->inv2_m, ctx); \
            roots[(*n_roots)++] = r1;                                                           \
            if (!fe_eq_##SFX(&r1, &r2)) roots[(*n_roots)++] = r2;                               \
        }                                                                                       \
        return;                                                                                 \
    }                                                                                           \
    Poly_##SFX one = poly_const_##SFX(ctx->r_mod);                                              \
    while (1) {                                                                                 \
        Fe_##SFX a_raw = fe_zero_##SFX();                                                       \
        for (int i = 0; i < N; i++) {                                                           \
            u64 x = *rng_state;                                                                 \
            x ^= x >> 12; x ^= x << 25; x ^= x >> 27;                                           \
            *rng_state = x;                                                                     \
            a_raw.v[i] = x * 2685821657736338717ULL;                                            \
        }                                                                                       \
        while (fe_cmp_##SFX(&a_raw, &ctx->p) >= 0) {                                            \
            a_raw.v[N - 1] >>= 1;                                                               \
        }                                                                                       \
        Fe_##SFX a_m = fp_to_mont_##SFX(a_raw, ctx);                                            \
        Poly_##SFX pw = poly_pow_lin_mod_##SFX(a_m, 1, &ctx->p_half, &f, ctx);                  \
        Poly_##SFX pm1 = poly_sub_##SFX(&pw, &one, ctx);                                        \
        Poly_##SFX g = poly_gcd_##SFX(pm1, f, ctx);                                             \
        if (g.deg > 0 && g.deg < f.deg) {                                                       \
            Poly_##SFX h;                                                                       \
            poly_divmod_##SFX(&f, &g, ctx, &h, NULL);                                           \
            cz_split_##SFX(&g, ctx, roots, n_roots, rng_state);                                 \
            cz_split_##SFX(&h, ctx, roots, n_roots, rng_state);                                 \
            return;                                                                             \
        }                                                                                       \
    }                                                                                           \
}                                                                                               \
                                                                                                \
static int poly_roots_fq_##SFX(const Poly_##SFX *f_in, const Ctx_##SFX *ctx, Fe_##SFX *roots) { \
    Poly_##SFX f = poly_monic_##SFX(f_in, ctx);                                                 \
    if (f.deg <= 0) return 0;                                                                   \
    int n_roots = 0;                                                                            \
    if (f.deg == 1) {                                                                           \
        roots[0] = fp_neg_##SFX(f.c[0], ctx);                                                   \
        return 1;                                                                               \
    }                                                                                           \
    if (f.deg == 2) {                                                                           \
        u64 dummy = 1;                                                                          \
        cz_split_##SFX(&f, ctx, roots, &n_roots, &dummy);                                       \
        return n_roots;                                                                         \
    }                                                                                           \
    Poly_##SFX xq = poly_pow_lin_mod_##SFX(fe_zero_##SFX(), 0, &ctx->p, &f, ctx);               \
    Poly_##SFX xpoly = poly_zero_##SFX();                                                       \
    xpoly.deg = 1; xpoly.c[1] = ctx->r_mod;                                                     \
    Poly_##SFX xqm = poly_sub_##SFX(&xq, &xpoly, ctx);                                          \
    Poly_##SFX g = poly_gcd_##SFX(f, xqm, ctx);                                                 \
    if (g.deg <= 0) return 0;                                                                   \
    u64 rng = 0x9e3779b97f4a7c15ULL ^ (ctx->p.v[0] * 0xbf58476d1ce4e5b9ULL);                    \
    cz_split_##SFX(&g, ctx, roots, &n_roots, &rng);                                             \
    return n_roots;                                                                             \
}                                                                                               \
                                                                                                \
/* ------------------ Cozum Yapisi (Hem y hem x kaydi!) ------------------ */                   \
typedef struct {                                                                                \
    Fe_##SFX y_lo; Fe_##SFX y_hi;     /* normal alanda (siralanmis) */                          \
    Fq2_##SFX x_lo; Fq2_##SFX x_hi;   /* normal alanda (y_lo ve y_hi'ye karsilik) */            \
    Fe_##SFX y_lo_m; Fe_##SFX y_hi_m; /* Mont alanda (x_i mikro-benchmark icin) */              \
    Fq2_##SFX t_m;                    /* Mont alanda kiriş parametresi t */                     \
} SolPair_##SFX;                                                                                \
                                                                                                \
static void push_sol_pair_##SFX(Fe_##SFX y1_m, Fq2_##SFX x1_m, Fe_##SFX y2_m, Fq2_##SFX x2_m,   \
                                Fq2_##SFX t_m, const Ctx_##SFX *ctx,                            \
                                SolPair_##SFX *sols, int *n_sols, int max_sols) {               \
    Fe_##SFX y1_n = fp_from_mont_##SFX(y1_m, ctx);                                              \
    Fe_##SFX y2_n = fp_from_mont_##SFX(y2_m, ctx);                                              \
    int swap = (fe_cmp_##SFX(&y1_n, &y2_n) > 0);                                                \
    Fe_##SFX lo_n = swap ? y2_n : y1_n;                                                         \
    Fe_##SFX hi_n = swap ? y1_n : y2_n;                                                         \
    Fe_##SFX lo_m = swap ? y2_m : y1_m;                                                         \
    Fe_##SFX hi_m = swap ? y1_m : y2_m;                                                         \
    Fq2_##SFX xlo_m = swap ? x2_m : x1_m;                                                       \
    Fq2_##SFX xhi_m = swap ? x1_m : x2_m;                                                       \
    Fq2_##SFX xlo_n = {fp_from_mont_##SFX(xlo_m.c0, ctx), fp_from_mont_##SFX(xlo_m.c1, ctx)};   \
    Fq2_##SFX xhi_n = {fp_from_mont_##SFX(xhi_m.c0, ctx), fp_from_mont_##SFX(xhi_m.c1, ctx)};   \
    for (int i = 0; i < *n_sols; i++) {                                                         \
        if (fe_eq_##SFX(&sols[i].y_lo, &lo_n) && fe_eq_##SFX(&sols[i].y_hi, &hi_n) &&           \
            fq2_eq_##SFX(sols[i].x_lo, xlo_n) && fq2_eq_##SFX(sols[i].x_hi, xhi_n)) return;     \
    }                                                                                           \
    if (*n_sols < max_sols) {                                                                   \
        sols[*n_sols].y_lo = lo_n; sols[*n_sols].y_hi = hi_n;                                   \
        sols[*n_sols].x_lo = xlo_n; sols[*n_sols].x_hi = xhi_n;                                 \
        sols[*n_sols].y_lo_m = lo_m; sols[*n_sols].y_hi_m = hi_m;                               \
        sols[*n_sols].t_m = t_m;                                                                \
        (*n_sols)++;                                                                            \
    }                                                                                           \
}                                                                                               \
                                                                                                \
static void sort_sols_##SFX(SolPair_##SFX *sols, int ns) {                                      \
    for (int a = 0; a < ns; a++) {                                                              \
        for (int b = a + 1; b < ns; b++) {                                                      \
            int c = fe_cmp_##SFX(&sols[b].y_lo, &sols[a].y_lo);                                 \
            if (c == 0) c = fe_cmp_##SFX(&sols[b].y_hi, &sols[a].y_hi);                         \
            if (c == 0) c = fe_cmp_##SFX(&sols[b].x_lo.c0, &sols[a].x_lo.c0);                   \
            if (c < 0) { SolPair_##SFX tmp = sols[a]; sols[a] = sols[b]; sols[b] = tmp; }       \
        }                                                                                       \
    }                                                                                           \
}                                                                                               \
                                                                                                \
/* ============================================================================                 \
 * MOTOR 1 (ADIL C11 BASELINE): C11_Bezout_SymY3                                                \
 *   Faz 1: T_3(s, p) -> (H_0, H_1) -> 3x3 Bezout determinanti (deg 9)                          \
 *   Faz 2: Ortak C11 Cantor-Zassenhaus (poly_roots_fq)                                         \
 *   Faz 3: s -> p -> (y1, y2) -> Frobenius+Norm F_{q^2} kup-kok (1-cbrt akilli mod)            \
 * ============================================================================ */              \
typedef struct {                                                                                \
    Poly_##SFX P2, P1, P0;                                                                      \
    Poly_##SFX Q2, Q1, Q0;                                                                      \
    Poly_##SFX res_poly;                                                                        \
} BezoutState_##SFX;                                                                            \
                                                                                                \
static void bezout_build_resultant_##SFX(Fq2_##SFX yR, Fq2_##SFX Bp, const Ctx_##SFX *ctx,      \
                                         BezoutState_##SFX *st) {                               \
    Fq2_##SFX Y2   = fq2_sqr_##SFX(yR, ctx);                                                    \
    Fq2_##SFX Y3   = fq2_mul_##SFX(Y2, yR, ctx);                                                \
    Fq2_##SFX B2   = fq2_sqr_##SFX(Bp, ctx);                                                    \
    Fq2_##SFX BY   = fq2_mul_##SFX(Bp, yR, ctx);                                                \
    Fq2_##SFX BY2  = fq2_mul_##SFX(Bp, Y2, ctx);                                                \
    Fq2_##SFX B2Y  = fq2_mul_##SFX(B2, yR, ctx);                                                \
    Fq2_##SFX B2Y2 = fq2_mul_##SFX(B2, Y2, ctx);                                                \
                                                                                                \
    /* -T_3 = p^3 + c2(s) p^2 + c1(s) p + c0(s) */                                              \
    Fq2_##SFX c2_1 = fq2_neg_##SFX(fq2_scale_##SFX(yR, ctx->three_m, ctx), ctx);                \
    Fq2_##SFX c2_0 = fq2_sub_##SFX(fq2_scale_##SFX(Bp, ctx->eighteen_m, ctx),                   \
                                   fq2_scale_##SFX(Y2, ctx->twenty7_m, ctx), ctx);              \
                                                                                                \
    Fq2_##SFX c1_2 = fq2_scale_##SFX(Y2, ctx->three_m, ctx);                                    \
    Fq2_##SFX c1_1 = fq2_scale_##SFX(BY, ctx->eighteen_m, ctx);                                 \
    Fq2_##SFX c1_0 = fq2_sub_##SFX(fq2_scale_##SFX(B2, ctx->eighty1_m, ctx),                    \
                                   fq2_scale_##SFX(BY2, ctx->fifty4_m, ctx), ctx);              \
                                                                                                \
    Fq2_##SFX c0_3 = fq2_neg_##SFX(Y3, ctx);                                                    \
    Fq2_##SFX c0_2 = fq2_sub_##SFX(fq2_scale_##SFX(BY2, ctx->eighteen_m, ctx),                  \
                                   fq2_scale_##SFX(B2, ctx->twenty7_m, ctx), ctx);              \
    Fq2_##SFX c0_1 = fq2_neg_##SFX(fq2_scale_##SFX(B2Y, ctx->twenty7_m, ctx), ctx);             \
    Fq2_##SFX c0_0 = fq2_neg_##SFX(fq2_scale_##SFX(B2Y2, ctx->twenty7_m, ctx), ctx);            \
                                                                                                \
    st->P2 = poly_zero_##SFX(); st->P2.deg = 1; st->P2.c[0] = c2_0.c0; st->P2.c[1] = c2_1.c0; poly_trim_##SFX(&st->P2); \
    st->Q2 = poly_zero_##SFX(); st->Q2.deg = 1; st->Q2.c[0] = c2_0.c1; st->Q2.c[1] = c2_1.c1; poly_trim_##SFX(&st->Q2); \
    st->P1 = poly_zero_##SFX(); st->P1.deg = 2; st->P1.c[0] = c1_0.c0; st->P1.c[1] = c1_1.c0; st->P1.c[2] = c1_2.c0; poly_trim_##SFX(&st->P1); \
    st->Q1 = poly_zero_##SFX(); st->Q1.deg = 2; st->Q1.c[0] = c1_0.c1; st->Q1.c[1] = c1_1.c1; st->Q1.c[2] = c1_2.c1; poly_trim_##SFX(&st->Q1); \
    st->P0 = poly_zero_##SFX(); st->P0.deg = 3; st->P0.c[0] = c0_0.c0; st->P0.c[1] = c0_1.c0; st->P0.c[2] = c0_2.c0; st->P0.c[3] = c0_3.c0; poly_trim_##SFX(&st->P0); \
    st->Q0 = poly_zero_##SFX(); st->Q0.deg = 3; st->Q0.c[0] = c0_0.c1; st->Q0.c[1] = c0_1.c1; st->Q0.c[2] = c0_2.c1; st->Q0.c[3] = c0_3.c1; poly_trim_##SFX(&st->Q0); \
                                                                                                \
    st->res_poly = poly_bezout_3x3_##SFX(&st->P2, &st->P1, &st->P0, &st->Q2, &st->Q1, &st->Q0, ctx); \
}                                                                                               \
                                                                                                \
/* Geleneksel kup-kok ile x_1, x_2 kurtarma (1-cbrt akilli mod: 1x fq2_cbrt + <=3 grup cikarmasi) */\
static int recover_x_cbrt_smart1_##SFX(Fe_##SFX y1, Fe_##SFX y2,                                \
                                       Fq2_##SFX xR, Fq2_##SFX yR, Fq2_##SFX Bp,                \
                                       const Ctx_##SFX *ctx,                                    \
                                       Fq2_##SFX *x1_out, Fq2_##SFX *x2_out) {                  \
    Fq2_##SFX a1 = {fp_sub_##SFX(fp_mul_##SFX(y1, y1, ctx), Bp.c0, ctx), fp_neg_##SFX(Bp.c1, ctx)}; \
    Fq2_##SFX x1_base;                                                                          \
    if (!fq2_cbrt_##SFX(a1, ctx, &x1_base)) return 0;                                           \
    Fq2_##SFX cand[3];                                                                          \
    cand[0] = x1_base;                                                                          \
    cand[1] = fq2_scale_##SFX(x1_base, ctx->omega_m, ctx);                                      \
    cand[2] = fq2_scale_##SFX(x1_base, ctx->omega2_m, ctx);                                     \
    Fq2_##SFX Y2_exp = {y2, fe_zero_##SFX()};                                                   \
    for (int j = 0; j < 3; j++) {                                                               \
        Fq2_##SFX x2, y2_got;                                                                   \
        if (ec_sub_R_minus_P1_##SFX(xR, yR, cand[j], y1, ctx, &x2, &y2_got)) {                  \
            if (fq2_eq_##SFX(y2_got, Y2_exp)) {                                                 \
                *x1_out = cand[j];                                                              \
                *x2_out = x2;                                                                   \
                return 1;                                                                       \
            }                                                                                   \
        }                                                                                       \
    }                                                                                           \
    return 0;                                                                                   \
}                                                                                               \
                                                                                                \
/* Standart bagimsiz 2-cbrt modu (x_1 ve x_2 ayri ayri kup-kok + 3x3 esleme, mikro-benchmark icin) */\
static int recover_x_cbrt_naive2_##SFX(Fe_##SFX y1, Fe_##SFX y2,                                \
                                       Fq2_##SFX xR, Fq2_##SFX yR, Fq2_##SFX Bp,                \
                                       const Ctx_##SFX *ctx,                                    \
                                       Fq2_##SFX *x1_out, Fq2_##SFX *x2_out) {                  \
    Fq2_##SFX a1 = {fp_sub_##SFX(fp_mul_##SFX(y1, y1, ctx), Bp.c0, ctx), fp_neg_##SFX(Bp.c1, ctx)}; \
    Fq2_##SFX a2 = {fp_sub_##SFX(fp_mul_##SFX(y2, y2, ctx), Bp.c0, ctx), fp_neg_##SFX(Bp.c1, ctx)}; \
    Fq2_##SFX x1_b, x2_b;                                                                       \
    if (!fq2_cbrt_##SFX(a1, ctx, &x1_b)) return 0;                                              \
    if (!fq2_cbrt_##SFX(a2, ctx, &x2_b)) return 0;                                              \
    Fq2_##SFX c1[3] = {x1_b, fq2_scale_##SFX(x1_b, ctx->omega_m, ctx), fq2_scale_##SFX(x1_b, ctx->omega2_m, ctx)}; \
    Fq2_##SFX c2[3] = {x2_b, fq2_scale_##SFX(x2_b, ctx->omega_m, ctx), fq2_scale_##SFX(x2_b, ctx->omega2_m, ctx)}; \
    for (int i = 0; i < 3; i++) {                                                               \
        for (int j = 0; j < 3; j++) {                                                           \
            if (verify_sum_##SFX(c1[i], y1, c2[j], y2, xR, yR, Bp, ctx)) {                      \
                *x1_out = c1[i]; *x2_out = c2[j];                                               \
                return 1;                                                                       \
            }                                                                                   \
        }                                                                                       \
    }                                                                                           \
    return 0;                                                                                   \
}                                                                                               \
                                                                                                \
static int bezout_recover_from_roots_##SFX(const BezoutState_##SFX *st,                         \
                                           const Fe_##SFX *s_roots_in, int n_s_in,              \
                                           Fq2_##SFX xR, Fq2_##SFX yR, Fq2_##SFX Bp,            \
                                           const Ctx_##SFX *ctx,                                \
                                           SolPair_##SFX *sols, int max_sols) {                 \
    int n_sols = 0;                                                                             \
    Fe_##SFX s_roots[14];                                                                       \
    int n_s = n_s_in;                                                                           \
    for (int i = 0; i < n_s; i++) s_roots[i] = s_roots_in[i];                                   \
    /* Ozel durum Q2(s) == 0 adayini da ekle */                                                 \
    if (st->Q2.deg == 1 && !fe_is_zero_##SFX(&st->Q2.c[1])) {                                   \
        Fe_##SFX s_spec = fp_neg_##SFX(fp_mul_##SFX(st->Q2.c[0], fp_inv_##SFX(st->Q2.c[1], ctx), ctx), ctx); \
        int has = 0;                                                                            \
        for (int i = 0; i < n_s; i++) if (fe_eq_##SFX(&s_roots[i], &s_spec)) { has = 1; break; }\
        if (!has && n_s < 14) s_roots[n_s++] = s_spec;                                          \
    }                                                                                           \
    for (int i = 0; i < n_s; i++) {                                                             \
        Fe_##SFX sv = s_roots[i];                                                               \
        Fe_##SFX p2v = poly_eval_##SFX(&st->P2, sv, ctx);                                       \
        Fe_##SFX p1v = poly_eval_##SFX(&st->P1, sv, ctx);                                       \
        Fe_##SFX p0v = poly_eval_##SFX(&st->P0, sv, ctx);                                       \
        Fe_##SFX q2v = poly_eval_##SFX(&st->Q2, sv, ctx);                                       \
        Fe_##SFX q1v = poly_eval_##SFX(&st->Q1, sv, ctx);                                       \
        Fe_##SFX q0v = poly_eval_##SFX(&st->Q0, sv, ctx);                                       \
                                                                                                \
        Fe_##SFX m11 = fp_sub_##SFX(fp_add_##SFX(q0v, fp_mul_##SFX(p2v, q1v, ctx), ctx),        \
                                    fp_mul_##SFX(p1v, q2v, ctx), ctx);                          \
        Fe_##SFX m12 = fp_sub_##SFX(fp_mul_##SFX(p2v, q0v, ctx), fp_mul_##SFX(p0v, q2v, ctx), ctx); \
        Fe_##SFX l1  = fp_sub_##SFX(fp_mul_##SFX(q2v, m11, ctx), fp_mul_##SFX(q1v, q1v, ctx), ctx); \
        Fe_##SFX l0  = fp_sub_##SFX(fp_mul_##SFX(q2v, m12, ctx), fp_mul_##SFX(q1v, q0v, ctx), ctx); \
                                                                                                \
        Fe_##SFX p_cands[4];                                                                    \
        int n_p = 0;                                                                            \
        if (!fe_is_zero_##SFX(&q2v) && !fe_is_zero_##SFX(&l1)) {                                \
            p_cands[n_p++] = fp_neg_##SFX(fp_mul_##SFX(l0, fp_inv_##SFX(l1, ctx), ctx), ctx);   \
        } else if (!fe_is_zero_##SFX(&q2v)) {                                                   \
            Poly_##SFX qf = poly_zero_##SFX();                                                  \
            qf.deg = 2; qf.c[2] = q2v; qf.c[1] = q1v; qf.c[0] = q0v;                            \
            poly_trim_##SFX(&qf);                                                               \
            n_p = poly_roots_fq_##SFX(&qf, ctx, p_cands);                                       \
        } else if (!fe_is_zero_##SFX(&q1v)) {                                                   \
            p_cands[n_p++] = fp_neg_##SFX(fp_mul_##SFX(q0v, fp_inv_##SFX(q1v, ctx), ctx), ctx); \
        } else if (fe_is_zero_##SFX(&q0v)) {                                                    \
            Poly_##SFX cf = poly_zero_##SFX();                                                  \
            cf.deg = 3; cf.c[3] = ctx->r_mod; cf.c[2] = p2v; cf.c[1] = p1v; cf.c[0] = p0v;      \
            poly_trim_##SFX(&cf);                                                               \
            n_p = poly_roots_fq_##SFX(&cf, ctx, p_cands);                                       \
        }                                                                                       \
                                                                                                \
        for (int j = 0; j < n_p; j++) {                                                         \
            Fe_##SFX pv = p_cands[j];                                                           \
            Fe_##SFX h1v = fp_add_##SFX(fp_add_##SFX(fp_mul_##SFX(q2v, fp_mul_##SFX(pv, pv, ctx), ctx), \
                                                     fp_mul_##SFX(q1v, pv, ctx), ctx), q0v, ctx); \
            if (!fe_is_zero_##SFX(&h1v)) continue;                                              \
            Fe_##SFX h0v = fp_add_##SFX(fp_mul_##SFX(fp_add_##SFX(fp_mul_##SFX(fp_add_##SFX(pv, p2v, ctx), pv, ctx), p1v, ctx), pv, ctx), p0v, ctx); \
            if (!fe_is_zero_##SFX(&h0v)) continue;                                              \
            Fe_##SFX disc = fp_sub_##SFX(fp_mul_##SFX(sv, sv, ctx), fp_mul_##SFX(ctx->four_m, pv, ctx), ctx); \
            Fe_##SFX sq;                                                                        \
            if (!fp_sqrt_##SFX(disc, ctx, &sq)) continue;                                       \
            Fe_##SFX y1 = fp_mul_##SFX(fp_add_##SFX(sv, sq, ctx), ctx->inv2_m, ctx);            \
            Fe_##SFX y2 = fp_mul_##SFX(fp_sub_##SFX(sv, sq, ctx), ctx->inv2_m, ctx);            \
            Fq2_##SFX x1 = {0}, x2 = {0};                                                                   \
            if (!recover_x_cbrt_smart1_##SFX(y1, y2, xR, yR, Bp, ctx, &x1, &x2)) continue;      \
            if (!verify_sum_##SFX(x1, y1, x2, y2, xR, yR, Bp, ctx)) continue;                   \
            Fq2_##SFX t_dummy = {fe_zero_##SFX(), fe_zero_##SFX()};                             \
            push_sol_pair_##SFX(y1, x1, y2, x2, t_dummy, ctx, sols, &n_sols, max_sols);         \
        }                                                                                       \
    }                                                                                           \
    return n_sols;                                                                              \
}                                                                                               \
                                                                                                \
static int solve_bezout_symy3_##SFX(Fq2_##SFX xR, Fq2_##SFX yR, Fq2_##SFX Bp,                   \
                                    const Ctx_##SFX *ctx, SolPair_##SFX *sols, int max_sols) {  \
    BezoutState_##SFX st;                                                                       \
    bezout_build_resultant_##SFX(yR, Bp, ctx, &st);                                             \
    Fe_##SFX s_roots[12];                                                                       \
    int n_s = poly_roots_fq_##SFX(&st.res_poly, ctx, s_roots);                                  \
    return bezout_recover_from_roots_##SFX(&st, s_roots, n_s, xR, yR, Bp, ctx, sols, max_sols); \
}                                                                                               \
                                                                                                \
/* ============================================================================                 \
 * MOTOR 2 (BIZIM YONTEM): C11_TParam_RadicalFree                                               \
 *   Faz 1: Lineer s-elemesi + ayni bolmesiz 3x3 Bezout determinanti (deg 9)                    \
 *   Faz 2: Birebir ayni C11 Cantor-Zassenhaus (poly_roots_fq)                                  \
 *   Faz 3: t_1 -> t_0 -> s -> (y1, y2) -> KOKSUZ x_i = x_R*(y_i-t)/(-y_R-t) (0 kup-kok!)       \
 * ============================================================================ */              \
typedef struct {                                                                                \
    int is_y1_zero;                                                                             \
    Poly_##SFX A, B, C;                                                                         \
    Poly_##SFX P, Q, R;                                                                         \
    Poly_##SFX res_poly;                                                                        \
} TParamState_##SFX;                                                                            \
                                                                                                \
/* Ters-almasiz (0 fp_inv!) t0_hat = y1 * t0 donusumuyle t-Param resultant kurulumu */          \
static void tparam_build_resultant_##SFX(Fq2_##SFX xR, Fq2_##SFX yR, Fq2_##SFX Bp,              \
                                         const Ctx_##SFX *ctx, TParamState_##SFX *st) {         \
    Fq2_##SFX xR3 = fq2_mul_##SFX(fq2_sqr_##SFX(xR, ctx), xR, ctx);                             \
    Fq2_##SFX ByR = fq2_mul_##SFX(Bp, yR, ctx);                                                 \
    Fe_##SFX a0 = xR3.c0, a1 = xR3.c1;                                                          \
    Fe_##SFX y0 = yR.c0,  y1 = yR.c1;                                                           \
    Fe_##SFX b0 = Bp.c0,  b1 = Bp.c1;                                                           \
    Fe_##SFX d0 = ByR.c0, d1 = ByR.c1;                                                          \
    if (fe_is_zero_##SFX(&y1)) {                                                                \
        st->is_y1_zero = 1;                                                                     \
        st->res_poly = poly_zero_##SFX();                                                       \
        return;                                                                                 \
    }                                                                                           \
    st->is_y1_zero = 0;                                                                         \
    Fe_##SFX y1_2 = fp_mul_##SFX(y1, y1, ctx);                                                  \
    Fe_##SFX y1_3 = fp_mul_##SFX(y1_2, y1, ctx);                                                \
    Fe_##SFX y0y1 = fp_mul_##SFX(y0, y1, ctx);                                                  \
    Fe_##SFX three_y1 = fp_mul_##SFX(ctx->three_m, y1, ctx);                                    \
    Fe_##SFX three_y1_2 = fp_mul_##SFX(ctx->three_m, y1_2, ctx);                                \
    Fe_##SFX dy1_2 = fp_mul_##SFX(ctx->delta_m, y1_2, ctx);                                     \
    Fe_##SFX dy1_3 = fp_mul_##SFX(ctx->delta_m, y1_3, ctx);                                     \
                                                                                                \
    /* F1_hat(T) = A*T^2 + B*T + C,  T = y1 * t0 */                                             \
    st->A = poly_zero_##SFX();                                                                  \
    st->A.deg = 1; st->A.c[0] = three_y1; st->A.c[1] = ctx->three_m;                            \
    poly_trim_##SFX(&st->A);                                                                    \
                                                                                                \
    st->B = poly_zero_##SFX();                                                                  \
    st->B.deg = 1;                                                                              \
    st->B.c[0] = fp_mul_##SFX(three_y1, b1, ctx);                                               \
    st->B.c[1] = fp_mul_##SFX(ctx->six_m, fp_sub_##SFX(y0y1, a1, ctx), ctx);                    \
    poly_trim_##SFX(&st->B);                                                                    \
                                                                                                \
    st->C = poly_zero_##SFX();                                                                  \
    st->C.deg = 3;                                                                              \
    st->C.c[0] = fp_mul_##SFX(y1_2, d1, ctx);                                                   \
    st->C.c[1] = fp_mul_##SFX(three_y1_2, b0, ctx);                                             \
    st->C.c[2] = fp_mul_##SFX(ctx->three_m, dy1_3, ctx);                                        \
    st->C.c[3] = dy1_2;                                                                         \
    poly_trim_##SFX(&st->C);                                                                    \
                                                                                                \
    /* F0_hat(T) = T^3 + P*T^2 + Q*T + R */                                                     \
    st->P = poly_const_##SFX(fp_mul_##SFX(ctx->three_m, y0y1, ctx));                            \
                                                                                                \
    st->Q = poly_zero_##SFX();                                                                  \
    st->Q.deg = 2;                                                                              \
    st->Q.c[0] = fp_mul_##SFX(three_y1_2, b0, ctx);                                             \
    st->Q.c[1] = fp_mul_##SFX(ctx->six_m, fp_sub_##SFX(dy1_3, fp_mul_##SFX(a0, y1, ctx), ctx), ctx); \
    st->Q.c[2] = fp_mul_##SFX(ctx->three_m, dy1_2, ctx);                                        \
    poly_trim_##SFX(&st->Q);                                                                    \
                                                                                                \
    st->R = poly_zero_##SFX();                                                                  \
    st->R.deg = 2;                                                                              \
    st->R.c[0] = fp_mul_##SFX(y1_3, d0, ctx);                                                   \
    st->R.c[1] = fp_mul_##SFX(ctx->three_m, fp_mul_##SFX(dy1_3, b1, ctx), ctx);                 \
    st->R.c[2] = fp_mul_##SFX(ctx->three_m, fp_mul_##SFX(dy1_3, y0, ctx), ctx);                 \
    poly_trim_##SFX(&st->R);                                                                    \
                                                                                                \
    st->res_poly = poly_bezout_3x3_##SFX(&st->P, &st->Q, &st->R, &st->A, &st->B, &st->C, ctx);  \
}                                                                                               \
                                                                                                \
/* Bizim koksuz x_i kurtarmamiz: 1 F_{q^2} ters alma, 0 kup-kok! */                             \
static inline int recover_x_radical_free_##SFX(Fe_##SFX y1, Fe_##SFX y2, Fq2_##SFX t_ext,       \
                                               Fq2_##SFX xR, Fq2_##SFX yR, const Ctx_##SFX *ctx,\
                                               Fq2_##SFX *x1_out, Fq2_##SFX *x2_out) {          \
    Fq2_##SFX den = fq2_neg_##SFX(fq2_add_##SFX(yR, t_ext, ctx), ctx);                          \
    Fq2_##SFX inv_den;                                                                          \
    if (!fq2_inv_##SFX(den, ctx, &inv_den)) return 0;                                           \
    Fq2_##SFX factor = fq2_mul_##SFX(xR, inv_den, ctx);                                         \
    Fq2_##SFX dy1 = {fp_sub_##SFX(y1, t_ext.c0, ctx), fp_neg_##SFX(t_ext.c1, ctx)};             \
    Fq2_##SFX dy2 = {fp_sub_##SFX(y2, t_ext.c0, ctx), fp_neg_##SFX(t_ext.c1, ctx)};             \
    *x1_out = fq2_mul_##SFX(factor, dy1, ctx);                                                  \
    *x2_out = fq2_mul_##SFX(factor, dy2, ctx);                                                  \
    return 1;                                                                                   \
}                                                                                               \
                                                                                                \
static void tparam_try_add_##SFX(Fe_##SFX t0, Fe_##SFX t1, Fe_##SFX s,                          \
                                 Fq2_##SFX xR, Fq2_##SFX yR, Fq2_##SFX Bp, const Ctx_##SFX *ctx,\
                                 SolPair_##SFX *sols, int *n_sols, int max_sols) {              \
    Fe_##SFX t0_2 = fp_mul_##SFX(t0, t0, ctx);                                                  \
    Fe_##SFX t1_2 = fp_mul_##SFX(t1, t1, ctx);                                                  \
    Fe_##SFX p = fp_add_##SFX(fp_mul_##SFX(ctx->three_m,                                        \
                              fp_add_##SFX(t0_2, fp_mul_##SFX(ctx->delta_m, t1_2, ctx), ctx), ctx), \
                              fp_mul_##SFX(yR.c0, s, ctx), ctx);                                \
    Fe_##SFX disc = fp_sub_##SFX(fp_mul_##SFX(s, s, ctx), fp_mul_##SFX(ctx->four_m, p, ctx), ctx); \
    Fe_##SFX sq;                                                                                \
    if (!fp_sqrt_##SFX(disc, ctx, &sq)) return;                                                 \
    Fe_##SFX y1 = fp_mul_##SFX(fp_add_##SFX(s, sq, ctx), ctx->inv2_m, ctx);                     \
    Fe_##SFX y2 = fp_mul_##SFX(fp_sub_##SFX(s, sq, ctx), ctx->inv2_m, ctx);                     \
    Fq2_##SFX t_ext = {t0, t1};                                                                 \
    Fq2_##SFX x1 = {0}, x2 = {0};                                                                           \
    if (!recover_x_radical_free_##SFX(y1, y2, t_ext, xR, yR, ctx, &x1, &x2)) return;            \
    if (!verify_sum_##SFX(x1, y1, x2, y2, xR, yR, Bp, ctx)) return;                             \
    push_sol_pair_##SFX(y1, x1, y2, x2, t_ext, ctx, sols, n_sols, max_sols);                    \
}                                                                                               \
                                                                                                \
static int tparam_recover_from_roots_##SFX(const TParamState_##SFX *st,                         \
                                           const Fe_##SFX *t1_roots_in, int n_t1_in,            \
                                           Fq2_##SFX xR, Fq2_##SFX yR, Fq2_##SFX Bp,            \
                                           const Ctx_##SFX *ctx,                                \
                                           SolPair_##SFX *sols, int max_sols) {                 \
    int n_sols = 0;                                                                             \
    if (st->is_y1_zero) {                                                                       \
        Fq2_##SFX xR3 = fq2_mul_##SFX(fq2_sqr_##SFX(xR, ctx), xR, ctx);                         \
        Fq2_##SFX ByR = fq2_mul_##SFX(Bp, yR, ctx);                                             \
        Fe_##SFX a0 = xR3.c0, a1 = xR3.c1, y0 = yR.c0, b0 = Bp.c0, b1 = Bp.c1, d0 = ByR.c0, d1 = ByR.c1; \
        if (!fe_is_zero_##SFX(&a1)) {                                                           \
            Fe_##SFX inv_a1 = fp_inv_##SFX(a1, ctx);                                            \
            Poly_##SFX f = poly_zero_##SFX(); f.deg = 3; f.c[3] = ctx->r_mod;                   \
            f.c[2] = fp_mul_##SFX(ctx->three_m, y0, ctx);                                       \
            f.c[1] = fp_sub_##SFX(fp_mul_##SFX(ctx->three_m, b0, ctx),                          \
                                  fp_mul_##SFX(a0, fp_mul_##SFX(fp_mul_##SFX(ctx->three_m, b1, ctx), inv_a1, ctx), ctx), ctx); \
            f.c[0] = fp_sub_##SFX(d0, fp_mul_##SFX(a0, fp_mul_##SFX(d1, inv_a1, ctx), ctx), ctx); \
            poly_trim_##SFX(&f);                                                                \
            Fe_##SFX rts[4]; int nr = poly_roots_fq_##SFX(&f, ctx, rts);                        \
            for (int i = 0; i < nr; i++) {                                                      \
                Fe_##SFX t0 = rts[i];                                                           \
                Fe_##SFX s = fp_neg_##SFX(fp_mul_##SFX(fp_add_##SFX(fp_mul_##SFX(fp_mul_##SFX(ctx->three_m, b1, ctx), t0, ctx), d1, ctx), inv_a1, ctx), ctx); \
                tparam_try_add_##SFX(t0, fe_zero_##SFX(), s, xR, yR, Bp, ctx, sols, &n_sols, max_sols); \
            }                                                                                   \
            Fe_##SFX ratio = fp_mul_##SFX(a0, inv_a1, ctx);                                     \
            Poly_##SFX f2 = poly_zero_##SFX(); f2.deg = 3;                                      \
            f2.c[3] = fp_neg_##SFX(fp_mul_##SFX(ratio, ctx->delta_m, ctx), ctx);                \
            f2.c[2] = fp_mul_##SFX(fp_mul_##SFX(ctx->three_m, ctx->delta_m, ctx), y0, ctx);     \
            f2.c[1] = fp_sub_##SFX(fp_mul_##SFX(fp_mul_##SFX(ctx->three_m, ctx->delta_m, ctx), b1, ctx), \
                                   fp_mul_##SFX(ratio, fp_mul_##SFX(ctx->three_m, b0, ctx), ctx), ctx); \
            f2.c[0] = fp_sub_##SFX(d0, fp_mul_##SFX(ratio, d1, ctx), ctx);                      \
            poly_trim_##SFX(&f2);                                                               \
            nr = poly_roots_fq_##SFX(&f2, ctx, rts);                                            \
            for (int i = 0; i < nr; i++) {                                                      \
                Fe_##SFX t1 = rts[i];                                                           \
                Fe_##SFX t1_3 = fp_mul_##SFX(fp_mul_##SFX(t1, t1, ctx), t1, ctx);               \
                Fe_##SFX num = fp_add_##SFX(fp_add_##SFX(fp_mul_##SFX(ctx->delta_m, t1_3, ctx), \
                                            fp_mul_##SFX(fp_mul_##SFX(ctx->three_m, b0, ctx), t1, ctx), ctx), d1, ctx); \
                Fe_##SFX s = fp_neg_##SFX(fp_mul_##SFX(num, inv_a1, ctx), ctx);                 \
                tparam_try_add_##SFX(fe_zero_##SFX(), t1, s, xR, yR, Bp, ctx, sols, &n_sols, max_sols); \
            }                                                                                   \
        }                                                                                       \
        return n_sols;                                                                          \
    }                                                                                           \
    Fe_##SFX t1_roots[14];                                                                      \
    int n_t1 = n_t1_in;                                                                         \
    for (int i = 0; i < n_t1; i++) t1_roots[i] = t1_roots_in[i];                                \
    Fe_##SFX t1_spec = fp_neg_##SFX(yR.c1, ctx);                                                \
    int has_spec = 0;                                                                           \
    for (int i = 0; i < n_t1; i++) if (fe_eq_##SFX(&t1_roots[i], &t1_spec)) { has_spec = 1; break; } \
    if (!has_spec && n_t1 < 14) t1_roots[n_t1++] = t1_spec;                                     \
                                                                                                \
    int inv_y1_ready = 0;                                                                       \
    Fe_##SFX inv_y1 = fe_zero_##SFX();                                                          \
    Fe_##SFX inv_y1_2 = fe_zero_##SFX();                                                        \
    for (int i = 0; i < n_t1; i++) {                                                            \
        Fe_##SFX t1 = t1_roots[i];                                                              \
        Fe_##SFX Av = poly_eval_##SFX(&st->A, t1, ctx);                                         \
        Fe_##SFX Bv = poly_eval_##SFX(&st->B, t1, ctx);                                         \
        Fe_##SFX Cv = poly_eval_##SFX(&st->C, t1, ctx);                                         \
        Fe_##SFX Pv = poly_eval_##SFX(&st->P, t1, ctx);                                         \
        Fe_##SFX Qv = poly_eval_##SFX(&st->Q, t1, ctx);                                         \
        Fe_##SFX Rv = poly_eval_##SFX(&st->R, t1, ctx);                                         \
                                                                                                \
        Fe_##SFX m11 = fp_sub_##SFX(fp_add_##SFX(Cv, fp_mul_##SFX(Pv, Bv, ctx), ctx),           \
                                    fp_mul_##SFX(Qv, Av, ctx), ctx);                            \
        Fe_##SFX m12 = fp_sub_##SFX(fp_mul_##SFX(Pv, Cv, ctx), fp_mul_##SFX(Rv, Av, ctx), ctx); \
        Fe_##SFX l1  = fp_sub_##SFX(fp_mul_##SFX(Av, m11, ctx), fp_mul_##SFX(Bv, Bv, ctx), ctx);\
        Fe_##SFX l0  = fp_sub_##SFX(fp_mul_##SFX(Av, m12, ctx), fp_mul_##SFX(Bv, Cv, ctx), ctx);\
                                                                                                \
        Fe_##SFX t0h_cands[4];                                                                  \
        int n_t0 = 0;                                                                           \
        if (!fe_is_zero_##SFX(&Av) && !fe_is_zero_##SFX(&l1)) {                                 \
            t0h_cands[n_t0++] = fp_neg_##SFX(fp_mul_##SFX(l0, fp_inv_##SFX(l1, ctx), ctx), ctx);\
        } else if (!fe_is_zero_##SFX(&Av)) {                                                    \
            Poly_##SFX qf = poly_zero_##SFX(); qf.deg = 2; qf.c[2] = Av; qf.c[1] = Bv; qf.c[0] = Cv; \
            poly_trim_##SFX(&qf);                                                               \
            n_t0 = poly_roots_fq_##SFX(&qf, ctx, t0h_cands);                                    \
        } else if (!fe_is_zero_##SFX(&Bv)) {                                                    \
            t0h_cands[n_t0++] = fp_neg_##SFX(fp_mul_##SFX(Cv, fp_inv_##SFX(Bv, ctx), ctx), ctx);\
        } else if (fe_is_zero_##SFX(&Cv)) {                                                     \
            Poly_##SFX cf = poly_zero_##SFX(); cf.deg = 3; cf.c[3] = ctx->r_mod; cf.c[2] = Pv; cf.c[1] = Qv; cf.c[0] = Rv; \
            poly_trim_##SFX(&cf);                                                               \
            n_t0 = poly_roots_fq_##SFX(&cf, ctx, t0h_cands);                                    \
        }                                                                                       \
                                                                                                \
        for (int j = 0; j < n_t0; j++) {                                                        \
            Fe_##SFX t0h = t0h_cands[j];                                                        \
            Fe_##SFX f1v = fp_add_##SFX(fp_add_##SFX(fp_mul_##SFX(Av, fp_mul_##SFX(t0h, t0h, ctx), ctx), \
                                                     fp_mul_##SFX(Bv, t0h, ctx), ctx), Cv, ctx);\
            if (!fe_is_zero_##SFX(&f1v)) continue;                                              \
            Fe_##SFX f0v = fp_add_##SFX(fp_mul_##SFX(fp_add_##SFX(fp_mul_##SFX(fp_add_##SFX(t0h, Pv, ctx), t0h, ctx), Qv, ctx), t0h, ctx), Rv, ctx); \
            if (!fe_is_zero_##SFX(&f0v)) continue;                                              \
            if (!inv_y1_ready) {                                                                \
                inv_y1 = fp_inv_##SFX(yR.c1, ctx);                                              \
                inv_y1_2 = fp_mul_##SFX(inv_y1, inv_y1, ctx);                                   \
                inv_y1_ready = 1;                                                               \
            }                                                                                   \
            Fe_##SFX t0 = fp_mul_##SFX(t0h, inv_y1, ctx);                                       \
            Fe_##SFX s = fp_neg_##SFX(fp_mul_##SFX(fp_mul_##SFX(ctx->six_m, fp_mul_##SFX(t0h, t1, ctx), ctx), inv_y1_2, ctx), ctx); \
            tparam_try_add_##SFX(t0, t1, s, xR, yR, Bp, ctx, sols, &n_sols, max_sols);          \
        }                                                                                       \
    }                                                                                           \
    return n_sols;                                                                              \
}                                                                                               \
                                                                                                \
static int solve_tparam_rf_##SFX(Fq2_##SFX xR, Fq2_##SFX yR, Fq2_##SFX Bp,                      \
                                 const Ctx_##SFX *ctx, SolPair_##SFX *sols, int max_sols) {     \
    TParamState_##SFX st;                                                                       \
    tparam_build_resultant_##SFX(xR, yR, Bp, ctx, &st);                                         \
    Fe_##SFX t1_roots[12];                                                                      \
    int n_t1 = st.is_y1_zero ? 0 : poly_roots_fq_##SFX(&st.res_poly, ctx, t1_roots);            \
    return tparam_recover_from_roots_##SFX(&st, t1_roots, n_t1, xR, yR, Bp, ctx, sols, max_sols); \
}

DEFINE_RACE_ENGINE(64,  1)
DEFINE_RACE_ENGINE(128, 2)
DEFINE_RACE_ENGINE(256, 4)
DEFINE_RACE_ENGINE(384, 6)

/* ------------------ Hedef Yapisi & Basa Bas Yarisi Calistirici ------------------ */

typedef struct {
    int nlimbs;
    u64 q[6], delta[6];
    u64 bp0[6], bp1[6];
    u64 xr0[6], xr1[6];
    u64 yr0[6], yr1[6];
} RawTarget;

typedef struct {
    int engine_limbs;
    size_t n_targets;
    int reps;
    int xrec_reps;
    int hits;
    int total_pairs;
    int exact_root_matches;
    int exact_point_matches;
    /* End-to-end (us / hedef) */
    double us_bezout_total;
    double us_tparam_total;
    /* Ayristirilmis faz sureleri (us / hedef) */
    double us_bezout_res;
    double us_bezout_cz;
    double us_bezout_rec;
    double us_tparam_res;
    double us_tparam_cz;
    double us_tparam_rec;
    /* Saf x_i nokta kurtarma mikro-benchmarki (us / cozum cifti) */
    int n_xrec_samples;
    double us_xrec_radical_free;
    double us_xrec_cbrt_smart1;
    double us_xrec_cbrt_naive2;
    u64 sink;
} RaceReport;

#define RUN_RACE_BATCH(SFX, N) do {                                                             \
    Ctx_##SFX ctx;                                                                              \
    Fq2_##SFX *Bp_arr = (Fq2_##SFX *)malloc(n_rows * sizeof(Fq2_##SFX));                        \
    Fq2_##SFX *xR_arr = (Fq2_##SFX *)malloc(n_rows * sizeof(Fq2_##SFX));                        \
    Fq2_##SFX *yR_arr = (Fq2_##SFX *)malloc(n_rows * sizeof(Fq2_##SFX));                        \
    ctx_init_##SFX(&ctx, rows[0].q, rows[0].delta);                                             \
    for (size_t i = 0; i < n_rows; i++) {                                                       \
        Fe_##SFX t;                                                                             \
        for (int k = 0; k < N; k++) { t.v[k] = rows[i].bp0[k]; } Bp_arr[i].c0 = fp_to_mont_##SFX(t, &ctx); \
        for (int k = 0; k < N; k++) { t.v[k] = rows[i].bp1[k]; } Bp_arr[i].c1 = fp_to_mont_##SFX(t, &ctx); \
        for (int k = 0; k < N; k++) { t.v[k] = rows[i].xr0[k]; } xR_arr[i].c0 = fp_to_mont_##SFX(t, &ctx); \
        for (int k = 0; k < N; k++) { t.v[k] = rows[i].xr1[k]; } xR_arr[i].c1 = fp_to_mont_##SFX(t, &ctx); \
        for (int k = 0; k < N; k++) { t.v[k] = rows[i].yr0[k]; } yR_arr[i].c0 = fp_to_mont_##SFX(t, &ctx); \
        for (int k = 0; k < N; k++) { t.v[k] = rows[i].yr1[k]; } yR_arr[i].c1 = fp_to_mont_##SFX(t, &ctx); \
    }                                                                                           \
                                                                                                \
    /* 1) Dogrulama + %100 birebir kok & nokta eslesmesi + x_i mikro-benchmark ornekleri */     \
    SolPair_##SFX *xrec_sols = (SolPair_##SFX *)malloc((n_rows * 10 + 16) * sizeof(SolPair_##SFX)); \
    size_t *xrec_idx = (size_t *)malloc((n_rows * 10 + 16) * sizeof(size_t));                    \
    int n_xrec = 0;                                                                             \
    for (size_t i = 0; i < n_rows; i++) {                                                       \
        SolPair_##SFX sb[16], stp[16];                                                          \
        int nb = solve_bezout_symy3_##SFX(xR_arr[i], yR_arr[i], Bp_arr[i], &ctx, sb, 16);       \
        int nt = solve_tparam_rf_##SFX(xR_arr[i], yR_arr[i], Bp_arr[i], &ctx, stp, 16);         \
        sort_sols_##SFX(sb, nb);                                                                \
        sort_sols_##SFX(stp, nt);                                                               \
        if (nb != nt) {                                                                         \
            fprintf(stderr, "HATA: Motor cozum sayisi uyusmazligi hedef #%zu (bezout=%d, tparam=%d)\n", i, nb, nt); \
            exit(2);                                                                            \
        }                                                                                       \
        int match_y = 1, match_xy = 1;                                                          \
        for (int a = 0; a < nt; a++) {                                                          \
            if (!fe_eq_##SFX(&sb[a].y_lo, &stp[a].y_lo) || !fe_eq_##SFX(&sb[a].y_hi, &stp[a].y_hi)) match_y = 0; \
            if (!fq2_eq_##SFX(sb[a].x_lo, stp[a].x_lo) || !fq2_eq_##SFX(sb[a].x_hi, stp[a].x_hi)) match_xy = 0; \
        }                                                                                       \
        if (!match_y || !match_xy) {                                                            \
            fprintf(stderr, "HATA: Motor kok/nokta uyusmazligi hedef #%zu (y=%d, xy=%d)\n", i, match_y, match_xy); \
            exit(3);                                                                            \
        }                                                                                       \
        rep.exact_root_matches++;                                                               \
        rep.exact_point_matches++;                                                              \
        if (nt > 0) rep.hits++;                                                                 \
        rep.total_pairs += nt;                                                                  \
        for (int a = 0; a < nt; a++) {                                                          \
            xrec_sols[n_xrec] = stp[a];                                                         \
            xrec_idx[n_xrec] = i;                                                               \
            n_xrec++;                                                                           \
        }                                                                                       \
        if (dump_sols) {                                                                        \
            printf("SOL %zu", i);                                                               \
            for (int a = 0; a < nt; a++) {                                                      \
                printf(" ");                                                                    \
                print_hex_limbs(stp[a].y_lo.v, N);                                              \
                printf(":");                                                                    \
                print_hex_limbs(stp[a].y_hi.v, N);                                              \
            }                                                                                   \
            printf("\n");                                                                       \
        }                                                                                       \
    }                                                                                           \
                                                                                                \
    /* 2) Warmup + Interleaved End-to-end saf C11-vs-C11 zamanlama (CPU frekans sapmasi = 0) */ \
    SolPair_##SFX sols_tmp[16];                                                                 \
    for (size_t i = 0; i < n_rows; i++) {                                                       \
        rep.sink += (u64)solve_bezout_symy3_##SFX(xR_arr[i], yR_arr[i], Bp_arr[i], &ctx, sols_tmp, 16); \
        rep.sink += (u64)solve_tparam_rf_##SFX(xR_arr[i], yR_arr[i], Bp_arr[i], &ctx, sols_tmp, 16); \
    }                                                                                           \
    double el_bez = 0.0, el_tp = 0.0;                                                           \
    for (int r = 0; r < reps; r++) {                                                            \
        double t0 = now_sec();                                                                  \
        for (size_t i = 0; i < n_rows; i++) {                                                   \
            rep.sink += (u64)solve_bezout_symy3_##SFX(xR_arr[i], yR_arr[i], Bp_arr[i], &ctx, sols_tmp, 16); \
        }                                                                                       \
        double t1 = now_sec();                                                                  \
        for (size_t i = 0; i < n_rows; i++) {                                                   \
            rep.sink += (u64)solve_tparam_rf_##SFX(xR_arr[i], yR_arr[i], Bp_arr[i], &ctx, sols_tmp, 16); \
        }                                                                                       \
        double t2 = now_sec();                                                                  \
        el_bez += (t1 - t0);                                                                    \
        el_tp  += (t2 - t1);                                                                    \
    }                                                                                           \
    rep.us_bezout_total = (el_bez * 1e6) / ((double)reps * (double)n_rows);                     \
    rep.us_tparam_total = (el_tp * 1e6) / ((double)reps * (double)n_rows);                      \
                                                                                                \
    /* 3) Interleaved Ayristirilmis faz sureleri: Faz 1 (Resultant), Faz 2 (CZ), Faz 3 (Kurtarma) */ \
    BezoutState_##SFX *bst = (BezoutState_##SFX *)malloc(n_rows * sizeof(BezoutState_##SFX));   \
    TParamState_##SFX *tst = (TParamState_##SFX *)malloc(n_rows * sizeof(TParamState_##SFX));   \
    Fe_##SFX (*b_roots)[12] = (Fe_##SFX (*)[12])malloc(n_rows * sizeof(Fe_##SFX[12]));          \
    Fe_##SFX (*t_roots)[12] = (Fe_##SFX (*)[12])malloc(n_rows * sizeof(Fe_##SFX[12]));          \
    int *b_nr = (int *)malloc(n_rows * sizeof(int));                                            \
    int *t_nr = (int *)malloc(n_rows * sizeof(int));                                            \
                                                                                                \
    int res_reps = reps * 50;                                                                   \
    double el_bres = 0.0, el_tres = 0.0;                                                        \
    for (int r = 0; r < res_reps; r++) {                                                        \
        double t0 = now_sec();                                                                  \
        for (size_t i = 0; i < n_rows; i++) {                                                   \
            bezout_build_resultant_##SFX(yR_arr[i], Bp_arr[i], &ctx, &bst[i]);                  \
            rep.sink += bst[i].res_poly.c[0].v[0];                                              \
        }                                                                                       \
        double t1 = now_sec();                                                                  \
        for (size_t i = 0; i < n_rows; i++) {                                                   \
            tparam_build_resultant_##SFX(xR_arr[i], yR_arr[i], Bp_arr[i], &ctx, &tst[i]);       \
            rep.sink += tst[i].res_poly.c[0].v[0];                                              \
        }                                                                                       \
        double t2 = now_sec();                                                                  \
        el_bres += (t1 - t0);                                                                   \
        el_tres += (t2 - t1);                                                                   \
    }                                                                                           \
    rep.us_bezout_res = (el_bres * 1e6) / ((double)res_reps * (double)n_rows);                  \
    rep.us_tparam_res = (el_tres * 1e6) / ((double)res_reps * (double)n_rows);                  \
                                                                                                \
    double el_bcz = 0.0, el_tcz = 0.0;                                                          \
    for (int r = 0; r < reps; r++) {                                                            \
        double t0 = now_sec();                                                                  \
        for (size_t i = 0; i < n_rows; i++) {                                                   \
            b_nr[i] = poly_roots_fq_##SFX(&bst[i].res_poly, &ctx, b_roots[i]);                  \
            rep.sink += (u64)b_nr[i];                                                           \
        }                                                                                       \
        double t1 = now_sec();                                                                  \
        for (size_t i = 0; i < n_rows; i++) {                                                   \
            t_nr[i] = tst[i].is_y1_zero ? 0 : poly_roots_fq_##SFX(&tst[i].res_poly, &ctx, t_roots[i]); \
            rep.sink += (u64)t_nr[i];                                                           \
        }                                                                                       \
        double t2 = now_sec();                                                                  \
        el_bcz += (t1 - t0);                                                                    \
        el_tcz += (t2 - t1);                                                                    \
    }                                                                                           \
    rep.us_bezout_cz = (el_bcz * 1e6) / ((double)reps * (double)n_rows);                        \
    rep.us_tparam_cz = (el_tcz * 1e6) / ((double)reps * (double)n_rows);                        \
                                                                                                \
    int rec_reps = reps * 5;                                                                    \
    double el_brec = 0.0, el_trec = 0.0;                                                        \
    for (int r = 0; r < rec_reps; r++) {                                                        \
        double t0 = now_sec();                                                                  \
        for (size_t i = 0; i < n_rows; i++) {                                                   \
            rep.sink += (u64)bezout_recover_from_roots_##SFX(&bst[i], b_roots[i], b_nr[i],      \
                                                             xR_arr[i], yR_arr[i], Bp_arr[i], &ctx, sols_tmp, 16); \
        }                                                                                       \
        double t1 = now_sec();                                                                  \
        for (size_t i = 0; i < n_rows; i++) {                                                   \
            rep.sink += (u64)tparam_recover_from_roots_##SFX(&tst[i], t_roots[i], t_nr[i],      \
                                                             xR_arr[i], yR_arr[i], Bp_arr[i], &ctx, sols_tmp, 16); \
        }                                                                                       \
        double t2 = now_sec();                                                                  \
        el_brec += (t1 - t0);                                                                   \
        el_trec += (t2 - t1);                                                                   \
    }                                                                                           \
    rep.us_bezout_rec = (el_brec * 1e6) / ((double)rec_reps * (double)n_rows);                  \
    rep.us_tparam_rec = (el_trec * 1e6) / ((double)rec_reps * (double)n_rows);                  \
                                                                                                \
    /* 4) Interleaved Saf x_i nokta kurtarma mikro-benchmarki */                                \
    rep.n_xrec_samples = n_xrec;                                                                \
    if (n_xrec > 0) {                                                                           \
        int rf_mult = 20;                                                                       \
        double el_rf = 0.0, el_c1 = 0.0, el_c2 = 0.0;                                           \
        for (int r = 0; r < xrec_reps; r++) {                                                   \
            double t0 = now_sec();                                                              \
            for (int m = 0; m < rf_mult; m++) {                                                 \
                for (int k = 0; k < n_xrec; k++) {                                              \
                    size_t idx = xrec_idx[k];                                                   \
                    Fq2_##SFX x1 = {0}, x2 = {0};                                                           \
                    int ok = recover_x_radical_free_##SFX(xrec_sols[k].y_lo_m, xrec_sols[k].y_hi_m, \
                                                          xrec_sols[k].t_m, xR_arr[idx], yR_arr[idx], &ctx, &x1, &x2); \
                    rep.sink += (u64)ok ^ x1.c0.v[0] ^ x2.c0.v[0];                              \
                }                                                                               \
            }                                                                                   \
            double t1 = now_sec();                                                              \
            for (int k = 0; k < n_xrec; k++) {                                                  \
                size_t idx = xrec_idx[k];                                                       \
                Fq2_##SFX x1 = {0}, x2 = {0};                                                               \
                int ok = recover_x_cbrt_smart1_##SFX(xrec_sols[k].y_lo_m, xrec_sols[k].y_hi_m,  \
                                                     xR_arr[idx], yR_arr[idx], Bp_arr[idx], &ctx, &x1, &x2); \
                rep.sink += (u64)ok ^ x1.c0.v[0] ^ x2.c0.v[0];                                  \
            }                                                                                   \
            double t2 = now_sec();                                                              \
            for (int k = 0; k < n_xrec; k++) {                                                  \
                size_t idx = xrec_idx[k];                                                       \
                Fq2_##SFX x1 = {0}, x2 = {0};                                                               \
                int ok = recover_x_cbrt_naive2_##SFX(xrec_sols[k].y_lo_m, xrec_sols[k].y_hi_m,  \
                                                     xR_arr[idx], yR_arr[idx], Bp_arr[idx], &ctx, &x1, &x2); \
                rep.sink += (u64)ok ^ x1.c0.v[0] ^ x2.c0.v[0];                                  \
            }                                                                                   \
            double t3 = now_sec();                                                              \
            el_rf += (t1 - t0);                                                                 \
            el_c1 += (t2 - t1);                                                                 \
            el_c2 += (t3 - t2);                                                                 \
        }                                                                                       \
        rep.us_xrec_radical_free = (el_rf * 1e6) / ((double)xrec_reps * (double)rf_mult * (double)n_xrec); \
        rep.us_xrec_cbrt_smart1  = (el_c1 * 1e6) / ((double)xrec_reps * (double)n_xrec);        \
        rep.us_xrec_cbrt_naive2  = (el_c2 * 1e6) / ((double)xrec_reps * (double)n_xrec);        \
    }                                                                                           \
                                                                                                \
    free(bst); free(tst); free(b_roots); free(t_roots); free(b_nr); free(t_nr);                 \
    free(xrec_sols); free(xrec_idx);                                                            \
    free(Bp_arr); free(xR_arr); free(yR_arr);                                                   \
} while (0)

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Kullanim: %s <targets_hex.tsv> [bench_reps] [xrec_reps] [dump_sols:0|1]\n", argv[0]);
        return 1;
    }
    const char *path = argv[1];
    int reps = (argc >= 3) ? atoi(argv[2]) : 10;
    int xrec_reps = (argc >= 4) ? atoi(argv[3]) : 50;
    int dump_sols = (argc >= 5) ? atoi(argv[4]) : 0;
    if (reps < 1) reps = 1;
    if (xrec_reps < 1) xrec_reps = 1;

    FILE *fp = fopen(path, "r");
    if (!fp) { perror("fopen"); return 1; }

    size_t cap = 256, n_rows = 0;
    RawTarget *rows = (RawTarget *)malloc(cap * sizeof(RawTarget));
    if (!rows) { fclose(fp); return 1; }

    char line[2048];
    while (fgets(line, sizeof(line), fp)) {
        if (line[0] == '#' || line[0] == '\n' || line[0] == '\r') continue;
        char toks[8][256];
        if (sscanf(line, "%255s %255s %255s %255s %255s %255s %255s %255s",
                   toks[0], toks[1], toks[2], toks[3],
                   toks[4], toks[5], toks[6], toks[7]) != 8) {
            continue;
        }
        if (n_rows == cap) {
            cap *= 2;
            rows = (RawTarget *)realloc(rows, cap * sizeof(RawTarget));
        }
        RawTarget *rt = &rows[n_rows];
        if (!parse_hex_limbs(toks[0], rt->q, 6) ||
            !parse_hex_limbs(toks[1], rt->delta, 6) ||
            !parse_hex_limbs(toks[2], rt->bp0, 6) ||
            !parse_hex_limbs(toks[3], rt->bp1, 6) ||
            !parse_hex_limbs(toks[4], rt->xr0, 6) ||
            !parse_hex_limbs(toks[5], rt->xr1, 6) ||
            !parse_hex_limbs(toks[6], rt->yr0, 6) ||
            !parse_hex_limbs(toks[7], rt->yr1, 6)) {
            fprintf(stderr, "Hex ayristirma hatasi (satir %zu)\n", n_rows);
            free(rows); fclose(fp); return 1;
        }
        int el = effective_limbs(rt->q, 6);
        rt->nlimbs = (el <= 1) ? 1 : (el <= 2) ? 2 : (el <= 4) ? 4 : 6;
        n_rows++;
    }
    fclose(fp);

    if (n_rows == 0) {
        fprintf(stderr, "Hedef bulunamadi.\n");
        free(rows);
        return 1;
    }

    RaceReport rep;
    memset(&rep, 0, sizeof(rep));
    rep.engine_limbs = rows[0].nlimbs;
    rep.n_targets = n_rows;
    rep.reps = reps;
    rep.xrec_reps = xrec_reps;

    if (rep.engine_limbs == 1)      RUN_RACE_BATCH(64,  1);
    else if (rep.engine_limbs == 2) RUN_RACE_BATCH(128, 2);
    else if (rep.engine_limbs == 4) RUN_RACE_BATCH(256, 4);
    else                            RUN_RACE_BATCH(384, 6);

    printf("RACE engine_limbs=%d n_targets=%zu reps=%d xrec_reps=%d hits=%d total_pairs=%d "
           "exact_root_matches=%d exact_point_matches=%d "
           "us_bezout_total=%.4f us_tparam_total=%.4f "
           "us_bezout_res=%.4f us_bezout_cz=%.4f us_bezout_rec=%.4f "
           "us_tparam_res=%.4f us_tparam_cz=%.4f us_tparam_rec=%.4f "
           "n_xrec_samples=%d us_xrec_rf=%.4f us_xrec_cbrt1=%.4f us_xrec_cbrt2=%.4f "
           "sink=%llu\n",
           rep.engine_limbs, rep.n_targets, rep.reps, rep.xrec_reps,
           rep.hits, rep.total_pairs, rep.exact_root_matches, rep.exact_point_matches,
           rep.us_bezout_total, rep.us_tparam_total,
           rep.us_bezout_res, rep.us_bezout_cz, rep.us_bezout_rec,
           rep.us_tparam_res, rep.us_tparam_cz, rep.us_tparam_rec,
           rep.n_xrec_samples, rep.us_xrec_radical_free, rep.us_xrec_cbrt_smart1, rep.us_xrec_cbrt_naive2,
           (unsigned long long)rep.sink);

    free(rows);
    return 0;
}

# Universal Quadratic–Cubic Resultant and Radical-Free Reconstruction for All $T_m$ ($j=0$) Elliptic Curve Summation Families

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20(0%20sorry)-brightgreen.svg)](lean4/BezoutVsTParam.lean)
[![C11](https://img.shields.io/badge/C11-Multi--Limb%20CIOS%20Montgomery-orange.svg)](src/c11_bezout_vs_tparam_256_384.c)

This repository accompanies the paper:

> **A Universal Quadratic–Cubic Resultant and Radical-Free Reconstruction for All $y$-Coordinate Summation Families $T_3 \subset T_4 \subset \dots \subset T_m$ on $j=0$ Elliptic Curves**  
> Enes Subas (2026) — [PDF](paper/paper.pdf) | [LaTeX Source](paper/paper.tex)

---

## Overview & Key Contributions

On any $j$-invariant~$0$ elliptic curve $E_B : y^2 = x^3 + B$ (including real sextic twists `BN254` $\mathbb{G}_2$ and `BLS12-381` $\mathbb{G}_2$ over $\mathbb{F}_{q^2}$), the coordinate ring satisfies $x^3 = Y := y^2 - B$. Consequently, **every** rational intersection curve $y\,Q(x) = P(x)$ defining the $m$-point summation family $T_m$ ($m \ge 3$) reduces modulo $x^{3k+r} = Y^k x^r$ ($r \in \{0,1,2\}$) to a single **quadratic-in-$x$** relation:
$$A(y)\,x^2 + M(y)\,x - U(y) = 0, \qquad x^3 = Y = y^2 - B.$$

This yields two universal algebraic theorems formalized in pure **Lean 4.36.0** (zero Mathlib, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms) and benchmarked in a zero-dependency multi-limb C11 engine:

1. **Universal Quadratic–Cubic Resultant & Radical-Free Reconstruction (All $m \ge 3$):**
   $$\operatorname{Res}_x\!\bigl(x^3 - Y,\; A x^2 + M x - U\bigr) = A^3 Y^2 + 3 A M U Y + M^3 Y - U^3 = 0,$$
   $$\bigl(A(y_i) U(y_i) + M(y_i)^2\bigr)\,x_i = A(y_i)^2 Y_i + M(y_i) U(y_i) \quad\Longrightarrow\quad x_i = \frac{A^2 Y_i + M U}{A U + M^2}.$$
   - Unifies **$T_3$** (chord), **$T_4$** (parabola), **$T_5$**, **$T_6$**, **$T_7$**, and **all $T_m$** ($m \ge 3$) under a single closed resultant and a single **zero-cube-root** abscissa recovery formula.
   - Yields a closed-form **$y$-only 3-point group law** on $j=0$ curves:
     $$y(P_1 + P_2 + P_3) = y_1 + y_2 + y_3 - \frac{1 - 3am}{a^3}.$$

2. **Chord $y$-Intercept $t$-Parameterization of $T_3$ & Fair C11-vs-C11 Race (`BN254` & `BLS12-381` $\mathbb{G}_2$):**
   - Geometric chord $y$-intercept $t$ yields $e_1 = m^3 + 3t$, $e_2 = 3t^2$, $e_3 = t^3 - B m^3$, $x_1 x_2 x_R = t^2 - B$, linear $s$-elimination over $\mathbb{F}_{q^2}$ ($y_{R,1} s = -6 t_0 t_1$), and zero-cube-root recovery $x_i = x_R (y_i - t)/(-y_R - t)$.
   - To eliminate any *"Singular strawman"* bias, we pit two pure C11 engines head-to-head inside the **exact same 1/2/4/6-limb CIOS Montgomery + $2N$-limb lazy-reduction kernel**:
     - **Fair C11 Baseline (`C11_Bezout_SymY3`)**: division-free symmetric $3\times 3$ Bézout resultant directly on $T_3(s, p; y_R, B')$, shared Cantor–Zassenhaus, and Karatsuba + Frobenius+Norm `1-cbrt` recovery.
     - **Our Engine (`C11_TParam_RadicalFree`)**: inversion-free $\hat{t}_0 = y_1 t_0$ Bézout resultant, identical Cantor–Zassenhaus, and `1`-inversion / `0`-cube-root radical-free recovery.

---

## Summary of Verified Results (from `data/metrics.json`)

### 1. Fair C11-vs-C11 Head-to-Head Race (`800/800` Exact Root & Point Matches)

All timings measured interleaved on Apple M1 (`clang -O3 -mcpu=apple-m1 -std=c11 -Wall -Wextra -Werror`), cross-checked **`800/800` (100%)** against SageMath 10.9 and **`400/400` (100%)** planted target recovery ($P_1 + P_2 = R$):

| Curve (`Limbs`) | Phase 1: Resultant (`Bezout` / `t-Param`) | Phase 2: Deg-9 CZ (`Bezout` / `t-Param`) | Phase 3: Recovery (`Bezout` / `t-Param`) | Isolated $x_i$ Recovery (`vs 1-Cbrt` / `vs 2-Cbrt`) | End-to-End Combined (`Bezout` / `t-Param`) |
|---|---:|---:|---:|---:|---:|
| `G2_64bit` (`1L`) | `3.02` / **`2.32 µs`** (**1.30×**) | `71.83` / `84.10 µs` | `16.32` / **`9.93 µs`** (**1.64×**) | **`0.94 µs`** (**6.9×** / **14.5×**) | `71.09` / **`67.03 µs`** (**1.061×**) |
| `G2_128bit` (`2L`) | `7.07` / **`5.39 µs`** (**1.31×**) | `335.48` / `310.87 µs` | `25.94` / **`13.03 µs`** (**1.99×**) | **`1.66 µs`** (**8.2×** / **16.7×**) | `436.43` / **`338.30 µs`** (**1.290×**) |
| `BN254_G2` (`4L`) | `19.58` / **`14.01 µs`** (**1.40×**) | `1563.52` / `1422.34 µs` | `193.99` / **`79.19 µs`** (**2.45×**) | **`8.84 µs`** (**9.7×** / **20.9×**) | `1461.05` / `1595.06 µs` (`0.916×`*) |
| `BLS12_381_G2` (`6L`) | `24.46` / **`20.61 µs`** (**1.19×**) | `2610.51` / `2516.04 µs` | `231.96` / **`95.14 µs`** (**2.44×**) | **`9.21 µs`** (**14.3×** / **28.2×**) | `2949.47` / **`2891.17 µs`** (**1.020×**) |

*\*Honest Amdahl note:* Both C11 engines spend **85–92%** of total runtime in the identical shared degree-9 Cantor–Zassenhaus root-finder; on `BN254_G2`, the sum of Phases 1+2+3 favors `t-Param` by **1.173×** (`1515.5 µs` vs. `1777.1 µs`), while thermal/clock jitter across the 8-rep end-to-end loop shifts the combined ratio to `0.916×` (`1.074×` on the random set). Structurally, `t-Param` saves `120.4 µs` (`BN254`) and `140.7 µs` (`BLS12-381`) across Phases 1+3.

### 2. Live `BN254` & `BLS12-381` $\mathbb{G}_2$ Verification of $T_4, T_5, T_6$ (`4,800/4,800` Points)

| Curve ($\mathbb{G}_2$) | Family | Verified Tuples / Points | Radical-Free (Batch 1-inv) | Frob+Norm $m$-Cbrt | Sage `nth_root(3)` | Speedup (`vs Frob+Norm` / `vs Sage`) |
|---|---|---:|---:|---:|---:|---:|
| `BN254` (254b) | $T_4$ | `200` / `800` | **`201.53 µs`** | `3,719.05 µs` | `36,370.24 µs` | **18.5×** / **180.5×** |
| `BN254` (254b) | $T_5$ | `200` / `1,000` | **`232.28 µs`** (`5`-inv) | `4,073.16 µs` | `44,177.66 µs` | **17.5×** / **162.5×** |
| `BN254` (254b) | $T_6$ | `100` / `600` | 100% Exact | — | — | Universal theorem verified |
| `BLS12-381` (381b) | $T_4$ | `200` / `800` | **`206.37 µs`** | `5,050.58 µs` | `22,378.77 µs` | **24.5×** / **108.4×** |
| `BLS12-381` (381b) | $T_5$ | `200` / `1,000` | **`206.15 µs`** | `5,269.20 µs` | `26,848.58 µs` | **25.6×** / **130.2×** |
| `BLS12-381` (381b) | $T_6$ | `100` / `600` | 100% Exact | — | — | Universal theorem verified |

---

## Honest Threat Model & Kill-Switch Boundaries

- **Does NOT Break `BN254` or `BLS12-381` $\mathbb{G}_2$ Security:** $m=3$ index calculus over $\mathbb{F}_{q^2}$ has factor base $|\mathcal{F}| \approx q$ and total asymptotic complexity $O(q)$ ($\sim 2^{254}$ for `BN254`, $\sim 2^{381}$ for `BLS12-381`), far slower than Pollard's rho $O(\sqrt{r}) \approx 2^{127}\text{--}2^{128}$.
- **$\mathbb{F}_{q^3}$ Birational Invariance Wall (`vdim = 729`):** Although the parabola parameterization reduces input degree `9 -> 3` and maximum Gröbner degree `25 -> 13` with `0` cube roots, `vdim = 729 = 3^6` is a birational invariant of the squarefree solution variety (`SymY_4_CI` vs. `Parabola_am_uv`), so general-purpose 6-variable `drl`+`FGLM` remains slower than `SymY_4_CI` and `SymS_4_CI` (`vdim = 64`).
- **Prime-Field $\mathbb{F}_p$ $t$-Uniformity Wall (`0/100` Coppersmith):** On prime-field `secp-k1` curves ($16\text{--}28$ bits), modular cube roots $x_i = (y_i^2 - 7)^{1/3} \bmod p$ randomize $t \bmod p$ uniformly (`mean(|t|/p) = 0.2417–0.2589`, $\chi^2_9 < 16.92$), yielding `0/100` Coppersmith recoveries on genuine small-$y$ decompositions (vs. `40/40` on synthetic small-$t$ controls).

---

## Repository Structure

```text
.
├── LICENSE                                  # MIT License
├── Makefile                                 # Build C11, verify Lean 4, compile LaTeX, run Sage
├── README.md                                # This file
├── .github/workflows/ci.yml                 # Automated CI (GCC/Clang, Lean 4.36.0, Tectonic)
├── src/
│   └── c11_bezout_vs_tparam_256_384.c       # Multi-limb CIOS Montgomery C11 race engine
├── sage/
│   └── t4_radical_free_and_families.sage    # SageMath 10.9 verification & T_4/T_5/T_6 benchmarks
├── lean4/
│   ├── lakefile.toml                        # Lean 4 package config (zero Mathlib)
│   ├── lean-toolchain                       # leanprover/lean4:v4.36.0
│   ├── BezoutVsTParam.lean                  # 23 machine-checked theorems (0 sorry)
│   └── AuditAxioms.lean                     # Kernel axiom audit (#print axioms)
├── data/
│   ├── metrics.json                         # Primary C11 race + T_4/T_5/T_6 benchmark metrics
│   └── orig2_metrics.json                   # Parabola T_4, y-only 3-pt law & F_{q^3} kill-switch data
└── paper/
    ├── paper.tex                            # Full academic manuscript (IACR ePrint / ANTS style)
    ├── references.bib                       # BibTeX bibliography
    └── paper.pdf                            # Compiled PDF
```

---

## Quick Start & Reproducibility

```bash
# 1. Build the C11 multi-limb engine (0 warnings under -Wall -Wextra -Werror)
make build

# 2. Verify all 23 Lean 4.36.0 theorems and axiom audit (0 sorry, 0 custom axioms)
make lean

# 3. Compile the academic paper via Tectonic
make paper

# 4. (Optional) Re-run the full 800-target C11 race + 4,800-point SageMath verification
make sage
```

---

## Citation

```bibtex
@misc{subas2026universal_tm_radical_free,
  author       = {Enes Subas},
  title        = {A Universal Quadratic--Cubic Resultant and Radical-Free Reconstruction for All $y$-Coordinate Summation Families $T_3 \subset T_4 \subset \dots \subset T_m$ on $j=0$ Elliptic Curves},
  year         = {2026},
  howpublished = {Preprint and artifact repository},
}
```

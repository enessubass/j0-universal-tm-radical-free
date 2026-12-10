/-!
# Cephe 2 (`orig2_j0_parabola_t4_and_pairing_t3`) — Lean 4.36.0 Biçimsel İspat Modülü

Saf Lean 4.36.0 çekirdeği üzerinde (Mathlib YOK, `0 sorry`, `0 admit`, `0 native_decide`,
`0` özel aksiyom):
1. Evrensel Kuadratik–Kübik `j = 0` Bileşke Teoremi (`T_3 ⊂ T_4 ⊂ T_5`) ve Evrensel
   Köksüz (Radikalsiz) Apsis Kurtarma Özdeşliği,
2. `T_4` Parabol (`y = a x^2 + m x + t`) Kapalı Rasyonel Parametrizasyonu (`e_1..e_4`),
   `a = 0` Limitinde `T_3` Kirişine İndirgeme, Vieta `x_1 x_2 x_3 x_4` Kapalı Formu,
   Yeni `y`-Only 3-Nokta Grup Yasası ve Sabit Hedef `(a, m)` Sentetik Bölme Tamlığı,
3. `T_5` Rasyonel Eğri (`y(x + d) = a x^2 + m x + t`) Kapalı Derece-5 Parametrizasyonu,
   Köksüz `x_i` Kurtarma, Vieta `x_1..x_5 = t^2 - B d^2` ve `a = 0` Hiperbolik Alt-Ailesi,
4. Gerçek `BN254` ve `BLS12-381` Taban Asalları için `p ≡ 3 (mod 4)`, `p ≡ 1 (mod 3)`
   ve Polinomial Aile Özdeşliklerinin `rfl` Sertifikaları.
-/

namespace Orig2

/-! ## 1. Evrensel Kuadratik–Kübik `j = 0` Bileşke & Köksüz `x` Kurtarma -/

/-- Evrensel kuadratik–kübik bileşke:
    `Res_x(x^3 - Y, a x^2 + M x - U) = a^3 Y^2 + 3 a M U Y + M^3 Y - U^3`. -/
def UnivRes (a M U Y : Int) : Int :=
  a ^ 3 * Y ^ 2 + 3 * a * M * U * Y + M ^ 3 * Y - U ^ 3

/-- **Teorem 1 (Evrensel Kuadratik–Kübik Bileşke Sıfırlanması):**
    `x^3 = Y` ve `a x^2 + M x - U = 0` ise `UnivRes a M U Y = 0`. -/
theorem universal_quad_cubic_resultant_vanishes (a M U Y x : Int)
    (hcubic : x ^ 3 = Y)
    (hquad : a * x ^ 2 + M * x - U = 0) :
    UnivRes a M U Y = 0 := by
  unfold UnivRes
  have h1 : (a * U + M ^ 2) * x = a ^ 2 * Y + M * U := by
    have ha : a * x ^ 2 = U - M * x := by grind
    have hcube : a ^ 2 * x ^ 3 = a * (a * x ^ 2) * x := by grind
    grind
  have h2 : a * (a ^ 2 * Y + M * U) ^ 2 + M * (a ^ 2 * Y + M * U) * (a * U + M ^ 2) -
            U * (a * U + M ^ 2) ^ 2 = a ^ 2 * (a ^ 3 * Y ^ 2 + 3 * a * M * U * Y + M ^ 3 * Y - U ^ 3) := by
    grind
  have h3 : (a * U + M ^ 2) ^ 2 * (a * x ^ 2 + M * x - U) = 0 := by grind
  have h4 : a * ((a * U + M ^ 2) * x) ^ 2 + M * ((a * U + M ^ 2) * x) * (a * U + M ^ 2) -
            U * (a * U + M ^ 2) ^ 2 = 0 := by
    calc
      a * ((a * U + M ^ 2) * x) ^ 2 + M * ((a * U + M ^ 2) * x) * (a * U + M ^ 2) -
        U * (a * U + M ^ 2) ^ 2
        = (a * U + M ^ 2) ^ 2 * (a * x ^ 2 + M * x - U) := by grind
      _ = 0 := h3
  rw [h1] at h4
  have h5 : a ^ 2 * (a ^ 3 * Y ^ 2 + 3 * a * M * U * Y + M ^ 3 * Y - U ^ 3) = 0 := by grind
  by_cases ha0 : a = 0
  · subst ha0
    have hmx : M * x = U := by grind
    have hmx3 : M ^ 3 * x ^ 3 = U ^ 3 := by
      calc
        M ^ 3 * x ^ 3 = (M * x) ^ 3 := by grind
        _ = U ^ 3 := by rw [hmx]
    grind
  · have ha2 : a ^ 2 ≠ 0 := by
      intro h0
      have : a = 0 := by
        rcases Int.mul_eq_zero.mp (by simpa [Int.pow_succ] using h0) with h | h <;> exact h
      exact ha0 this
    exact (Int.mul_eq_zero.mp h5).resolve_left ha2

/-- **Teorem 2 (Evrensel Köksüz Apsis Kurtarma Doğrusal Özdeşliği):**
    `x^3 = Y` ve `a x^2 + M x - U = 0` ise `(a U + M^2) x = a^2 Y + M U`. -/
theorem universal_root_free_x_linear_eq (a M U Y x : Int)
    (hcubic : x ^ 3 = Y)
    (hquad : a * x ^ 2 + M * x - U = 0) :
    (a * U + M ^ 2) * x = a ^ 2 * Y + M * U := by
  have ha : a * x ^ 2 = U - M * x := by grind
  calc
    (a * U + M ^ 2) * x = a * U * x + M ^ 2 * x := by grind
    _ = a * U * x - M * (a * x ^ 2 - U) := by rw [ha]; grind
    _ = a * (U - M * x) * x + M * U := by grind
    _ = a * (a * x ^ 2) * x + M * U := by rw [ha]
    _ = a ^ 2 * x ^ 3 + M * U := by grind
    _ = a ^ 2 * Y + M * U := by rw [hcubic]

/-- **Teorem 3 (Evrensel Köksüz İkame Polinomial Özdeşliği):**
    `N = a^2 Y + M U`, `D = a U + M^2` için
    `a N^2 + M N D - U D^2 = a^2 * UnivRes a M U Y`. -/
theorem universal_root_free_x_subst_identity (a M U Y : Int) :
    let N := a ^ 2 * Y + M * U
    let D := a * U + M ^ 2
    a * N ^ 2 + M * N * D - U * D ^ 2 = a ^ 2 * UnivRes a M U Y := by
  dsimp only [UnivRes]
  grind

/-! ## 2. `T_4` Parabol `(a, m, t)` Kapalı Rasyonel Parametrizasyonu -/

/-- `T_4` parabol derece-4 `y`-polinomu (`a^3 * (y^4 - e_1 y^3 + e_2 y^2 - e_3 y + e_4)`). -/
def T4Poly (a m t B y : Int) : Int :=
  a ^ 3 * y ^ 4
  + (3 * a * m - 1) * y ^ 3
  + (m ^ 3 - 3 * a * m * t + 3 * t - 2 * a ^ 3 * B) * y ^ 2
  - 3 * (a * m * B + t ^ 2) * y
  + (a ^ 3 * B ^ 2 - m ^ 3 * B + 3 * a * m * t * B + t ^ 3)

/-- `T_4` kapalı katsayı payları (`a^3 * e_k`): -/
def T4_E1 (a m : Int) : Int := 1 - 3 * a * m
def T4_E2 (a m t B : Int) : Int := m ^ 3 - 3 * a * m * t + 3 * t - 2 * a ^ 3 * B
def T4_E3 (a m t B : Int) : Int := 3 * (a * m * B + t ^ 2)
def T4_E4 (a m t B : Int) : Int := a ^ 3 * B ^ 2 - m ^ 3 * B + 3 * a * m * t * B + t ^ 3

/-- **Teorem 4 (`T_4` = Evrensel Bileşke Özelleşmesi):**
    `T4Poly a m t B y = UnivRes a m (y - t) (y^2 - B)`. -/
theorem t4_parabola_univ_decomposition (a m t B y : Int) :
    T4Poly a m t B y = UnivRes a m (y - t) (y ^ 2 - B) := by
  unfold T4Poly UnivRes
  grind

/-- **Teorem 5 (`T_4` Parabol Derece-4 Kapalı Form Sıfırlanması):**
    `x^3 = y^2 - B` ve `y = a x^2 + m x + t` ise `T4Poly a m t B y = 0`. -/
theorem t4_parabola_poly_vanishes (a m t B x y : Int)
    (hcurve : x ^ 3 = y ^ 2 - B)
    (hpar : y = a * x ^ 2 + m * x + t) :
    T4Poly a m t B y = 0 := by
  rw [t4_parabola_univ_decomposition]
  exact universal_quad_cubic_resultant_vanishes a m (y - t) (y ^ 2 - B) x hcurve (by grind)

/-- **Teorem 6 (`a = 0` Dejenere Limiti = `T_3` Kiriş Polinomu):**
    `T4Poly 0 m t B y = -(y^3 - (m^3 + 3 t) y^2 + 3 t^2 y - (t^3 - B m^3))`. -/
theorem t4_parabola_a0_degenerates_to_t3 (m t B y : Int) :
    T4Poly 0 m t B y = -(y ^ 3 - (m ^ 3 + 3 * t) * y ^ 2 + 3 * t ^ 2 * y - (t ^ 3 - B * m ^ 3)) := by
  unfold T4Poly
  grind

/-- **Teorem 7 (`T_4` Köksüz `x_i` Kurtarma Özdeşliği):**
    `x^3 = y^2 - B` ve `y = a x^2 + m x + t` ise
    `(a (y - t) + m^2) x = a^2 (y^2 - B) + m (y - t)`. -/
theorem t4_parabola_root_free_x (a m t B x y : Int)
    (hcurve : x ^ 3 = y ^ 2 - B)
    (hpar : y = a * x ^ 2 + m * x + t) :
    (a * (y - t) + m ^ 2) * x = a ^ 2 * (y ^ 2 - B) + m * (y - t) := by
  exact universal_root_free_x_linear_eq a m (y - t) (y ^ 2 - B) x hcurve (by grind)

/-- **Teorem 8 (`a = 0` Limitinde Köksüz `x_i` Kurtarma = `T_3` Kirişi `m x = y - t`):** -/
theorem t4_parabola_root_free_x_a0_chord (m t B x y : Int)
    (hcurve : x ^ 3 = y ^ 2 - B)
    (hchord : y = m * x + t) :
    m ^ 2 * x = m * (y - t) := by
  have h := t4_parabola_root_free_x 0 m t B x y hcurve (by grind)
  grind

/-- **Teorem 9 (`T_4` Vieta `x`-Polinomu Katsayı ve `x_1 x_2 x_3 x_4` Özdeşliği):**
    `(a x^2 + m x + t)^2 - (x^3 + B) = a^2 x^4 + (2 a m - 1) x^3 + (m^2 + 2 a t) x^2 + 2 m t x + (t^2 - B)`. -/
theorem t4_vieta_x_poly_expansion (a m t B x : Int) :
    (a * x ^ 2 + m * x + t) ^ 2 - (x ^ 3 + B) =
      a ^ 2 * x ^ 4 + (2 * a * m - 1) * x ^ 3 + (m ^ 2 + 2 * a * t) * x ^ 2 +
      2 * m * t * x + (t ^ 2 - B) := by
  grind

/-- **Teorem 10 (`T_4` Vieta `x_1 x_2 x_3 x_4` Kapalı Formu):**
    `a^2 (x - x1)(x - x2)(x - x3)(x - x4) = (a x^2 + m x + t)^2 - (x^3 + B)` iken
    `a^2 * x1 * x2 * x3 * x4 = t^2 - B` (`x = 0` değerlendirmesi). -/
theorem t4_vieta_x_prod (a m t B x1 x2 x3 x4 : Int)
    (hfact : ∀ x : Int, a ^ 2 * (x - x1) * (x - x2) * (x - x3) * (x - x4) =
                        (a * x ^ 2 + m * x + t) ^ 2 - (x ^ 3 + B)) :
    a ^ 2 * x1 * x2 * x3 * x4 = t ^ 2 - B := by
  have h0 := hfact 0
  grind

/-- **Teorem 11 (`T_4` Vieta `e_1 = (1 - 3 a m) / a^3` Kapalı Özdeşliği):**
    `y_i = a x_i^2 + m x_i + t` ve `x_i`'ler parabol kesişim kökleri
    (`a^2 σ_1 = 1 - 2 a m`, `a^2 σ_2 = m^2 + 2 a t`) iken
    `a^3 (y_1 + y_2 + y_3 + y_4) = 1 - 3 a m`. -/
theorem t4_vieta_e1 (a m t x1 x2 x3 x4 y1 y2 y3 y4 : Int)
    (hy1 : y1 = a * x1 ^ 2 + m * x1 + t)
    (hy2 : y2 = a * x2 ^ 2 + m * x2 + t)
    (hy3 : y3 = a * x3 ^ 2 + m * x3 + t)
    (hy4 : y4 = a * x4 ^ 2 + m * x4 + t)
    (hs1 : a ^ 2 * (x1 + x2 + x3 + x4) = 1 - 2 * a * m)
    (hs2 : a ^ 2 * (x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4) = m ^ 2 + 2 * a * t) :
    a ^ 3 * (y1 + y2 + y3 + y4) = T4_E1 a m := by
  unfold T4_E1
  have hsq : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 =
      (x1 + x2 + x3 + x4) ^ 2 - 2 * (x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4) := by
    grind
  have hsum : y1 + y2 + y3 + y4 =
      a * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) + m * (x1 + x2 + x3 + x4) + 4 * t := by
    grind
  have hsq_scaled : a ^ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) =
      (a ^ 2 * (x1 + x2 + x3 + x4)) ^ 2 -
      2 * a ^ 2 * (a ^ 2 * (x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4)) := by
    rw [hsq]; grind
  rw [hs1, hs2] at hsq_scaled
  have hsum_scaled : a ^ 3 * (y1 + y2 + y3 + y4) =
      a ^ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) + a * m * (a ^ 2 * (x1 + x2 + x3 + x4)) + 4 * a ^ 3 * t := by
    rw [hsum]; grind
  rw [hsq_scaled, hs1] at hsum_scaled
  grind

/-- **Teorem 12 (`T_4` Tüm Katsayılar `e_1, e_2, e_3, e_4` Ayrışım Özdeşliği):**
    `T4Poly a m t B y = a^3 y^4 - E1 y^3 + E2 y^2 - E3 y + E4`. -/
theorem t4_parabola_coeff_form (a m t B y : Int) :
    T4Poly a m t B y =
      a ^ 3 * y ^ 4 - T4_E1 a m * y ^ 3 + T4_E2 a m t B * y ^ 2 - T4_E3 a m t B * y + T4_E4 a m t B := by
  unfold T4Poly T4_E1 T4_E2 T4_E3 T4_E4
  grind

/-- **Teorem 13 (Yeni `y`-Only `j = 0` 3-Nokta Grup Yasası):**
    `P_1 + P_2 + P_3 = R = -P_4` (`y_R = -y_4`) ve `a^3 (y_1 + y_2 + y_3 + y_4) = 1 - 3 a m` iken
    `a^3 y_R = a^3 (y_1 + y_2 + y_3) - (1 - 3 a m)`. -/
theorem t4_yonly_3pt_group_law (a m y1 y2 y3 y4 yR : Int)
    (he1 : a ^ 3 * (y1 + y2 + y3 + y4) = T4_E1 a m)
    (hyR : yR = -y4) :
    a ^ 3 * yR = a ^ 3 * (y1 + y2 + y3) - (1 - 3 * a * m) := by
  unfold T4_E1 at he1
  grind

/-- **Teorem 14 (Sabit Hedef `R = (x_R, y_R)` için 2-Parametreli `(a, m)` Kök Özdeşliği):**
    `y_R^2 - x_R^3 = B` ve `t = -y_R - a x_R^2 - m x_R` ise `T4Poly a m t B (-y_R) = 0`. -/
theorem t4_fixed_target_minus_yR_is_root (a m t B xR yR : Int)
    (hcurve : yR ^ 2 - xR ^ 3 = B)
    (ht : t = -yR - a * xR ^ 2 - m * xR) :
    T4Poly a m t B (-yR) = 0 := by
  exact t4_parabola_poly_vanishes a m t B xR (-yR) (by grind) (by grind)

/-- **Teorem 15 (Sabit Hedef `(a, m)` Sentetik Bölme Tamlığı `E_4 + y_R S_3 = 0`):**
    `S_1 = E_1 + a^3 y_R`, `S_2 = E_2 + y_R S_1`, `S_3 = E_3 + y_R S_2` tanımlarıyla
    `E_4 + y_R S_3 = 0`. -/
theorem t4_fixed_target_synthetic_div (a m t B xR yR : Int)
    (hcurve : yR ^ 2 - xR ^ 3 = B)
    (ht : t = -yR - a * xR ^ 2 - m * xR) :
    let S1 := T4_E1 a m + a ^ 3 * yR
    let S2 := T4_E2 a m t B + yR * S1
    let S3 := T4_E3 a m t B + yR * S2
    T4_E4 a m t B + yR * S3 = 0 := by
  have hroot := t4_fixed_target_minus_yR_is_root a m t B xR yR hcurve ht
  rw [t4_parabola_coeff_form] at hroot
  dsimp only
  grind

/-! ## 3. `T_5` Rasyonel Eğri (`y(x + d) = a x^2 + m x + t`) Kapalı Derece-5 Ailesi -/

/-- `T_5` rasyonel eğrisi için kapalı derece-5 `y`-polinomu (`-y^5 + e_1 y^4 - e_2 y^3 + e_3 y^2 - e_4 y + e_5`). -/
def T5Poly (a m t d B y : Int) : Int :=
  -y ^ 5
  + (a ^ 3 - 3 * a * d + 3 * m) * y ^ 4
  - (d ^ 3 + 3 * m ^ 2 - 3 * a * m * d - 3 * a * t - B) * y ^ 3
  + (-2 * a ^ 3 * B + m ^ 3 - 3 * a * m * t + 3 * t * d ^ 2 + 3 * a * d * B - 3 * m * B) * y ^ 2
  - (3 * a * m * d * B + 3 * t ^ 2 * d - 3 * m ^ 2 * B + 3 * a * t * B) * y
  + (a ^ 3 * B ^ 2 - m ^ 3 * B + 3 * a * m * t * B + t ^ 3)

/-- **Teorem 16 (`T_5` = Evrensel Bileşke Özelleşmesi `M = m - y`, `U = d y - t`):** -/
theorem t5_rational_curve_univ_decomposition (a m t d B y : Int) :
    T5Poly a m t d B y = UnivRes a (m - y) (d * y - t) (y ^ 2 - B) := by
  unfold T5Poly UnivRes
  grind

/-- **Teorem 17 (`T_5` Kapalı Derece-5 Polinom Sıfırlanması):**
    `x^3 = y^2 - B` ve `y (x + d) = a x^2 + m x + t` ise `T5Poly a m t d B y = 0`. -/
theorem t5_rational_curve_poly_vanishes (a m t d B x y : Int)
    (hcurve : x ^ 3 = y ^ 2 - B)
    (hrat : y * (x + d) = a * x ^ 2 + m * x + t) :
    T5Poly a m t d B y = 0 := by
  rw [t5_rational_curve_univ_decomposition]
  exact universal_quad_cubic_resultant_vanishes a (m - y) (d * y - t) (y ^ 2 - B) x hcurve (by grind)

/-- **Teorem 18 (`T_5` Köksüz `x_i` Kurtarma Özdeşliği):**
    `x^3 = y^2 - B` ve `y (x + d) = a x^2 + m x + t` ise
    `(a (d y - t) + (m - y)^2) x = a^2 (y^2 - B) + (m - y) (d y - t)`. -/
theorem t5_rational_curve_root_free_x (a m t d B x y : Int)
    (hcurve : x ^ 3 = y ^ 2 - B)
    (hrat : y * (x + d) = a * x ^ 2 + m * x + t) :
    (a * (d * y - t) + (m - y) ^ 2) * x = a ^ 2 * (y ^ 2 - B) + (m - y) * (d * y - t) := by
  exact universal_root_free_x_linear_eq a (m - y) (d * y - t) (y ^ 2 - B) x hcurve (by grind)

/-- **Teorem 19 (`T_5` Vieta `x_1 x_2 x_3 x_4 x_5 = t^2 - B d^2` Özdeşliği):**
    Monik `(x + d)^2 (x^3 + B) - (a x^2 + m x + t)^2` polinomunun 5 kökü için
    `x1 * x2 * x3 * x4 * x5 = t^2 - B * d^2`. -/
theorem t5_vieta_x_prod (a m t d B x1 x2 x3 x4 x5 : Int)
    (hfact : ∀ x : Int, (x - x1) * (x - x2) * (x - x3) * (x - x4) * (x - x5) =
                        (x + d) ^ 2 * (x ^ 3 + B) - (a * x ^ 2 + m * x + t) ^ 2) :
    x1 * x2 * x3 * x4 * x5 = t ^ 2 - B * d ^ 2 := by
  have h0 := hfact 0
  grind

/-- **Teorem 20 (`T_5` `a = 0` Hiperbolik 2-Terimli Kompakt Alt-Aile):**
    `a = 0` iken `T5Poly 0 m t d B y = (m - y)^3 (y^2 - B) - (d y - t)^3`. -/
theorem t5_a0_hyperbolic_subfamily (m t d B y : Int) :
    T5Poly 0 m t d B y = (m - y) ^ 3 * (y ^ 2 - B) - (d * y - t) ^ 3 := by
  unfold T5Poly
  grind

/-! ## 4. Gerçek `BN254` ve `BLS12-381` Taban Asalları `rfl` Sertifikaları -/

/-- Gerçek Ethereum / `alt_bn128` (`BN254`) 254-bit taban asalı `p_254`. -/
def p_BN254 : Nat :=
  21888242871839275222246405745257275088696311157297823662689037894645226208583

/-- Gerçek `BN254` parametresi `u_BN = 4965661367192848881`. -/
def u_BN254 : Nat := 4965661367192848881

/-- Gerçek `BLS12-381` 381-bit taban asalı `p_381`. -/
def p_BLS12_381 : Nat :=
  4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787

/-- Gerçek `BLS12-381` parametresi `z_BLS = -0xd201000000010000`. -/
def z_BLS12_381 : Int := -15132376222941642752

/-- **Teorem 21 (`BN254` `p_254 ≡ 3 (mod 4)` — `F_{p^2} = F_p[u]/(u^2 + 1)` varlığı):** -/
theorem bn254_prime_mod4_eq3 : p_BN254 % 4 = 3 := rfl

/-- **Teorem 22 (`BN254` `p_254 ≡ 1 (mod 3)` — `j = 0` kübik kök `μ_3` varlığı):** -/
theorem bn254_prime_mod3_eq1 : p_BN254 % 3 = 1 := rfl

/-- **Teorem 23 (`BLS12-381` `p_381 ≡ 3 (mod 4)` — `F_{p^2} = F_p[u]/(u^2 + 1)` varlığı):** -/
theorem bls12_381_prime_mod4_eq3 : p_BLS12_381 % 4 = 3 := rfl

/-- **Teorem 24 (`BLS12-381` `p_381 ≡ 1 (mod 3)` — `j = 0` kübik kök `μ_3` varlığı):** -/
theorem bls12_381_prime_mod3_eq1 : p_BLS12_381 % 3 = 1 := rfl

/-- **Teorem 25 (`BN254` Polinomial Aile Sertifikası):**
    `p_254 = 36 u^4 + 36 u^3 + 24 u^2 + 6 u + 1`. -/
theorem bn254_prime_polynomial_form :
    p_BN254 = 36 * u_BN254 ^ 4 + 36 * u_BN254 ^ 3 + 24 * u_BN254 ^ 2 + 6 * u_BN254 + 1 := rfl

/-- **Teorem 26 (`BLS12-381` Polinomial Aile Sertifikası):**
    `3 p_381 = (z - 1)^2 (z^4 - z^2 + 1) + 3 z`. -/
theorem bls12_381_prime_polynomial_form :
    3 * (p_BLS12_381 : Int) =
      (z_BLS12_381 - 1) ^ 2 * (z_BLS12_381 ^ 4 - z_BLS12_381 ^ 2 + 1) + 3 * z_BLS12_381 := rfl

end Orig2

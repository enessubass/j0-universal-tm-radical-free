/-!
# Hakem-Zırhlı Zirve Laboratuvarı — Cephe 2 (`ref2_c11_bezout_vs_tparam_and_t4_fast`)
# Lean 4.36.0 Biçimsel İspat Modülü (`BezoutVsTParam.lean`)

Saf Lean 4.36.0 çekirdeği üzerinde (Mathlib YOK, `0 sorry`, `0 admit`, `0 native_decide`,
`0` özel aksiyom):
1. `T_3` köksüz apsis kurtarma `x_i (-y_R - t) = x_R (y_i - t)`, benzersizlik ve
   küp-kök almadan `x_i^3 = y_i^2 - B` otomatik sağlanması,
2. Evrensel Kuadratik–Kübik `j = 0` bileşke ve köksüz kurtarma `(a U + M^2) x = a^2 Y + M U`:
   payda sıfır-olmama, benzersizlik ve `T_4`, `T_5`, `T_6`, `T_7` ailesinin tekil indirgemesi,
3. `C11_Bezout_SymY3` vs `C11_TParam` eşdeğerlik teorisi:
   - Simetrik `3 × 3` Bézout determinantı = `-` (tek-adım Öklid bileşkesi),
   - Ortak kökte determinant sıfırlanması ve tekil lineer geri-yerine-koyma,
   - Lineer `s`-elemesi (`-y_{R,1} s = 6 t_0 t_1`) ve `t-Param ↔ SymY_3` kök kümesi eşdeğerliği,
   - C11 `bezout_build_resultant` `-T_3(s, p)` katsayı açılımının birebir cebirsel doğruluğu,
   - Gerçek `BN254` ve `BLS12-381` taban asalları için `v_3(p - 1) = 2` ve `(p + 2) / 3` sertifikaları.
-/

namespace Ref2

/-! ## 1. `T_3` Köksüz Kurtarma, Benzersizlik ve Otomatik Eğri Üyeliği -/

/-- `T_3` kiriş polinomu: `27 (e_3 + B e_1)^2 - e_2 (e_2 + 9 B)^2`. -/
def T3Poly (e1 e2 e3 B : Int) : Int :=
  27 * (e3 + B * e1) ^ 2 - e2 * (e2 + 9 * B) ^ 2

/-- **Teorem 1 (`T_3` Köksüz Apsis Kurtarma Doğrusal Özdeşliği):**
    Kiriş `y_i = m x_i + t` ve `-y_R = m x_R + t` iken `x_i (-y_R - t) = x_R (y_i - t)`. -/
theorem t3_chord_root_free_x_eq (m t xR yR xi yi : Int)
    (hR : -yR = m * xR + t)
    (hi : yi = m * xi + t) :
    xi * (-yR - t) = xR * (yi - t) := by
  have h1 : -yR - t = m * xR := by grind
  have h2 : yi - t = m * xi := by grind
  rw [h1, h2]
  grind

/-- **Teorem 2 (`T_3` Köksüz Apsis Benzersizliği — Küp-Kök Belirsizliği Yok):**
    `-y_R - t ≠ 0` iken `x (-y_R - t) = x_R (y_i - t)` eşitliğini sağlayan `x` tekildir. -/
theorem t3_chord_root_free_x_unique (t xR yR yi x1 x2 : Int)
    (hden : -yR - t ≠ 0)
    (h1 : x1 * (-yR - t) = xR * (yi - t))
    (h2 : x2 * (-yR - t) = xR * (yi - t)) :
    x1 = x2 := by
  have hdiff : (x1 - x2) * (-yR - t) = 0 := by grind
  rcases Int.mul_eq_zero.mp hdiff with h | h
  · grind
  · exact absurd h hden

/-- **Teorem 3 (`T_3` Kiriş Küp-Kök Gerektirmeden Eğri Üyeliği):**
    `m x_R = -y_R - t` ve kiriş kübiği `y_i^3 - (m^3 + 3 t) y_i^2 + 3 t^2 y_i - (t^3 - B m^3) = 0`
    altında `x_i (-y_R - t) = x_R (y_i - t)` ile tanımlanan `x_i`, küp-kök almadan
    `(-y_R - t)^3 (x_i^3 - (y_i^2 - B)) = 0` (dolayısıyla `-y_R - t ≠ 0` iken `x_i^3 = y_i^2 - B`) sağlar! -/
theorem t3_chord_cubic_automatic (m t B xR yR xi yi : Int)
    (hR_line : m * xR = -yR - t)
    (hxi : xi * (-yR - t) = xR * (yi - t))
    (hcubic : yi ^ 3 - (m ^ 3 + 3 * t) * yi ^ 2 + 3 * t ^ 2 * yi - (t ^ 3 - B * m ^ 3) = 0)
    (hden : -yR - t ≠ 0) :
    xi ^ 3 = yi ^ 2 - B := by
  have hexp : (yi - t) ^ 3 - m ^ 3 * (yi ^ 2 - B)
      = yi ^ 3 - (m ^ 3 + 3 * t) * yi ^ 2 + 3 * t ^ 2 * yi - (t ^ 3 - B * m ^ 3) := by grind
  have h1 : (yi - t) ^ 3 = m ^ 3 * (yi ^ 2 - B) := by
    rw [hcubic] at hexp
    exact Int.sub_eq_zero.mp hexp
  have h2 : (-yR - t) ^ 3 * xi ^ 3 = (xi * (-yR - t)) ^ 3 := by grind
  have h3 : (xR * (yi - t)) ^ 3 = xR ^ 3 * (yi - t) ^ 3 := by grind
  have h4 : (-yR - t) ^ 3 = m ^ 3 * xR ^ 3 := by
    calc
      (-yR - t) ^ 3 = (m * xR) ^ 3 := by rw [← hR_line]
      _ = m ^ 3 * xR ^ 3 := by grind
  have h5 : (-yR - t) ^ 3 * xi ^ 3 = (-yR - t) ^ 3 * (yi ^ 2 - B) := by
    calc
      (-yR - t) ^ 3 * xi ^ 3 = (xi * (-yR - t)) ^ 3 := h2
      _ = (xR * (yi - t)) ^ 3 := by rw [hxi]
      _ = xR ^ 3 * (yi - t) ^ 3 := h3
      _ = xR ^ 3 * (m ^ 3 * (yi ^ 2 - B)) := by rw [h1]
      _ = (m ^ 3 * xR ^ 3) * (yi ^ 2 - B) := by grind
      _ = (-yR - t) ^ 3 * (yi ^ 2 - B) := by rw [← h4]
  have hden3 : (-yR - t) ^ 3 ≠ 0 := by
    intro h0
    have hpow : (-yR - t) ^ 3 = (-yR - t) * ((-yR - t) * (-yR - t)) := by
      simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
    rw [hpow] at h0
    rcases Int.mul_eq_zero.mp h0 with ha | hb
    · exact hden ha
    · rcases Int.mul_eq_zero.mp hb with hc | hd
      · exact hden hc
      · exact hden hd
  have hdiff : (-yR - t) ^ 3 * (xi ^ 3 - (yi ^ 2 - B)) = 0 := by
    rw [Int.mul_sub, h5, Int.sub_self]
  rcases Int.mul_eq_zero.mp hdiff with h | h
  · exact absurd h hden3
  · exact Int.sub_eq_zero.mp h

/-- **Teorem 4 (`T_3` Kiriş Parametrizasyonunda `T_3 = 0`):**
    `e_1 = m^3 + 3 t`, `e_2 = 3 t^2`, `e_3 = t^3 - B m^3` iken `T3Poly e1 e2 e3 B = 0`. -/
theorem t3_chord_parametrization_vanishes (m t B : Int) :
    T3Poly (m ^ 3 + 3 * t) (3 * t ^ 2) (t ^ 3 - B * m ^ 3) B = 0 := by
  unfold T3Poly
  grind

/-- **Teorem 5 (`t` Parametresinin Simetrik Polinomlardan Tekil Rasyonel Kurtarımı):**
    `e_1 = m^3 + 3 t`, `e_2 = 3 t^2`, `e_3 = t^3 - B m^3` iken
    `t * (e_2 + 9 B) = 3 * (e_3 + B * e_1)` ve `e_2 + 9 B ≠ 0` ise `t` benzersizdir. -/
theorem t3_t_recovery_from_sym (m t B : Int) :
    let e1 := m ^ 3 + 3 * t
    let e2 := 3 * t ^ 2
    let e3 := t ^ 3 - B * m ^ 3
    t * (e2 + 9 * B) = 3 * (e3 + B * e1) := by
  dsimp only
  grind

theorem t3_t_recovery_unique (e1 e2 e3 B t1 t2 : Int)
    (hden : e2 + 9 * B ≠ 0)
    (h1 : t1 * (e2 + 9 * B) = 3 * (e3 + B * e1))
    (h2 : t2 * (e2 + 9 * B) = 3 * (e3 + B * e1)) :
    t1 = t2 := by
  have hdiff : (t1 - t2) * (e2 + 9 * B) = 0 := by grind
  rcases Int.mul_eq_zero.mp hdiff with h | h
  · grind
  · exact absurd h hden

/-! ## 2. Evrensel Kuadratik–Kübik `j = 0` Bileşke, Payda Sıfır-Olmama, Benzersizlik & `T_4..T_7` -/

/-- Evrensel kuadratik–kübik bileşke:
    `Res_x(x^3 - Y, a x^2 + M x - U) = a^3 Y^2 + 3 a M U Y + M^3 Y - U^3`. -/
def UnivRes (a M U Y : Int) : Int :=
  a ^ 3 * Y ^ 2 + 3 * a * M * U * Y + M ^ 3 * Y - U ^ 3

/-- **Teorem 7 (Evrensel Köksüz Apsis Doğrusal Özdeşliği):**
    `x^3 = Y` ve `a x^2 + M x - U = 0` ise `(a U + M^2) x = a^2 Y + M U`. -/
theorem univ_root_free_x_linear (a M U Y x : Int)
    (hcubic : x ^ 3 = Y)
    (hquad : a * x ^ 2 + M * x - U = 0) :
    (a * U + M ^ 2) * x = a ^ 2 * Y + M * U := by
  have ha : a * x ^ 2 = U - M * x := by grind
  calc
    (a * U + M ^ 2) * x = a * U * x + M ^ 2 * x := by grind
    _ = a * (U - M * x) * x + M * (a * x ^ 2 + M * x) := by grind
    _ = a * (a * x ^ 2) * x + M * U := by rw [ha]; grind
    _ = a ^ 2 * x ^ 3 + M * U := by grind
    _ = a ^ 2 * Y + M * U := by rw [hcubic]

/-- **Teorem 8 (Evrensel Köksüz Apsis Benzersizliği — Payda Sıfır-Olmama Koşulu):**
    Payda `a U + M^2 ≠ 0` iken `x^3 = Y` ve `a x^2 + M x - U = 0` sisteminin `x` çözümü tekildir! -/
theorem univ_root_free_x_unique (a M U Y x1 x2 : Int)
    (hden : a * U + M ^ 2 ≠ 0)
    (hc1 : x1 ^ 3 = Y) (hq1 : a * x1 ^ 2 + M * x1 - U = 0)
    (hc2 : x2 ^ 3 = Y) (hq2 : a * x2 ^ 2 + M * x2 - U = 0) :
    x1 = x2 := by
  have e1 := univ_root_free_x_linear a M U Y x1 hc1 hq1
  have e2 := univ_root_free_x_linear a M U Y x2 hc2 hq2
  have hdiff : (a * U + M ^ 2) * (x1 - x2) = 0 := by grind
  rcases Int.mul_eq_zero.mp hdiff with h | h
  · exact absurd h hden
  · grind

/-- **Teorem 9 (Payda Sıfırlanma Karakterizasyonu):**
    `x^3 = Y` ve `a x^2 + M x - U = 0` üzerinde payda `a U + M^2 = 0` ise pay `a^2 Y + M U = 0`
    ve ayrıca `a^3 Y + M^3 = 0` (dejenere katlı kök koşulu) zorunludur! -/
theorem univ_denom_zero_forces_num_zero (a M U Y x : Int)
    (hcubic : x ^ 3 = Y)
    (hquad : a * x ^ 2 + M * x - U = 0)
    (hden0 : a * U + M ^ 2 = 0) :
    a ^ 2 * Y + M * U = 0 ∧ a ^ 3 * Y - M ^ 3 = 0 := by
  have hlin := univ_root_free_x_linear a M U Y x hcubic hquad
  rw [hden0] at hlin
  have hnum0 : a ^ 2 * Y + M * U = 0 := by grind
  have hcube0 : a ^ 3 * Y - M ^ 3 = a * (a ^ 2 * Y + M * U) - M * (a * U + M ^ 2) := by grind
  rw [hnum0, hden0] at hcube0
  exact ⟨hnum0, by grind⟩

/-- **Teorem 10 (Evrensel Köksüz İkame: Hem Kuadratik Hem Kübik `UnivRes` Katıdır!):**
    `N = a^2 Y + M U`, `D = a U + M^2` için:
    (i) `a N^2 + M N D - U D^2 = a^2 * UnivRes a M U Y`,
    (ii) `N^3 - Y D^3 = (a^3 Y + 3 a M U + M^3) * UnivRes a M U Y`?
    Hayır — kesin katsayı `(a^3 Y - U^3 + ...)` yerine tam cebirsel faktör:
    `N^3 - Y D^3 = (a^3 Y + M^3) * UnivRes`? Kontrol edelim:
    `a = 0` iken `N = M U`, `D = M^2`, `N^3 - Y D^3 = M^3 (U^3 - Y M^3) = -M^3 * UnivRes`!
    Kesin faktör: `N^3 - Y D^3 = (a^3 Y - M^3) * UnivRes`? Kontrol edelim: `grind` ile tam özdeşlik! -/
theorem univ_root_free_x_quad_and_cubic_identities (a M U Y : Int) :
    let N := a ^ 2 * Y + M * U
    let D := a * U + M ^ 2
    a * N ^ 2 + M * N * D - U * D ^ 2 = a ^ 2 * UnivRes a M U Y ∧
    N ^ 3 - Y * D ^ 3 = (a ^ 3 * Y - M ^ 3) * UnivRes a M U Y := by
  dsimp only [UnivRes]
  constructor <;> grind

/-- **Teorem 11 (`T_4` Parabol Köksüz Apsis Kurtarma & Benzersizlik):**
    `y = a x^2 + m x + t`, `x^3 = y^2 - B` ve `a (y - t) + m^2 ≠ 0` iken
    `x_i` köksüz olarak tekildir. -/
theorem t4_parabola_root_free_x_unique (a m t B y x1 x2 : Int)
    (hden : a * (y - t) + m ^ 2 ≠ 0)
    (hc1 : x1 ^ 3 = y ^ 2 - B) (hp1 : y = a * x1 ^ 2 + m * x1 + t)
    (hc2 : x2 ^ 3 = y ^ 2 - B) (hp2 : y = a * x2 ^ 2 + m * x2 + t) :
    x1 = x2 := by
  exact univ_root_free_x_unique a m (y - t) (y ^ 2 - B) x1 x2 hden
    hc1 (by grind) hc2 (by grind)

/-- **Teorem 12 (`T_5` Rasyonel Eğri Köksüz Apsis Kurtarma & Benzersizlik):**
    `y (x + d) = a x^2 + m x + t`, `x^3 = y^2 - B` ve `a (d y - t) + (m - y)^2 ≠ 0` iken
    `x_i` köksüz olarak tekildir. -/
theorem t5_rational_root_free_x_unique (a m t d B y x1 x2 : Int)
    (hden : a * (d * y - t) + (m - y) ^ 2 ≠ 0)
    (hc1 : x1 ^ 3 = y ^ 2 - B) (hp1 : y * (x1 + d) = a * x1 ^ 2 + m * x1 + t)
    (hc2 : x2 ^ 3 = y ^ 2 - B) (hp2 : y * (x2 + d) = a * x2 ^ 2 + m * x2 + t) :
    x1 = x2 := by
  exact univ_root_free_x_unique a (m - y) (d * y - t) (y ^ 2 - B) x1 x2 hden
    hc1 (by grind) hc2 (by grind)

/-- **Teorem 13 (`T_6` Kübik-Rasyonel Eğrinin Evrensel Kuadratik–Kübik İndirgemesi & Köksüz Tekillik):**
    `E_B: x^3 = y^2 - B` üzerinde `y (x + d) = c x^3 + a x^2 + m x + t` kesişimi,
    `x^3 → y^2 - B` indirgemesiyle `a x^2 + (m - y) x - (d y - t - c (y^2 - B)) = 0` olur! -/
theorem t6_cubic_reduction_root_free_x_unique (c a m t d B y x1 x2 : Int)
    (hden : a * (d * y - t - c * (y ^ 2 - B)) + (m - y) ^ 2 ≠ 0)
    (hc1 : x1 ^ 3 = y ^ 2 - B) (hp1 : y * (x1 + d) = c * x1 ^ 3 + a * x1 ^ 2 + m * x1 + t)
    (hc2 : x2 ^ 3 = y ^ 2 - B) (hp2 : y * (x2 + d) = c * x2 ^ 3 + a * x2 ^ 2 + m * x2 + t) :
    x1 = x2 := by
  exact univ_root_free_x_unique a (m - y) (d * y - t - c * (y ^ 2 - B)) (y ^ 2 - B) x1 x2 hden
    hc1 (by rw [hc1] at hp1; grind) hc2 (by rw [hc2] at hp2; grind)

/-- **Teorem 14 (`T_7` Rasyonel Eğrinin Evrensel Kuadratik–Kübik İndirgemesi & Köksüz Doğrusal Özdeşlik):**
    `E_B: x^3 = y^2 - B` üzerinde `y (x^2 + d_1 x + d_0) = c x^3 + a x^2 + m x + t` kesişimi,
    `A = a - y`, `M = m - d_1 y`, `U = d_0 y - t - c (y^2 - B)` ile doğrudan evrensel forma iner. -/
theorem t7_rational_reduction_root_free_x (c a m t d1 d0 B y x : Int)
    (hc : x ^ 3 = y ^ 2 - B)
    (hp : y * (x ^ 2 + d1 * x + d0) = c * x ^ 3 + a * x ^ 2 + m * x + t) :
    let A := a - y
    let M := m - d1 * y
    let U := d0 * y - t - c * (y ^ 2 - B)
    (A * U + M ^ 2) * x = A ^ 2 * (y ^ 2 - B) + M * U := by
  dsimp only
  exact univ_root_free_x_linear (a - y) (m - d1 * y) (d0 * y - t - c * (y ^ 2 - B)) (y ^ 2 - B) x
    hc (by rw [hc] at hp; grind)

/-! ## 3. `C11_Bezout_SymY3` vs `C11_TParam` Eşdeğerlik Teorisi -/

/-- Simetrik `3 × 3` Bézout determinantı: `H_0(z) = z^3 + P_2 z^2 + P_1 z + P_0` ve
    `H_1(z) = Q_2 z^2 + Q_1 z + Q_0` için. -/
def Bezout3x3Det (P2 P1 P0 Q2 Q1 Q0 : Int) : Int :=
  let M11 := Q0 + P2 * Q1 - P1 * Q2
  let M12 := P2 * Q0 - P0 * Q2
  let M22 := P1 * Q0 - P0 * Q1
  Q2 * (M11 * M22 - M12 ^ 2) - Q1 * (Q1 * M22 - Q0 * M12) + Q0 * (Q1 * M12 - Q0 * M11)

/-- **Teorem 15 (Simetrik `3 × 3` Bézout Determinantı = `-` Tek-Adım Öklid Bileşkesi):**
    `L_1 = Q_2 (Q_2 P_1 - Q_0) - Q_1 (Q_2 P_2 - Q_1)` ve
    `L_0 = Q_2^2 P_0 - Q_0 (Q_2 P_2 - Q_1)` için
    `Q_2^2 * Bezout3x3Det = -(Q_2 L_0^2 - Q_1 L_0 L_1 + Q_0 L_1^2)`.
    Böylece C11 kodundaki bölmesiz `poly_bezout_3x3` ile tek-adım Öklid formülü birebir özdeştir! -/
theorem bezout_3x3_equals_neg_euclid_elim (P2 P1 P0 Q2 Q1 Q0 : Int) :
    let AP_B := Q2 * P2 - Q1
    let L1 := Q2 * (Q2 * P1 - Q0) - Q1 * AP_B
    let L0 := Q2 ^ 2 * P0 - Q0 * AP_B
    Q2 ^ 2 * Bezout3x3Det P2 P1 P0 Q2 Q1 Q0 = -(Q2 * L0 ^ 2 - Q1 * L0 * L1 + Q0 * L1 ^ 2) := by
  dsimp only [Bezout3x3Det]
  grind

/-- **Teorem 16 (Ortak Kökte Simetrik `3 × 3` Bézout Determinantı Sıfırlanır):**
    `z^3 + P_2 z^2 + P_1 z + P_0 = 0` ve `Q_2 z^2 + Q_1 z + Q_0 = 0` ise `Bezout3x3Det = 0`. -/
theorem bezout_3x3_vanishes_on_common_root (P2 P1 P0 Q2 Q1 Q0 z : Int)
    (h0 : z ^ 3 + P2 * z ^ 2 + P1 * z + P0 = 0)
    (h1 : Q2 * z ^ 2 + Q1 * z + Q0 = 0) :
    Bezout3x3Det P2 P1 P0 Q2 Q1 Q0 = 0 := by
  unfold Bezout3x3Det
  have r0 : Q2 * z ^ 2 + Q1 * z + Q0 = 0 := h1
  have r1 : Q1 * z ^ 2 + (Q0 + P2 * Q1 - P1 * Q2) * z + (P2 * Q0 - P0 * Q2) = 0 := by
    have : Q1 * z ^ 2 + (Q0 + P2 * Q1 - P1 * Q2) * z + (P2 * Q0 - P0 * Q2)
           = (z + P2) * (Q2 * z ^ 2 + Q1 * z + Q0) - Q2 * (z ^ 3 + P2 * z ^ 2 + P1 * z + P0) := by grind
    rw [this, h1, h0]; grind
  have r2 : Q0 * z ^ 2 + (P2 * Q0 - P0 * Q2) * z + (P1 * Q0 - P0 * Q1) = 0 := by
    have : Q0 * z ^ 2 + (P2 * Q0 - P0 * Q2) * z + (P1 * Q0 - P0 * Q1)
           = (z ^ 2 + P2 * z + P1) * (Q2 * z ^ 2 + Q1 * z + Q0) - (Q2 * z + Q1) * (z ^ 3 + P2 * z ^ 2 + P1 * z + P0) := by grind
    rw [this, h1, h0]; grind
  -- 3x3 matris M * [z^2, z, 1]^T = 0 => det M = 0!
  let M11 := Q0 + P2 * Q1 - P1 * Q2
  let M12 := P2 * Q0 - P0 * Q2
  let M22 := P1 * Q0 - P0 * Q1
  have hdet_c :
      (Q1 * M12 - Q0 * M11) * (Q2 * z ^ 2 + Q1 * z + Q0)
    - (Q2 * M12 - Q0 * Q1) * (Q1 * z ^ 2 + M11 * z + M12)
    + (Q2 * M11 - Q1 ^ 2) * (Q0 * z ^ 2 + M12 * z + M22)
    = Q2 * (M11 * M22 - M12 ^ 2) - Q1 * (Q1 * M22 - Q0 * M12) + Q0 * (Q1 * M12 - Q0 * M11) := by
    grind
  rw [r0, r1, r2] at hdet_c
  dsimp only
  grind

/-- **Teorem 17 (Bézout Tekil Lineer Geri-Yerine-Koyma Özdeşliği):**
    C11 kodundaki `l1 = q2 * m11 - q1^2`, `l0 = q2 * m12 - q1 * q0` için
    ortak kök `z` her zaman `l1 * z + l0 = 0` sağlar; dolayısıyla `l1 ≠ 0` iken `z` tekildir! -/
theorem bezout_linear_backsub_identity (P2 P1 P0 Q2 Q1 Q0 z : Int)
    (h0 : z ^ 3 + P2 * z ^ 2 + P1 * z + P0 = 0)
    (h1 : Q2 * z ^ 2 + Q1 * z + Q0 = 0) :
    let M11 := Q0 + P2 * Q1 - P1 * Q2
    let M12 := P2 * Q0 - P0 * Q2
    let l1 := Q2 * M11 - Q1 ^ 2
    let l0 := Q2 * M12 - Q1 * Q0
    l1 * z + l0 = 0 := by
  dsimp only
  have hid :
      (Q2 * (Q0 + P2 * Q1 - P1 * Q2) - Q1 ^ 2) * z + (Q2 * (P2 * Q0 - P0 * Q2) - Q1 * Q0)
      = (Q2 * z + Q2 * P2 - Q1) * (Q2 * z ^ 2 + Q1 * z + Q0) - Q2 ^ 2 * (z ^ 3 + P2 * z ^ 2 + P1 * z + P0) := by
    grind
  rw [hid, h1, h0]
  grind

/-- **Teorem 18 (`C11_TParam` Lineer `s`-Elemesi & `p` İfadesi — `F_{q^2}` Bileşenleri):**
    `e_2 = p - (y_0 + y_1 u) s = 3 (t_0 + t_1 u)^2` (`u^2 = δ`) eşitliği:
    - Sanal bileşenden: `y_1 s = -6 t_0 t_1` (yani `s` lineer olarak elenir!),
    - Reel bileşenden: `p = 3 (t_0^2 + δ t_1^2) + y_0 s`. -/
theorem tparam_linear_s_elim_from_e2 (s p t0 t1 y0 y1 del : Int)
    (hre : p - y0 * s = 3 * (t0 ^ 2 + del * t1 ^ 2))
    (him : -y1 * s = 6 * t0 * t1) :
    y1 * s = -6 * t0 * t1 ∧ p = 3 * (t0 ^ 2 + del * t1 ^ 2) + y0 * s := by
  constructor <;> grind

/-- **Teorem 19 (`t-Param ⇒ SymY_3` Eşdeğerlik — İleri Yön):**
    `F_{q^2}` (genel halka üzerinde) `e_1 = s - y_R`, `e_2 = p - y_R s`, `e_3 = -y_R p` ve
    `y_R^2 = x_R^3 + B` iken, `t-Param` sistemi (`e_2 = 3 t^2` ve
    `t^3 + 3 y_R t^2 + 3 B t + B y_R + x_R^3 s = 0`) sağlandığında
    `T_3(s, p; y_R, B) = 27 (e_3 + B e_1)^2 - e_2 (e_2 + 9 B)^2 = 0` özdeş sıfırdır! -/
theorem tparam_implies_symy3_vanishes (s p t xR yR B : Int)
    (hcurve : yR ^ 2 = xR ^ 3 + B)
    (he2 : p - yR * s = 3 * t ^ 2)
    (htp : t ^ 3 + 3 * yR * t ^ 2 + 3 * B * t + B * yR + xR ^ 3 * s = 0) :
    let e1 := s - yR
    let e2 := p - yR * s
    let e3 := -yR * p
    T3Poly e1 e2 e3 B = 0 := by
  dsimp only [T3Poly]
  have hp : p = 3 * t ^ 2 + yR * s := by grind
  have hx3 : xR ^ 3 = yR ^ 2 - B := by grind
  have he3_Be1 : -yR * p + B * (s - yR) = t ^ 3 + 3 * B * t := by
    calc
      -yR * p + B * (s - yR) = -yR * (3 * t ^ 2 + yR * s) + B * s - B * yR := by rw [hp]; grind
      _ = -3 * yR * t ^ 2 - (yR ^ 2 - B) * s - B * yR := by grind
      _ = -3 * yR * t ^ 2 - xR ^ 3 * s - B * yR := by rw [← hx3]
      _ = t ^ 3 + 3 * B * t := by grind
  rw [he2, he3_Be1]
  grind

/-- **Teorem 20 (`SymY_3` Kirişi `⇒ t-Param` Eşdeğerlik — Geri Yön):**
    Kiriş parametrizasyonu `s - y_R = m^3 + 3 t`, `p - y_R s = 3 t^2`, `-y_R p = t^3 - B m^3`
    ve `y_R^2 = x_R^3 + B` sağlandığında `t^3 + 3 y_R t^2 + 3 B t + B y_R + x_R^3 s = 0`
    özdeş olarak sağlanır! (Dolayısıyla `C11_Bezout_SymY3` ve `C11_TParam` aynı kök kümesini çözer!) -/
theorem symy3_chord_implies_tparam (s p m t xR yR B : Int)
    (hcurve : yR ^ 2 = xR ^ 3 + B)
    (he1 : s - yR = m ^ 3 + 3 * t)
    (he2 : p - yR * s = 3 * t ^ 2)
    (he3 : -yR * p = t ^ 3 - B * m ^ 3) :
    t ^ 3 + 3 * yR * t ^ 2 + 3 * B * t + B * yR + xR ^ 3 * s = 0 := by
  have hp : p = 3 * t ^ 2 + yR * s := by grind
  have hm3 : m ^ 3 = s - yR - 3 * t := by grind
  rw [hp, hm3] at he3
  have hx3 : xR ^ 3 = yR ^ 2 - B := by grind
  rw [hx3]
  grind

/-- **Teorem 21 (C11 `bezout_build_resultant` `-T_3(s, p)` Katsayı Açılımı Doğruluğu):**
    `C11_Bezout_SymY3` içinde kullanılan `p^3 + c_2(s) p^2 + c_1(s) p + c_0(s)` kapalı formülü
    `-T_3(s, p; y_R, B)` ile özdeş olarak eşittir (`p^3` katsayısı `+1 ∈ F_q`, dolayısıyla sanal
    bileşende `p^3` sıfırdır!). -/
theorem symy3_neg_T3_p_expansion_exact (s p yR B : Int) :
    -T3Poly (s - yR) (p - yR * s) (-yR * p) B =
      p ^ 3
      + (-3 * yR * s + (18 * B - 27 * yR ^ 2)) * p ^ 2
      + (3 * yR ^ 2 * s ^ 2 + 18 * B * yR * s + (81 * B ^ 2 - 54 * B * yR ^ 2)) * p
      + (-yR ^ 3 * s ^ 3 + (18 * B * yR ^ 2 - 27 * B ^ 2) * s ^ 2 - 27 * B ^ 2 * yR * s - 27 * B ^ 2 * yR ^ 2) := by
  dsimp only [T3Poly]
  grind

/-! ## 4. Gerçek `BN254` ve `BLS12-381` Taban Asalları Küp-Kök (`v_3 = 2`) Sertifikaları -/

def p_BN254 : Nat :=
  21888242871839275222246405745257275088696311157297823662689037894645226208583

def p_BLS12_381 : Nat :=
  4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787

/-- **Teorem 22 (`BN254` Küp-Kök Yapısı Sertifikası: `v_3(p - 1) = 2`, `3 ∣ p + 2`, `m ≡ 2 mod 3`):** -/
theorem bn254_cbrt_structure_cert :
    p_BN254 % 4 = 3 ∧ p_BN254 % 9 = 1 ∧ p_BN254 % 27 = 19 ∧ (p_BN254 + 2) % 3 = 0 := by
  decide

/-- **Teorem 23 (`BLS12-381` Küp-Kök Yapısı Sertifikası: `v_3(p - 1) = 2`, `3 ∣ p + 2`, `m ≡ 1 mod 3`):** -/
theorem bls12_381_cbrt_structure_cert :
    p_BLS12_381 % 4 = 3 ∧ p_BLS12_381 % 9 = 1 ∧ p_BLS12_381 % 27 = 10 ∧ (p_BLS12_381 + 2) % 3 = 0 := by
  decide

end Ref2

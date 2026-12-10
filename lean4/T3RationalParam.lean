/-!
# Temel Sütun 3 (`pillar3_macaulay_free_tm_rational_param`) — Lean 4.36.0 Biçimsel İspat Modülü

Genel j = 0 eğrisi `E_B : y^2 = x^3 + B` için kübik `T_3` hiperyüzeyinin
birasyonel rasyonel parametrizasyonu, doğrusal `s(t), p(t)` elemesi,
kiriş `y`-kesişimi (`t = c = y_1 - m x_1 = -y_R - m x_R`) geometrik özdeşliği,
`F_{q^2}` doğrusal sanal-kısım elemesi, tek-adım Öklid derece-9 bileşke bölünebilirliği
ve parabolik `T_4` özdeşliklerinin sıfır-aksiyom (`0 sorry`, `0 admit`, `0 native_decide`)
biçimsel ispatları.
-/

namespace Pillar3

/-- Genel `B` için `T_3` hiperyüzeyi tanımlayıcı polinomu:
    `T_3^(B)(e_1, e_2, e_3) = 27 (e_3 + B e_1)^2 - e_2 (e_2 + 9 B)^2`. -/
def T3Poly (B e1 e2 e3 : Int) : Int :=
  27 * (e3 + B * e1) ^ 2 - e2 * (e2 + 9 * B) ^ 2

/-- **Teorem 1a (Genel-B T_3 Rasyonel Parametrizasyonu):**
    Her `B, e1, e2, e3, t : Int` için `e2 = 3 t^2` ve `e3 = t (t^2 + 3 B) - B e1`
    ise `T_3^(B)(e1, e2, e3) = 0`. -/
theorem t3_rational_param_general_B (B e1 e2 e3 t : Int)
    (he2 : e2 = 3 * t ^ 2)
    (he3 : e3 = t * (t ^ 2 + 3 * B) - B * e1) :
    T3Poly B e1 e2 e3 = 0 := by
  unfold T3Poly
  grind

/-- **Teorem 1b (Birasyonel Ters Harita Özdeşliği):**
    `e2 = 3 t^2` ve `e3 = t (t^2 + 3 B) - B e1` altında
    `3 (e3 + B e1) = t (e2 + 9 B)`, yani `e2 + 9 B ≠ 0` iken
    `t = 3 (e3 + B e1) / (e2 + 9 B)` tek olarak geri kurtarılır. -/
theorem t3_rational_param_inverse_t (B e1 e2 e3 t : Int)
    (he2 : e2 = 3 * t ^ 2)
    (he3 : e3 = t * (t ^ 2 + 3 * B) - B * e1) :
    3 * (e3 + B * e1) = t * (e2 + 9 * B) := by
  grind

/-- **Teorem 2a (Lineer Eleme — s(t) Kapalı Formülü):**
    `yR^2 - xR^3 = B`, `e1 = s - yR`, `p - yR * s = 3 t^2` ve
    `-yR * p = t (t^2 + 3 B) - B (s - yR)` varsayımları altında
    `xR^3 * s + t^3 + 3 yR t^2 + 3 B t + B yR = 0`. -/
theorem t3_linear_elim_s (B xR yR t s p : Int)
    (hcurve : yR ^ 2 - xR ^ 3 = B)
    (hp : p - yR * s = 3 * t ^ 2)
    (he3 : -yR * p = t * (t ^ 2 + 3 * B) - B * (s - yR)) :
    xR ^ 3 * s + t ^ 3 + 3 * yR * t ^ 2 + 3 * B * t + B * yR = 0 := by
  grind

/-- **Teorem 2b (Lineer Eleme — p(t) Kapalı Formülü):**
    Aynı varsayımlarla `xR^3 * p + yR t^3 + 3 B t^2 + 3 B yR t + B yR^2 = 0`. -/
theorem t3_linear_elim_p (B xR yR t s p : Int)
    (hcurve : yR ^ 2 - xR ^ 3 = B)
    (hp : p - yR * s = 3 * t ^ 2)
    (he3 : -yR * p = t * (t ^ 2 + 3 * B) - B * (s - yR)) :
    xR ^ 3 * p + yR * t ^ 3 + 3 * B * t ^ 2 + 3 * B * yR * t + B * yR ^ 2 = 0 := by
  grind

/-- **Teorem 2c (Ters Yön — Kapalı s(t), p(t) Formülleri T_3'ü Özdeş Sıfırlar):**
    `yR^2 - xR^3 = B`, `y1 + y2 = s`, `y1 * y2 = p`,
    `xR^3 * s = -(t^3 + 3 yR t^2 + 3 B t + B yR)` ve `p = 3 t^2 + yR * s`
    sağlandığında `xR^6 * T_3^(B)(y1 + y2 - yR, y1 y2 - yR(y1+y2), -yR y1 y2) = 0`. -/
theorem t3_closed_sp_vanishes_T3 (B xR yR t s p y1 y2 : Int)
    (hcurve : yR ^ 2 - xR ^ 3 = B)
    (hs_sum : y1 + y2 = s)
    (hp_prod : y1 * y2 = p)
    (hs_closed : xR ^ 3 * s = -(t ^ 3 + 3 * yR * t ^ 2 + 3 * B * t + B * yR))
    (hp_closed : p = 3 * t ^ 2 + yR * s) :
    xR ^ 6 * T3Poly B (y1 + y2 - yR) (y1 * y2 - yR * (y1 + y2)) (-yR * y1 * y2) = 0 := by
  unfold T3Poly
  grind

/-- **Teorem 3a (Geometrik Kiriş Özdeşliği — e_1):**
    `P_1, P_2, P_3` noktaları `y = m x + t` kirişi üzerindeyken
    (`x1 + x2 + x3 = m^2`) `e_1 = y1 + y2 + y3 = m^3 + 3 t`. -/
theorem t3_geometric_chord_e1 (x1 x2 x3 y1 y2 y3 m t : Int)
    (hy1 : y1 = m * x1 + t)
    (hy2 : y2 = m * x2 + t)
    (hy3 : y3 = m * x3 + t)
    (hσ1 : x1 + x2 + x3 = m ^ 2) :
    y1 + y2 + y3 = m ^ 3 + 3 * t := by
  grind

/-- **Teorem 3b (Geometrik Kiriş Özdeşliği — e_2 = 3 t^2):**
    Kiriş üzerindeki üç nokta için (`σ_1 = m^2`, `σ_2 = -2 m t`)
    `m`-terimleri tam sadeleşir ve `e_2 = y1 y2 + y1 y3 + y2 y3 = 3 t^2`. -/
theorem t3_geometric_chord_e2 (x1 x2 x3 y1 y2 y3 m t : Int)
    (hy1 : y1 = m * x1 + t)
    (hy2 : y2 = m * x2 + t)
    (hy3 : y3 = m * x3 + t)
    (hσ1 : x1 + x2 + x3 = m ^ 2)
    (hσ2 : x1 * x2 + x1 * x3 + x2 * x3 = -(2 * m * t)) :
    y1 * y2 + y1 * y3 + y2 * y3 = 3 * t ^ 2 := by
  grind

/-- **Teorem 3c (Geometrik Kiriş Özdeşliği — e_3 = t^3 - B m^3 = t(t^2+3B) - B e_1):**
    `σ_3 = x1 x2 x3 = t^2 - B` altında `e_3 = t^3 - B m^3` ve
    `e_3 = t (t^2 + 3 B) - B e_1`. -/
theorem t3_geometric_chord_e3 (B x1 x2 x3 y1 y2 y3 m t : Int)
    (hy1 : y1 = m * x1 + t)
    (hy2 : y2 = m * x2 + t)
    (hy3 : y3 = m * x3 + t)
    (hσ1 : x1 + x2 + x3 = m ^ 2)
    (hσ2 : x1 * x2 + x1 * x3 + x2 * x3 = -(2 * m * t))
    (hσ3 : x1 * x2 * x3 = t ^ 2 - B) :
    y1 * y2 * y3 = t ^ 3 - B * m ^ 3 ∧
    y1 * y2 * y3 = t * (t ^ 2 + 3 * B) - B * (y1 + y2 + y3) := by
  constructor <;> grind

/-- **Teorem 3d (Geometrik t = y-Kesişimi Özdeşliği):**
    Kiriş `y = m x + t` üzerindeki `P_1, P_2, P_3` için
    `3 (e_3 + B e_1) = t (e_2 + 9 B)` ve `T_3^(B)(e_1, e_2, e_3) = 0`.
    Yani `t`, kirişin tam `y`-ekseni kesişimidir (`t = y_1 - m x_1 = -y_R - m x_R`). -/
theorem t3_geometric_t_is_yintercept (B x1 x2 x3 y1 y2 y3 m t : Int)
    (hy1 : y1 = m * x1 + t)
    (hy2 : y2 = m * x2 + t)
    (hy3 : y3 = m * x3 + t)
    (hσ1 : x1 + x2 + x3 = m ^ 2)
    (hσ2 : x1 * x2 + x1 * x3 + x2 * x3 = -(2 * m * t))
    (hσ3 : x1 * x2 * x3 = t ^ 2 - B) :
    3 * (y1 * y2 * y3 + B * (y1 + y2 + y3)) =
      t * ((y1 * y2 + y1 * y3 + y2 * y3) + 9 * B) ∧
    T3Poly B (y1 + y2 + y3) (y1 * y2 + y1 * y3 + y2 * y3) (y1 * y2 * y3) = 0 := by
  unfold T3Poly
  constructor <;> grind

/-- **Teorem 3e (Kiriş Eğimi Kübü ve Kapalı s(t) Denkliği):**
    `xR * m = -(t + yR)`, `yR^2 - xR^3 = B` ve `s - yR - 3 t = m^3`
    koşulları doğrudan `xR^3 * s + t^3 + 3 yR t^2 + 3 B t + B yR = 0` verir. -/
theorem t3_slope_cube_gives_s (B xR yR m t s : Int)
    (hcurve : yR ^ 2 - xR ^ 3 = B)
    (hslope : xR * m = -(t + yR))
    (hm3 : s - yR - 3 * t = m ^ 3) :
    xR ^ 3 * s + t ^ 3 + 3 * yR * t ^ 2 + 3 * B * t + B * yR = 0 := by
  grind

/-- **Teorem 4 (F_{q^2} Doğrusal Sanal-Kısım Elemesi):**
    `F_{q^2} = F_q[u]/(u^2 - δ)` üzerinde `t = t0 + t1 u`, `yR = y0 + y1 u` ve
    `s ∈ F_q` için `p = 3 t^2 + yR * s` ifadesinin gerçel ve sanal bileşenleri:
    `p_re = 3 (t0^2 + δ t1^2) + y0 * s`, `p_im = 6 t0 t1 + y1 * s`.
    Dolayısıyla `p ∈ F_q` (`p_im = 0`) ancak ve ancak `y1 * s = -(6 * t0 * t1)`. -/
theorem fq2_imag_linear_elim (δ t0 t1 y0 y1 s p0 p1 : Int)
    (hp0 : p0 = 3 * (t0 ^ 2 + δ * t1 ^ 2) + y0 * s)
    (hp1 : p1 = 3 * (2 * t0 * t1) + y1 * s) :
    (p1 = 0 ↔ y1 * s = -(6 * t0 * t1)) ∧
    p0 = 3 * t0 ^ 2 + 3 * δ * t1 ^ 2 + y0 * s := by
  constructor
  · constructor <;> intro h <;> grind
  · grind

/-- **Teorem 5 (Macaulay-Sız Tek-Adım Öklid Derece-9 Bileşke Bölünebilirliği):**
    `F_0(t_0) = t_0^3 + P t_0^2 + Q t_0 + R` ve `F_1(t_0) = A t_0^2 + B t_0 + C`
    için `L_1 = A (A Q - C) - B (A P - B)` ve `L_0 = A^2 R - C (A P - B)` olsun.
    (a) `A L_0^2 - B L_0 L_1 + C L_1^2`, `A^2` ile tam bölünür ve bölüm tam 5×5
        Sylvester bileşkesine eşittir;
    (b) `F_0(t_0) = 0` ve `F_1(t_0) = 0` ortak kökünde `L_1 * t_0 + L_0 = 0` ve
        `A L_0^2 - B L_0 L_1 + C L_1^2 = 0` sağlanır. -/
theorem fq2_resultant_A2_divides (A B C P Q R : Int) :
    let L1 := A * (A * Q - C) - B * (A * P - B)
    let L0 := A ^ 2 * R - C * (A * P - B)
    let ResSyl :=
      A ^ 3 * R ^ 2
      - A ^ 2 * B * Q * R
      + A ^ 2 * C * Q ^ 2
      - 2 * A ^ 2 * C * P * R
      + A * B ^ 2 * P * R
      - A * B * C * P * Q
      + 3 * A * B * C * R
      + A * C ^ 2 * P ^ 2
      - 2 * A * C ^ 2 * Q
      - B ^ 3 * R
      + B ^ 2 * C * Q
      - B * C ^ 2 * P
      + C ^ 3
    A * L0 ^ 2 - B * L0 * L1 + C * L1 ^ 2 = A ^ 2 * ResSyl := by
  grind

/-- **Teorem 5b (Ortak Kök için Tek-Bölme Kurtarımı):**
    `F_0(t_0) = 0` ve `F_1(t_0) = 0` ise `L_1 * t_0 + L_0 = 0`. -/
theorem fq2_common_root_linear_recovery (A B C P Q R t0 : Int)
    (hf0 : t0 ^ 3 + P * t0 ^ 2 + Q * t0 + R = 0)
    (hf1 : A * t0 ^ 2 + B * t0 + C = 0) :
    (A * (A * Q - C) - B * (A * P - B)) * t0 + (A ^ 2 * R - C * (A * P - B)) = 0 := by
  grind

/-- **Teorem 6 (Keşif 3 — Parabolik T_4 Karakteristik Polinom Özdeşliği):**
    `yR^2 = xR^3 + B` ve parabolik kısıt `w = -yR * u - xR^2 - v * xR` altında
    `Y^4 + c3 Y^3 + c2 Y^2 + c1 Y + c0` karakteristik polinomu `Y = -yR` noktasında
    özdeş sıfırlanır ve `c0 + yR * S3 = 0` çarpanlaması tam sağlanır. -/
theorem parabolic_t4_root_minus_yR (B xR yR u v : Int)
    (hcurve : yR ^ 2 = xR ^ 3 + B) :
    let w := -yR * u - xR ^ 2 - v * xR
    let c3 := 3 * u * v - u ^ 3
    let c2 := v ^ 3 - 3 * v * w + 3 * u ^ 2 * w - 2 * B
    let c1 := -3 * (B * u * v + u * w ^ 2)
    let c0 := B ^ 2 - B * v ^ 3 + 3 * B * v * w + w ^ 3
    let S1 := yR - c3
    let S2 := c2 + yR * S1
    let S3 := yR * S2 - c1
    ((-yR) ^ 4 + c3 * (-yR) ^ 3 + c2 * (-yR) ^ 2 + c1 * (-yR) + c0 = 0) ∧
    (c0 + yR * S3 = 0) := by
  constructor <;> grind

end Pillar3

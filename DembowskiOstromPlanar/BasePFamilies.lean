module

public import DembowskiOstromPlanar.CaseAEven

/-!
# Theorem 4: Base-`P` Two-Subfield CRT Reduction, Families 1–3, and Family 4 Universal Sub-Theorems

For ANY `r ≥ 1`, prime `p ≥ 5`, `P = p^r`, and `n = 6r`, this module proves:
1. **Base-`P` Two-Subfield CRT Reduction (`crt_reduction_3_mul_pow2`):**
   If `1 ≤ d ≤ P^6 - 1` satisfies `d ≡ 1 + P [MOD P^3 - 1]` and
   `d ≡ 2 [MOD P^2 - 1] ∨ d ≡ 2 * P [MOD P^2 - 1]`, then either `d ∈ {1 + P^4, P + P^3}`
   (planar Dembowski–Ostrom monomials) or `d` (or its `P^3`-shift) belongs to one of
   Families 1–4.
2. **Family 1 (`c = (0,0,1)`):** `family1_violates` — complete for ALL `r ≥ 1`, `p ≥ 5`.
3. **Family 2 (`c = (0,1,1)`):** `family2_violates` — complete for ALL `r ≥ 1`, `p ≥ 5`.
4. **Family 3 (`c = (1,0,1)`):** `family3_violates` — complete for ALL `r ≥ 1`, `p ≥ 5`.
5. **Family 4 (`c = (1,1,1)`) Universal Sub-Theorems 1–3** for ALL `r ≥ 1`, `p ≥ 5`:
   - `family4_v0_v1_zero` (immediately closes `n = 6`!),
   - `family4_op1_balanced` (`v₀, v₁ ≥ 1` with `max(v₀, v₁) ≤ 2 min(v₀, v₁)`),
   - `family4_op1_interior_digit` (`v₀ ≥ 1, v₁ = 0` with `1 ≤ d_{1, v₀} ≤ p - 2`, and symmetric).
-/

@[expose] public section

namespace DembowskiOstromPlanar

/-! ## Section 0: 6-Block Packing, Cyclic Shift Algebra, and Digit-Sum Pair Lemmas -/

/-- Pack 6 base-`P` blocks `(b0, b1, b2, b3, b4, b5)` into a natural number. -/
def pack6 (P b0 b1 b2 b3 b4 b5 : ℕ) : ℕ :=
  b0 + b1 * P + b2 * P ^ 2 + b3 * P ^ 3 + b4 * P ^ 4 + b5 * P ^ 5

/-- Integer version of `pack6` for zero-friction modular arithmetic mod `P^6 - 1`. -/
def pack6Z (P a0 a1 a2 a3 a4 a5 : ℤ) : ℤ :=
  a0 + a1 * P + a2 * P ^ 2 + a3 * P ^ 3 + a4 * P ^ 4 + a5 * P ^ 5

lemma pack6_cast (P b0 b1 b2 b3 b4 b5 : ℕ) :
    (pack6 P b0 b1 b2 b3 b4 b5 : ℤ) = pack6Z P b0 b1 b2 b3 b4 b5 := by
  simp only [pack6, pack6Z]; push_cast; ring

lemma pack6_le {P b0 b1 b2 b3 b4 b5 : ℕ} (hP : 2 ≤ P)
    (h0 : b0 < P) (h1 : b1 < P) (h2 : b2 < P) (h3 : b3 < P) (h4 : b4 < P) (h5 : b5 < P) :
    pack6 P b0 b1 b2 b3 b4 b5 ≤ P ^ 6 - 1 := by
  have hmax : pack6 P (P - 1) (P - 1) (P - 1) (P - 1) (P - 1) (P - 1) = P ^ 6 - 1 := by
    have hP6 : 1 ≤ P ^ 6 := Nat.one_le_pow 6 P (by omega)
    simp only [pack6]; zify [hP6, (by omega : 1 ≤ P)]; ring
  have hle : pack6 P b0 b1 b2 b3 b4 b5 ≤ pack6 P (P - 1) (P - 1) (P - 1) (P - 1) (P - 1) (P - 1) := by
    simp only [pack6]
    have m1 := Nat.mul_le_mul_right P (by omega : b1 ≤ P - 1)
    have m2 := Nat.mul_le_mul_right (P ^ 2) (by omega : b2 ≤ P - 1)
    have m3 := Nat.mul_le_mul_right (P ^ 3) (by omega : b3 ≤ P - 1)
    have m4 := Nat.mul_le_mul_right (P ^ 4) (by omega : b4 ≤ P - 1)
    have m5 := Nat.mul_le_mul_right (P ^ 5) (by omega : b5 ≤ P - 1)
    omega
  omega

lemma pack6Z_mul_P_modEq (P a0 a1 a2 a3 a4 a5 : ℤ) :
    P * pack6Z P a0 a1 a2 a3 a4 a5 ≡ pack6Z P a5 a0 a1 a2 a3 a4 [ZMOD P ^ 6 - 1] :=
  Int.modEq_iff_dvd.mpr ⟨-a5, by simp only [pack6Z]; ring⟩

lemma pack6Z_mul_P2_modEq (P a0 a1 a2 a3 a4 a5 : ℤ) :
    P ^ 2 * pack6Z P a0 a1 a2 a3 a4 a5 ≡ pack6Z P a4 a5 a0 a1 a2 a3 [ZMOD P ^ 6 - 1] :=
  Int.modEq_iff_dvd.mpr ⟨-(a4 + a5 * P), by simp only [pack6Z]; ring⟩

lemma pack6Z_mul_P3_modEq (P a0 a1 a2 a3 a4 a5 : ℤ) :
    P ^ 3 * pack6Z P a0 a1 a2 a3 a4 a5 ≡ pack6Z P a3 a4 a5 a0 a1 a2 [ZMOD P ^ 6 - 1] :=
  Int.modEq_iff_dvd.mpr ⟨-(a3 + a4 * P + a5 * P ^ 2), by simp only [pack6Z]; ring⟩

lemma pack6Z_mul_P4_modEq (P a0 a1 a2 a3 a4 a5 : ℤ) :
    P ^ 4 * pack6Z P a0 a1 a2 a3 a4 a5 ≡ pack6Z P a2 a3 a4 a5 a0 a1 [ZMOD P ^ 6 - 1] :=
  Int.modEq_iff_dvd.mpr ⟨-(a2 + a3 * P + a4 * P ^ 2 + a5 * P ^ 3), by simp only [pack6Z]; ring⟩

lemma pack6Z_mul_P5_modEq (P a0 a1 a2 a3 a4 a5 : ℤ) :
    P ^ 5 * pack6Z P a0 a1 a2 a3 a4 a5 ≡ pack6Z P a1 a2 a3 a4 a5 a0 [ZMOD P ^ 6 - 1] :=
  Int.modEq_iff_dvd.mpr ⟨-(a1 + a2 * P + a3 * P ^ 2 + a4 * P ^ 3 + a5 * P ^ 4), by simp only [pack6Z]; ring⟩

lemma pack6Z_add (P a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℤ) :
    pack6Z P a0 a1 a2 a3 a4 a5 + pack6Z P b0 b1 b2 b3 b4 b5 =
    pack6Z P (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) := by
  simp only [pack6Z]; ring

lemma pack6Z_smul (P c a0 a1 a2 a3 a4 a5 : ℤ) :
    c * pack6Z P a0 a1 a2 a3 a4 a5 =
    pack6Z P (c * a0) (c * a1) (c * a2) (c * a3) (c * a4) (c * a5) := by
  simp only [pack6Z]; ring

/-- Reusable 6-block violation helper for `n = 6 * r`, `P = p^r`. -/
lemma violates_blocks6 {p r e d b0 b1 b2 b3 b4 b5 : ℕ}
    (hp : 2 ≤ p) (hr : 1 ≤ r)
    (he1 : 1 ≤ e) (he2 : e ≤ (p ^ r) ^ 6 - 1)
    (hd1 : 1 ≤ d)
    (h0 : b0 < p ^ r) (h1 : b1 < p ^ r) (h2 : b2 < p ^ r)
    (h3 : b3 < p ^ r) (h4 : b4 < p ^ r) (h5 : b5 < p ^ r)
    (hpos : 1 ≤ pack6 (p ^ r) b0 b1 b2 b3 b4 b5)
    (hmod : (e : ℤ) * (d : ℤ) ≡ pack6Z (p ^ r) b0 b1 b2 b3 b4 b5 [ZMOD ((p ^ r : ℤ) ^ 6 - 1)])
    (hgt : digitSum p b0 + digitSum p b1 + digitSum p b2 +
           digitSum p b3 + digitSum p b4 + digitSum p b5 >
           digitSum p e + 3 * r * (p - 1)) :
    ViolatesStickelberger p (6 * r) d := by
  have hP2 : 2 ≤ p ^ r := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega) hr)
  have hP6 : 1 ≤ (p ^ r) ^ 6 := Nat.one_le_pow 6 (p ^ r) (by omega)
  have hpow : p ^ (6 * r) = (p ^ r) ^ 6 := by rw [mul_comm, pow_mul]
  have hle := pack6_le hP2 h0 h1 h2 h3 h4 h5
  refine ⟨e, he1, by rw [hpow]; exact he2, ?_⟩
  have hstar : starOp p (6 * r) e d = pack6 (p ^ r) b0 b1 b2 b3 b4 b5 := by
    apply starOp_eq_of_int_modEq hp (by omega) he1 hd1 hpos (by rw [hpow]; exact hle)
    rw [hpow, pack6_cast]
    have hqm1 : (((p ^ r) ^ 6 - 1 : ℕ) : ℤ) = (p ^ r : ℤ) ^ 6 - 1 := by zify [hP6]
    rw [hqm1]
    exact hmod
  rw [hstar, pack6, digitSum_blocks6 hp h0 h1 h2 h3 h4 h5]
  have : 6 * r * (p - 1) = 2 * (3 * r * (p - 1)) := by ring
  omega

/-- Digit-sum pair lemma for `x + (p^r + 2 - x) = p^r + 2` when `x % p ∉ {0, 1, 2}`. -/
lemma digitSum_add_sub_pow_add_two {p r x : ℕ} (hp : 5 ≤ p)
    (hr : 1 ≤ r) (hx2 : 2 ≤ x) (hxr : x < p ^ r)
    (hm0 : x % p ≠ 0) (hm1 : x % p ≠ 1) (hm2 : x % p ≠ 2) :
    digitSum p x + digitSum p (p ^ r + 2 - x) = r * (p - 1) + 3 := by
  have hp0 : 0 < p := by omega
  set a := x % p
  set b := x / p
  have ha_ge : 3 ≤ a := by omega
  have ha_lt : a < p := Nat.mod_lt x hp0
  have hpr : p ^ r = p * p ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  have hdiv : b < p ^ (r - 1) := by
    rw [Nat.div_lt_iff_lt_mul hp0]; simpa [mul_comm, ← hpr] using hxr
  have hpr1 : 1 ≤ p ^ (r - 1) := Nat.one_le_pow (r - 1) p hp0
  have hx_eq : x = a + p * b := (Nat.mod_add_div x p).symm
  have hcomp_eq : p ^ r + 2 - x = (p + 2 - a) + p * (p ^ (r - 1) - 1 - b) := by
    have h1 : a ≤ p + 2 := by omega
    have h2 : b ≤ p ^ (r - 1) - 1 := by omega
    have h3 : x ≤ p ^ r + 2 := by omega
    rw [hx_eq] at h3 ⊢
    zify [h1, h2, h3, hpr1]
    have hprz : (p ^ r : ℤ) = (p : ℤ) * (p ^ (r - 1) : ℤ) := by exact_mod_cast hpr
    rw [hprz]; push_cast; ring
  rw [hcomp_eq, digitSum_add_mul (by omega) (by omega)]
  have hlhs : digitSum p x = a + digitSum p b := by
    rw [hx_eq, digitSum_add_mul (by omega) ha_lt]
  rw [hlhs]
  have ih := digitSum_add_sub_pow_pred (by omega) (r - 1) b hdiv
  have hr_eq : (r - 1) * (p - 1) + (p - 1) = r * (p - 1) := by
    calc (r - 1) * (p - 1) + (p - 1) = ((r - 1) + 1) * (p - 1) := by ring
      _ = r * (p - 1) := by rw [Nat.sub_add_cancel hr]
  omega

/-- Digit sum of `p^v - c` for `1 ≤ c ≤ p - 1`, `v ≥ 1`: equals `v * (p - 1) + 1 - c`. -/
lemma digitSum_pow_sub_small {p v c : ℕ} (hp : 2 ≤ p) (hv : 1 ≤ v) (hc1 : 1 ≤ c) (hcp : c < p) :
    digitSum p (p ^ v - c) = v * (p - 1) + 1 - c := by
  have hpv1 : 1 ≤ p ^ (v - 1) := Nat.one_le_pow (v - 1) p (by omega)
  have hpow : p ^ v = p * p ^ (v - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hv, pow_succ']
  have hEq : p ^ v - c = (p - c) + p * (p ^ (v - 1) - 1) := by
    have hcle : c ≤ p ^ v := le_trans (le_of_lt hcp) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hv)
    have hpowz : (p : ℤ) ^ v = (p : ℤ) * (p : ℤ) ^ (v - 1) := by exact_mod_cast hpow
    zify [hcle, (by omega : c ≤ p), hpv1]; rw [hpowz]; ring
  rw [hEq, digitSum_add_mul hp (by omega), digitSum_pow_pred hp (v - 1)]
  have hv_eq : (v - 1) * (p - 1) + (p - 1) = v * (p - 1) := by
    calc (v - 1) * (p - 1) + (p - 1) = ((v - 1) + 1) * (p - 1) := by ring
      _ = v * (p - 1) := by rw [Nat.sub_add_cancel hv]
  omega

/-- Extract exact `p`-adic valuation `v < r` of `x < p^r` with `p ∣ x` and `1 ≤ x`. -/
lemma padic_val_extract {p : ℕ} (hp : 2 ≤ p) :
    ∀ r x : ℕ, 1 ≤ r → 1 ≤ x → x < p ^ r → p ∣ x →
      ∃ v t' : ℕ, 1 ≤ v ∧ v < r ∧ 1 ≤ t' ∧ t' < p ^ (r - v) ∧ ¬ p ∣ t' ∧ x = p ^ v * t' := by
  intro r x hr hx1 hxr hdvd
  obtain ⟨v, s, t, U, hvs, ht1, htp, hU, hx_eq⟩ := nat_padic_split hp r x hr hx1 hxr
  have hv1 : 1 ≤ v := by
    by_contra hv0
    have : v = 0 := by omega
    subst this; simp at hx_eq
    have hmod : (t + p * U) % p = t := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have h0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [← hx_eq, h0] at hmod; omega
  set t' := t + p * U
  have ht'_lt : t' < p ^ (r - v) := by
    have h1 : r - v = s + 1 := by omega
    rw [h1, pow_succ']
    have hm : p * (U + 1) ≤ p * p ^ s := Nat.mul_le_mul_left p (by omega : U + 1 ≤ p ^ s)
    have hmul : p * (U + 1) = p * U + p := by ring
    simp only [t']; omega
  have ht'_ndvd : ¬ p ∣ t' := by
    intro h
    have hmod : t' % p = t := by simp only [t']; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have h0 := Nat.mod_eq_zero_of_dvd h
    omega
  exact ⟨v, t', hv1, by omega, by omega, ht'_lt, ht'_ndvd, hx_eq⟩

/-! ## Section 1: Base-`P` Two-Subfield CRT Reduction -/

/-- Exact 4-family structural classification of CRT solutions for `n = 6r`, `P = p^r`. -/
inductive BasePCase (P : ℕ) : ℕ → Prop
  | planarDO_14 : BasePCase P (1 + P ^ 4)
  | planarDO_13 : BasePCase P (P + P ^ 3)
  | family1 : BasePCase P (pack6 P 0 0 (P - 1) 0 1 1)
  | family2 (t : ℕ) (ht2 : 2 ≤ t) (htP : t ≤ P - 1) :
      BasePCase P (pack6 P 0 t t 0 (P + 1 - t) (P - 1 - t))
  | family3 (t : ℕ) (ht1 : 1 ≤ t) (htP : t ≤ P - 2) :
      BasePCase P (pack6 P t 0 (P - 1 - t) (P - t) 0 (t + 1))
  | family4 (d0 d1 d2 : ℕ) (hd0_1 : 1 ≤ d0) (hd0_P : d0 < P)
      (hd1_1 : 1 ≤ d1) (hd1_P : d1 < P) (hd2_P : d2 < P)
      (heps : d2 + d0 = d1 ∨ d2 + d0 + 2 = d1) :
      BasePCase P (pack6 P d0 d1 d2 (P - d0) (P - d1) (P - 1 - d2))

set_option maxHeartbeats 800000 in
/-- **Base-`P` Two-Subfield CRT Reduction (`crt_reduction_3_mul_pow2`):**
For ANY `P ≥ 5` and `1 ≤ d ≤ P^6 - 1` satisfying `d ≡ 1 + P [MOD P^3 - 1]` and
`(d ≡ 2 [MOD P^2 - 1] ∨ d ≡ 2 * P [MOD P^2 - 1])`, either `BasePCase P d` holds,
OR `BasePCase P d'` holds for the `P^3`-shifted exponent `d'` with
`d' ≡ P^3 * d [MOD P^6 - 1]`. -/
theorem crt_reduction_3_mul_pow2 {P d : ℕ} (hP : 5 ≤ P)
    (hd1 : 1 ≤ d) (hd2 : d ≤ P ^ 6 - 1)
    (hmod3 : d ≡ 1 + P [MOD P ^ 3 - 1])
    (hmod2 : d ≡ 2 [MOD P ^ 2 - 1] ∨ d ≡ 2 * P [MOD P ^ 2 - 1]) :
    BasePCase P d ∨
      ∃ d' : ℕ, 1 ≤ d' ∧ d' ≤ P ^ 6 - 1 ∧ d' ≡ P ^ 3 * d [MOD P ^ 6 - 1] ∧ BasePCase P d' := by
  have hP2_eq : P ^ 2 = P * P := sq P
  have hP3_eq : P ^ 3 = P * P ^ 2 := by ring
  have hP2_pos : 25 ≤ P ^ 2 := by rw [hP2_eq]; exact Nat.mul_le_mul hP hP
  have hP3_pos : 125 ≤ P ^ 3 := by rw [hP3_eq]; exact Nat.mul_le_mul hP hP2_pos
  have hP6_pos : 2 ≤ P ^ 6 :=
    le_trans (by omega : 2 ≤ P) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ P) (by omega : 1 ≤ 6))
  have h5P_le_P2 : 5 * P ≤ P ^ 2 := by rw [hP2_eq]; exact Nat.mul_le_mul_right P hP
  have h25P_le_P3 : 25 * P ≤ P ^ 3 := by
    have : P ^ 3 = P ^ 2 * P := by ring
    rw [this]; exact Nat.mul_le_mul_right P hP2_pos
  have h1P_lt_P3 : 1 + P < P ^ 3 - 1 := by omega
  have h2P_lt_P2 : 2 * P < P ^ 2 - 1 := by omega
  have h2_lt_P2 : 2 < P ^ 2 - 1 := by omega
  have hP2_one : 1 ≤ P ^ 2 := by omega
  have hP2_fac : ((P ^ 2 - 1 : ℕ) : ℤ) = ((P : ℤ) - 1) * ((P : ℤ) + 1) := by zify [hP2_one]; ring
  have hd_lt : d < P ^ 6 - 1 := by
    by_contra hge
    have htop : d = P ^ 6 - 1 := by omega
    subst htop
    have hdvd : P ^ 3 - 1 ∣ P ^ 6 - 1 := by
      have : P ^ 6 = (P ^ 3) ^ 2 := by ring
      rw [this]; simpa using Nat.sub_dvd_pow_sub_pow (P ^ 3) 1 2
    have h0 : (P ^ 6 - 1) % (P ^ 3 - 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.ModEq, h0, Nat.mod_eq_of_lt h1P_lt_P3] at hmod3
    omega
  set b0 := d % P
  set b1 := (d / P) % P
  set b2 := (d / P ^ 2) % P
  set b3 := (d / P ^ 3) % P
  set b4 := (d / P ^ 4) % P
  set b5 := (d / P ^ 5) % P
  have hb0 : b0 < P := Nat.mod_lt _ (by omega)
  have hb1 : b1 < P := Nat.mod_lt _ (by omega)
  have hb2 : b2 < P := Nat.mod_lt _ (by omega)
  have hb3 : b3 < P := Nat.mod_lt _ (by omega)
  have hb4 : b4 < P := Nat.mod_lt _ (by omega)
  have hb5 : b5 < P := Nat.mod_lt _ (by omega)
  have hd_pack : d = pack6 P b0 b1 b2 b3 b4 b5 := by
    have h5_lt : d / P ^ 5 < P := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) 5)]
      have : P * P ^ 5 = P ^ 6 := by ring
      omega
    have hb5_eq : b5 = d / P ^ 5 := Nat.mod_eq_of_lt h5_lt
    have h0 : d = b0 + P * (d / P) := (Nat.mod_add_div d P).symm
    have h1 : d / P = b1 + P * (d / P ^ 2) := by
      rw [← show d / P / P = d / P ^ 2 by rw [Nat.div_div_eq_div_mul, sq]]
      exact (Nat.mod_add_div (d / P) P).symm
    have h2 : d / P ^ 2 = b2 + P * (d / P ^ 3) := by
      rw [← show d / P ^ 2 / P = d / P ^ 3 by rw [Nat.div_div_eq_div_mul, ← pow_succ]]
      exact (Nat.mod_add_div (d / P ^ 2) P).symm
    have h3 : d / P ^ 3 = b3 + P * (d / P ^ 4) := by
      rw [← show d / P ^ 3 / P = d / P ^ 4 by rw [Nat.div_div_eq_div_mul, ← pow_succ]]
      exact (Nat.mod_add_div (d / P ^ 3) P).symm
    have h4 : d / P ^ 4 = b4 + P * b5 := by
      rw [hb5_eq, ← show d / P ^ 4 / P = d / P ^ 5 by rw [Nat.div_div_eq_div_mul, ← pow_succ]]
      exact (Nat.mod_add_div (d / P ^ 4) P).symm
    rw [h0, h1, h2, h3, h4]; simp only [pack6]; ring
  set d' := pack6 P b3 b4 b5 b0 b1 b2
  have hd'_shift : d' ≡ P ^ 3 * d [MOD P ^ 6 - 1] := by
    have hdiff : P ^ 3 * d = d' + (b3 + b4 * P + b5 * P ^ 2) * (P ^ 6 - 1) := by
      have h1 : 1 ≤ P ^ 6 := Nat.one_le_pow 6 P (by omega)
      zify [h1]; rw [hd_pack]; simp only [d', pack6]; push_cast; ring
    rw [hdiff]
    exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).add_left d').symm
  have hd'_pos : 1 ≤ d' := by
    by_contra h0
    have h0' : b3 + b4 * P + b5 * P ^ 2 + b0 * P ^ 3 + b1 * P ^ 4 + b2 * P ^ 5 = 0 := by
      simp only [d', pack6] at h0; omega
    have hb3_0 : b3 = 0 := by omega
    have hb4_0 : b4 = 0 := (mul_eq_zero.mp (by omega : b4 * P = 0)).resolve_right (by omega)
    have hb5_0 : b5 = 0 := (mul_eq_zero.mp (by omega : b5 * P ^ 2 = 0)).resolve_right (by positivity)
    have hb0_0 : b0 = 0 := (mul_eq_zero.mp (by omega : b0 * P ^ 3 = 0)).resolve_right (by positivity)
    have hb1_0 : b1 = 0 := (mul_eq_zero.mp (by omega : b1 * P ^ 4 = 0)).resolve_right (by positivity)
    have hb2_0 : b2 = 0 := (mul_eq_zero.mp (by omega : b2 * P ^ 5 = 0)).resolve_right (by positivity)
    rw [hd_pack] at hd1
    simp only [pack6, hb0_0, hb1_0, hb2_0, hb3_0, hb4_0, hb5_0] at hd1; omega
  have hd'_le : d' ≤ P ^ 6 - 1 := pack6_le (by omega) hb3 hb4 hb5 hb0 hb1 hb2
  set S0 := b0 + b3
  set S1 := b1 + b4
  set S2 := b2 + b5
  set S := S0 + S1 * P + S2 * P ^ 2
  have hS_mod3 : S ≡ 1 + P [MOD P ^ 3 - 1] := by
    have hdS : d ≡ S [MOD P ^ 3 - 1] := by
      have hdiff : d = S + (b3 + b4 * P + b5 * P ^ 2) * (P ^ 3 - 1) := by
        zify [(by omega : 1 ≤ P ^ 3)]; rw [hd_pack]; simp only [S, S0, S1, S2, pack6]; push_cast; ring
      rw [hdiff]
      simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).add_left S
    exact hdS.symm.trans hmod3
  have hS_lt : S < 2 * (P ^ 3 - 1) := by
    by_contra hge
    have hS0_le : S0 ≤ 2 * (P - 1) := by omega
    have hS1_le : S1 ≤ 2 * (P - 1) := by omega
    have hS2_le : S2 ≤ 2 * (P - 1) := by omega
    have h1 : 2 * (P - 1) + 2 * (P - 1) * P + 2 * (P - 1) * P ^ 2 = 2 * (P ^ 3 - 1) := by
      zify [(by omega : 1 ≤ P ^ 3), (by omega : 1 ≤ P)]; ring
    have hm1 : S1 * P ≤ 2 * (P - 1) * P := Nat.mul_le_mul_right P hS1_le
    have hm2 : S2 * P ^ 2 ≤ 2 * (P - 1) * P ^ 2 := Nat.mul_le_mul_right (P ^ 2) hS2_le
    have hmax : S ≤ 2 * (P ^ 3 - 1) := by simp only [S]; omega
    have hEq : S = 2 * (P ^ 3 - 1) := by omega
    have hS0_eq : S0 = 2 * (P - 1) := by simp only [S] at hEq; omega
    have hS1_eq : S1 = 2 * (P - 1) :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < P) (by simp only [S] at hEq; omega)
    have hS2_eq : S2 = 2 * (P - 1) :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < P ^ 2) (by simp only [S] at hEq; omega)
    have hall : b0 = P - 1 ∧ b1 = P - 1 ∧ b2 = P - 1 ∧ b3 = P - 1 ∧ b4 = P - 1 ∧ b5 = P - 1 := by omega
    have htop : d = P ^ 6 - 1 := by
      rw [hd_pack, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2.1, hall.2.2.2.2.2]
      have h1' : 1 ≤ P ^ 6 := Nat.one_le_pow 6 P (by omega)
      simp only [pack6]; zify [h1', (by omega : 1 ≤ P)]; ring
    omega
  have hS_cases : S = 1 + P ∨ S = P ^ 3 + P := by
    have hdiv := (Nat.mod_add_div S (P ^ 3 - 1)).symm
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1P_lt_P3] at hS_mod3
    rw [hS_mod3] at hdiv
    have hq_lt2 : S / (P ^ 3 - 1) < 2 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
    have hq01 : S / (P ^ 3 - 1) = 0 ∨ S / (P ^ 3 - 1) = 1 := by
      generalize hq : S / (P ^ 3 - 1) = q at hq_lt2 ⊢; omega
    rcases hq01 with hq0 | hq1
    · left; rw [hq0, mul_zero, add_zero] at hdiv; exact hdiv
    · right; rw [hq1, mul_one] at hdiv; omega
  set X := b0 + b2 + b4
  set Y := b1 + b3 + b5
  have hXY_mod : X + Y * P ≡ 2 [MOD P ^ 2 - 1] ∨ X + Y * P ≡ 2 * P [MOD P ^ 2 - 1] := by
    have hdXY : d ≡ X + Y * P [MOD P ^ 2 - 1] := by
      have hdiff : d = (X + Y * P) + (b2 + b3 * P + b4 * (P ^ 2 + 1) + b5 * (P ^ 3 + P)) * (P ^ 2 - 1) := by
        zify [hP2_one]; rw [hd_pack]; simp only [X, Y, pack6]; push_cast; ring
      rw [hdiff]
      simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).add_left (X + Y * P)
    rcases hmod2 with h | h
    · exact Or.inl (hdXY.symm.trans h)
    · exact Or.inr (hdXY.symm.trans h)
  have hXY_zmod : ((X : ℤ) + (Y : ℤ) * (P : ℤ) ≡ 2 [ZMOD ((P ^ 2 - 1 : ℕ) : ℤ)]) ∨
      ((X : ℤ) + (Y : ℤ) * (P : ℤ) ≡ 2 * (P : ℤ) [ZMOD ((P ^ 2 - 1 : ℕ) : ℤ)]) := by
    rcases hXY_mod with h | h
    · left; exact_mod_cast Int.natCast_modEq_iff.mpr h
    · right; exact_mod_cast Int.natCast_modEq_iff.mpr h
  rcases hS_cases with hS_lo | hS_hi
  · have hS2_0 : S2 = 0 := by
      by_contra h
      have := Nat.mul_le_mul_right (P ^ 2) (Nat.pos_of_ne_zero h)
      simp only [S] at hS_lo; omega
    have hb2_0 : b2 = 0 := by omega
    have hb5_0 : b5 = 0 := by omega
    have hS01 : S0 + S1 * P = 1 + P := by simp only [S] at hS_lo; rw [hS2_0] at hS_lo; linarith
    by_cases hS1_0 : S1 = 0
    · exfalso
      have hb1_0 : b1 = 0 := by omega
      have hb4_0 : b4 = 0 := by omega
      have hS0_eq : b0 + b3 = P + 1 := by rw [hS1_0, zero_mul, add_zero] at hS01; omega
      have hXY_lt : X + Y * P < P ^ 2 - 1 := by
        simp only [X, Y, hb1_0, hb2_0, hb4_0, hb5_0, add_zero, zero_add]
        by_cases hb3_top : b3 = P - 1
        · have hb0_2 : b0 = 2 := by omega
          have h1 : (P - 1) * P + P = P ^ 2 := by zify [(by omega : 1 ≤ P)]; ring
          rw [hb3_top, hb0_2]; omega
        · have hle : b3 * P ≤ (P - 2) * P := Nat.mul_le_mul_right P (by omega)
          have h1 : (P - 2) * P + 2 * P = P ^ 2 := by zify [(by omega : 2 ≤ P)]; ring
          omega
      rcases hXY_mod with h2 | h2P
      · rw [Nat.ModEq, Nat.mod_eq_of_lt hXY_lt, Nat.mod_eq_of_lt h2_lt_P2] at h2
        simp only [X, Y, hb1_0, hb2_0, hb4_0, hb5_0, add_zero, zero_add] at h2
        have hb3_pos : 1 ≤ b3 := by omega
        have := Nat.mul_le_mul_right P hb3_pos; omega
      · rw [Nat.ModEq, Nat.mod_eq_of_lt hXY_lt, Nat.mod_eq_of_lt h2P_lt_P2] at h2P
        simp only [X, Y, hb1_0, hb2_0, hb4_0, hb5_0, add_zero, zero_add] at h2P
        by_cases hb3_le1 : b3 ≤ 1
        · have := Nat.mul_le_mul_right P hb3_le1; omega
        · by_cases hb3_eq2 : b3 = 2
          · rw [hb3_eq2] at h2P hS0_eq; omega
          · have := Nat.mul_le_mul_right P (by omega : 3 ≤ b3); omega
    · have hS1_1 : S1 = 1 := by
        have : S1 < 2 := by
          by_contra h; have := Nat.mul_le_mul_right P (Nat.le_of_not_lt h); omega
        omega
      have hS0_1 : S0 = 1 := by rw [hS1_1] at hS01; omega
      have hXY_lt : X + Y * P < P ^ 2 - 1 := by
        simp only [X, Y, hb2_0, hb5_0]
        have := Nat.mul_le_mul_right P (by omega : b1 + b3 + 0 ≤ 2); omega
      have hc4 : (b0 = 1 ∧ b3 = 0 ∧ b1 = 1 ∧ b4 = 0) ∨ (b0 = 0 ∧ b3 = 1 ∧ b1 = 0 ∧ b4 = 1) ∨
          (b0 = 1 ∧ b3 = 0 ∧ b1 = 0 ∧ b4 = 1) ∨ (b0 = 0 ∧ b3 = 1 ∧ b1 = 1 ∧ b4 = 0) := by omega
      rcases hc4 with ⟨h0, h3, h1, h4⟩ | ⟨h0, h3, h1, h4⟩ | ⟨h0, h3, h1, h4⟩ | ⟨h0, h3, h1, h4⟩
      · exfalso
        rcases hXY_mod with hm | hm
        · rw [Nat.ModEq, Nat.mod_eq_of_lt hXY_lt, Nat.mod_eq_of_lt h2_lt_P2] at hm
          simp only [X, Y, h0, h1, h3, h4, hb2_0, hb5_0] at hm; omega
        · rw [Nat.ModEq, Nat.mod_eq_of_lt hXY_lt, Nat.mod_eq_of_lt h2P_lt_P2] at hm
          simp only [X, Y, h0, h1, h3, h4, hb2_0, hb5_0] at hm; omega
      · exfalso
        rcases hXY_mod with hm | hm
        · rw [Nat.ModEq, Nat.mod_eq_of_lt hXY_lt, Nat.mod_eq_of_lt h2_lt_P2] at hm
          simp only [X, Y, h0, h1, h3, h4, hb2_0, hb5_0] at hm; omega
        · rw [Nat.ModEq, Nat.mod_eq_of_lt hXY_lt, Nat.mod_eq_of_lt h2P_lt_P2] at hm
          simp only [X, Y, h0, h1, h3, h4, hb2_0, hb5_0] at hm; omega
      · left
        rw [show d = 1 + P ^ 4 by rw [hd_pack, h0, h1, hb2_0, h3, h4, hb5_0]; simp only [pack6]; ring]
        exact BasePCase.planarDO_14
      · left
        rw [show d = P + P ^ 3 by rw [hd_pack, h0, h1, hb2_0, h3, h4, hb5_0]; simp only [pack6]; ring]
        exact BasePCase.planarDO_13
  · have hS0_0P : S0 = 0 ∨ S0 = P := by
      have hdvd : P ∣ S0 := by
        have hle : S1 + S2 * P ≤ P ^ 2 + 1 := by
          have hmul : P * (S1 + S2 * P) ≤ P * (P ^ 2 + 1) := by simp only [S] at hS_hi; linarith
          exact Nat.le_of_mul_le_mul_left hmul (by omega)
        refine ⟨P ^ 2 + 1 - S1 - S2 * P, ?_⟩
        have hSz : (S0 : ℤ) + (S1 : ℤ) * (P : ℤ) + (S2 : ℤ) * (P : ℤ) ^ 2 = (P : ℤ) ^ 3 + (P : ℤ) := by
          simp only [S] at hS_hi; exact_mod_cast hS_hi
        zify [(by omega : S1 ≤ P ^ 2 + 1), (by omega : S2 * P ≤ P ^ 2 + 1 - S1)]
        linarith
      rcases hdvd with ⟨k, hk⟩
      have hk_lt : k < 2 := by
        by_contra h; have := Nat.mul_le_mul_left P (Nat.le_of_not_lt h); omega
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> omega
    rcases hS0_0P with hS0_0 | hS0_P
    · have hb0_0 : b0 = 0 := by omega
      have hb3_0 : b3 = 0 := by omega
      have hS12 : S1 + S2 * P = 1 + P ^ 2 := by
        have : P * (S1 + S2 * P) = P * (1 + P ^ 2) := by simp only [S] at hS_hi; rw [hS0_0] at hS_hi; linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have hS1_cases : (S1 = 1 ∧ S2 = P) ∨ (S1 = P + 1 ∧ S2 = P - 1) := by
        have hmod : S1 % P = 1 := by
          have h1 : (S1 + S2 * P) % P = (1 + P * P) % P := by rw [← sq]; exact congrArg (· % P) hS12
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < P)] at h1
          exact h1
        have hdiv := (Nat.mod_add_div S1 P).symm
        rw [hmod] at hdiv
        have hq_lt : S1 / P < 2 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
        have hq : S1 / P = 0 ∨ S1 / P = 1 := by
          generalize hq_eq : S1 / P = q at hq_lt ⊢; omega
        rcases hq with hq0 | hq1
        · left
          have hS1_1 : S1 = 1 := by rw [hq0] at hdiv; omega
          have hS2_eq : S2 * P = P * P := by rw [hS1_1, hP2_eq] at hS12; omega
          exact ⟨hS1_1, Nat.eq_of_mul_eq_mul_right (by omega) hS2_eq⟩
        · right
          have hS1_P1 : S1 = P + 1 := by rw [hq1] at hdiv; omega
          have hPm1 : (P - 1) * P + P = P ^ 2 := by zify [(by omega : 1 ≤ P)]; ring
          have hS2_eq : S2 * P = (P - 1) * P := by rw [hS1_P1] at hS12; omega
          exact ⟨hS1_P1, Nat.eq_of_mul_eq_mul_right (by omega) hS2_eq⟩
      rcases hS1_cases with ⟨hS1_1, hS2_P⟩ | ⟨hS1_P1, hS2_Pm1⟩
      · have hb14 : (b1 = 0 ∧ b4 = 1) ∨ (b1 = 1 ∧ b4 = 0) := by omega
        rcases hb14 with ⟨hb1_0, hb4_1⟩ | ⟨hb1_1, hb4_0⟩
        · left
          have hXY_eq : X + Y * P = (b2 + 1) + b5 * P := by simp only [X, Y, hb0_0, hb3_0, hb1_0, hb4_1]; ring
          have hXY_le : X + Y * P ≤ P ^ 2 := by
            rw [hXY_eq]
            have hm := Nat.mul_le_mul_right P (by omega : b5 ≤ P - 1)
            have h1 : (P - 1) * P + P = P ^ 2 := by zify [(by omega : 1 ≤ P)]; ring
            omega
          have hmodP2 : P ^ 2 % (P ^ 2 - 1) = 1 := by
            conv_lhs => arg 1; rw [show P ^ 2 = 1 + (P ^ 2 - 1) by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < P ^ 2 - 1)]
          rcases hXY_mod with h2 | h2P
          · exfalso
            have hgt : 2 < X + Y * P := by
              rw [hXY_eq]; have := Nat.mul_le_mul_right P (by omega : 1 ≤ b5); omega
            have hne : (X + Y * P) % (P ^ 2 - 1) ≠ 2 := by
              by_cases htop : X + Y * P = P ^ 2
              · rw [htop, hmodP2]; omega
              · by_cases htop1 : X + Y * P = P ^ 2 - 1
                · rw [htop1, Nat.mod_self]; omega
                · rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [Nat.ModEq, Nat.mod_eq_of_lt h2_lt_P2] at h2
            exact hne h2
          · have hb2_eq : b2 = P - 1 ∧ b5 = 1 := by
              have hlt : X + Y * P < P ^ 2 - 1 ∨ X + Y * P = P ^ 2 - 1 ∨ X + Y * P = P ^ 2 := by omega
              rcases hlt with h1 | h1 | h1
              · rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2P_lt_P2] at h2P
                rw [hXY_eq] at h2P
                have hb5_1 : b5 = 1 := by
                  have hge : 1 ≤ b5 := by omega
                  have hlt2 : b5 < 2 := by
                    by_contra h; have := Nat.mul_le_mul_right P (Nat.le_of_not_lt h); omega
                  omega
                rw [hb5_1] at h2P; omega
              · rw [Nat.ModEq, h1, Nat.mod_self, Nat.mod_eq_of_lt h2P_lt_P2] at h2P; omega
              · rw [Nat.ModEq, h1, hmodP2, Nat.mod_eq_of_lt h2P_lt_P2] at h2P; omega
            rw [show d = pack6 P 0 0 (P - 1) 0 1 1 by rw [hd_pack, hb0_0, hb1_0, hb2_eq.1, hb3_0, hb4_1, hb2_eq.2]]
            exact BasePCase.family1
        · right
          refine ⟨d', hd'_pos, hd'_le, hd'_shift, ?_⟩
          have hXY_eq : X + Y * P = b2 + (b5 + 1) * P := by simp only [X, Y, hb0_0, hb3_0, hb1_1, hb4_0]; ring
          have hb5_eq : b5 = P - 1 ∧ b2 = 1 := by
            have hle : b2 + (b5 + 1) * P ≤ P ^ 2 + P - 1 := by
              have hm := Nat.mul_le_mul_right P (by omega : b5 + 1 ≤ P)
              rw [← hP2_eq] at hm; omega
            rcases hXY_mod with h2 | h2P
            · have hgt2 : 2 < X + Y * P := by
                rw [hXY_eq]; have := Nat.mul_le_mul_right P (by omega : 2 ≤ b5 + 1); omega
              by_cases hlt : X + Y * P < P ^ 2 - 1
              · rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt h2_lt_P2] at h2; omega
              · have hsub : X + Y * P - (P ^ 2 - 1) < P ^ 2 - 1 := by omega
                have hmod_sub : (X + Y * P) % (P ^ 2 - 1) = X + Y * P - (P ^ 2 - 1) := by
                  conv_lhs => rw [show X + Y * P = (X + Y * P - (P ^ 2 - 1)) + (P ^ 2 - 1) by omega]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
                rw [Nat.ModEq, hmod_sub, Nat.mod_eq_of_lt h2_lt_P2] at h2
                rw [hXY_eq] at h2
                have hb5_top : b5 = P - 1 := by
                  by_contra hne
                  have hm := Nat.mul_le_mul_right P (by omega : b5 + 1 ≤ P - 1)
                  have h1 : (P - 1) * P + P = P ^ 2 := by zify [(by omega : 1 ≤ P)]; ring
                  omega
                rw [hb5_top] at h2; omega
            · exfalso
              have hdiv : ((P ^ 2 - 1 : ℕ) : ℤ) ∣ ((b5 : ℤ) * ((P : ℤ) - 1)) := by
                have h1 : ((X + Y * P : ℕ) : ℤ) ≡ (2 * P : ℤ) [ZMOD ((P ^ 2 - 1 : ℕ) : ℤ)] := by
                  exact_mod_cast Int.natCast_modEq_iff.mpr h2P
                rw [Int.modEq_iff_dvd] at h1; rcases h1 with ⟨q, hq⟩
                refine ⟨-q, ?_⟩
                have hb25z : (b2 : ℤ) + (b5 : ℤ) = (P : ℤ) := by exact_mod_cast hS2_P
                have hXYz : ((X + Y * P : ℕ) : ℤ) = (b2 : ℤ) + ((b5 : ℤ) + 1) * (P : ℤ) := by rw [hXY_eq]; push_cast; ring
                rw [hXYz] at hq
                linear_combination -hq - hb25z
              rw [hP2_fac] at hdiv
              have hdvd_b5 : ((P : ℤ) + 1) ∣ (b5 : ℤ) := by
                rcases hdiv with ⟨q, hq⟩
                exact ⟨q, mul_left_cancel₀ (show ((P : ℤ) - 1) ≠ 0 by omega) (by linear_combination hq)⟩
              have hb5_nat : P + 1 ∣ b5 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_b5)
              exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hb5_nat
          rw [show d' = pack6 P 0 0 (P - 1) 0 1 1 by simp only [d']; rw [hb3_0, hb4_0, hb5_eq.1, hb0_0, hb1_1, hb5_eq.2]]
          exact BasePCase.family1
      · have hXY_sum : X + Y = 2 * P := by simp only [X, Y, hb0_0, hb3_0]; omega
        have hX_bounds : 2 ≤ X ∧ X ≤ 2 * P - 2 := by simp only [X, hb0_0]; omega
        have hY_bounds : 2 ≤ Y ∧ Y ≤ 2 * P - 2 := by simp only [Y, hb3_0]; omega
        rcases hXY_zmod with h2 | h2P
        · left
          have hdvd_X : ((P : ℤ) + 1) ∣ (X : ℤ) := by
            rw [Int.modEq_iff_dvd] at h2; rcases h2 with ⟨q, hq⟩
            have hsumz : (X : ℤ) + (Y : ℤ) = 2 * (P : ℤ) := by exact_mod_cast hXY_sum
            rw [hP2_fac] at hq
            exact ⟨q + 2, mul_left_cancel₀ (show ((P : ℤ) - 1) ≠ 0 by omega) (by linear_combination hq + (P : ℤ) * hsumz)⟩
          have hX_dvd : P + 1 ∣ X := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_X)
          rcases hX_dvd with ⟨k, hk⟩
          have hk1 : k = 1 := by
            by_cases hk0 : k = 0
            · subst hk0; omega
            · have hk2 : k < 2 := by
                by_contra h; have := Nat.mul_le_mul_left (P + 1) (Nat.le_of_not_lt h); omega
              omega
          have hX_eq : X = P + 1 := by rw [hk, hk1, mul_one]
          have hb2_eq : b2 = b1 := by simp only [X, hb0_0] at hX_eq; omega
          have hb4_eq : b4 = P + 1 - b1 := by omega
          have hb5_eq : b5 = P - 1 - b1 := by omega
          rw [show d = pack6 P 0 b1 b1 0 (P + 1 - b1) (P - 1 - b1) by rw [hd_pack, hb0_0, hb2_eq, hb3_0, hb4_eq, hb5_eq]]
          exact BasePCase.family2 b1 (by omega) (by omega)
        · right
          refine ⟨d', hd'_pos, hd'_le, hd'_shift, ?_⟩
          have hdvd_Y : ((P : ℤ) + 1) ∣ (Y : ℤ) := by
            rw [Int.modEq_iff_dvd] at h2P; rcases h2P with ⟨q, hq⟩
            have hsumz : (X : ℤ) + (Y : ℤ) = 2 * (P : ℤ) := by exact_mod_cast hXY_sum
            rw [hP2_fac] at hq
            exact ⟨-q, mul_left_cancel₀ (show ((P : ℤ) - 1) ≠ 0 by omega) (by linear_combination -hq - hsumz)⟩
          have hY_dvd : P + 1 ∣ Y := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_Y)
          rcases hY_dvd with ⟨k, hk⟩
          have hk1 : k = 1 := by
            by_cases hk0 : k = 0
            · subst hk0; omega
            · have hk2 : k < 2 := by
                by_contra h; have := Nat.mul_le_mul_left (P + 1) (Nat.le_of_not_lt h); omega
              omega
          have hY_eq : Y = P + 1 := by rw [hk, hk1, mul_one]
          have hb5_eq : b5 = b4 := by simp only [Y, hb3_0] at hY_eq; omega
          have hb1_eq : b1 = P + 1 - b4 := by omega
          have hb2_eq : b2 = P - 1 - b4 := by omega
          rw [show d' = pack6 P 0 b4 b4 0 (P + 1 - b4) (P - 1 - b4) by simp only [d']; rw [hb3_0, hb5_eq, hb0_0, hb1_eq, hb2_eq]]
          exact BasePCase.family2 b4 (by omega) (by omega)
    · have hS12 : S1 + S2 * P = P ^ 2 := by
        have : P * (S1 + S2 * P) = P * P ^ 2 := by simp only [S] at hS_hi; rw [hS0_P] at hS_hi; linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have hS1_cases : (S1 = 0 ∧ S2 = P) ∨ (S1 = P ∧ S2 = P - 1) := by
        have hS2_le : S2 ≤ P := Nat.le_of_mul_le_mul_right (by rw [← hP2_eq]; omega : S2 * P ≤ P * P) (by omega)
        have hdvd : P ∣ S1 := ⟨P - S2, by
          have hz : (S1 : ℤ) + (S2 : ℤ) * (P : ℤ) = (P : ℤ) ^ 2 := by exact_mod_cast hS12
          zify [hS2_le]; linarith⟩
        rcases hdvd with ⟨k, hk⟩
        have hk_lt : k < 2 := by
          by_contra h; have := Nat.mul_le_mul_left P (Nat.le_of_not_lt h); omega
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl
        · left
          have hS1_0 : S1 = 0 := by omega
          have hS2_eq : S2 * P = P * P := by rw [hS1_0, hP2_eq] at hS12; omega
          exact ⟨hS1_0, Nat.eq_of_mul_eq_mul_right (by omega) hS2_eq⟩
        · right
          have hS1_P : S1 = P := by omega
          have hPm1 : (P - 1) * P + P = P ^ 2 := by zify [(by omega : 1 ≤ P)]; ring
          have hS2_eq : S2 * P = (P - 1) * P := by rw [hS1_P] at hS12; omega
          exact ⟨hS1_P, Nat.eq_of_mul_eq_mul_right (by omega) hS2_eq⟩
      rcases hS1_cases with ⟨hS1_0, hS2_P⟩ | ⟨hS1_P, hS2_Pm1⟩
      · have hb1_0 : b1 = 0 := by omega
        have hb4_0 : b4 = 0 := by omega
        have hXY_sum : X + Y = 2 * P := by simp only [X, Y, hb1_0, hb4_0]; omega
        have hX_bounds : 2 ≤ X ∧ X ≤ 2 * P - 2 := by simp only [X, hb4_0]; omega
        have hY_bounds : 2 ≤ Y ∧ Y ≤ 2 * P - 2 := by simp only [Y, hb1_0]; omega
        rcases hXY_zmod with h2 | h2P
        · right
          refine ⟨d', hd'_pos, hd'_le, hd'_shift, ?_⟩
          have hdvd_X : ((P : ℤ) + 1) ∣ (X : ℤ) := by
            rw [Int.modEq_iff_dvd] at h2; rcases h2 with ⟨q, hq⟩
            have hsumz : (X : ℤ) + (Y : ℤ) = 2 * (P : ℤ) := by exact_mod_cast hXY_sum
            rw [hP2_fac] at hq
            exact ⟨q + 2, mul_left_cancel₀ (show ((P : ℤ) - 1) ≠ 0 by omega) (by linear_combination hq + (P : ℤ) * hsumz)⟩
          have hX_dvd : P + 1 ∣ X := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_X)
          rcases hX_dvd with ⟨k, hk⟩
          have hk1 : k = 1 := by
            by_cases hk0 : k = 0
            · subst hk0; omega
            · have hk2 : k < 2 := by
                by_contra h; have := Nat.mul_le_mul_left (P + 1) (Nat.le_of_not_lt h); omega
              omega
          have hY_eq : Y = P - 1 := by rw [hk1, mul_one] at hk; omega
          have hb5_eq : b5 = P - 1 - b3 := by simp only [Y, hb1_0] at hY_eq; omega
          have hb0_eq : b0 = P - b3 := by omega
          have hb2_eq : b2 = b3 + 1 := by omega
          rw [show d' = pack6 P b3 0 (P - 1 - b3) (P - b3) 0 (b3 + 1) by
            simp only [d']; rw [hb4_0, hb5_eq, hb0_eq, hb1_0, hb2_eq]]
          exact BasePCase.family3 b3 (by omega) (by omega)
        · left
          have hdvd_Y : ((P : ℤ) + 1) ∣ (Y : ℤ) := by
            rw [Int.modEq_iff_dvd] at h2P; rcases h2P with ⟨q, hq⟩
            have hsumz : (X : ℤ) + (Y : ℤ) = 2 * (P : ℤ) := by exact_mod_cast hXY_sum
            rw [hP2_fac] at hq
            exact ⟨-q, mul_left_cancel₀ (show ((P : ℤ) - 1) ≠ 0 by omega) (by linear_combination -hq - hsumz)⟩
          have hY_dvd : P + 1 ∣ Y := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_Y)
          rcases hY_dvd with ⟨k, hk⟩
          have hk1 : k = 1 := by
            by_cases hk0 : k = 0
            · subst hk0; omega
            · have hk2 : k < 2 := by
                by_contra h; have := Nat.mul_le_mul_left (P + 1) (Nat.le_of_not_lt h); omega
              omega
          have hX_eq : X = P - 1 := by rw [hk1, mul_one] at hk; omega
          have hb2_eq : b2 = P - 1 - b0 := by simp only [X, hb4_0] at hX_eq; omega
          have hb3_eq : b3 = P - b0 := by omega
          have hb5_eq : b5 = b0 + 1 := by omega
          rw [show d = pack6 P b0 0 (P - 1 - b0) (P - b0) 0 (b0 + 1) by
            rw [hd_pack, hb1_0, hb2_eq, hb3_eq, hb4_0, hb5_eq]]
          exact BasePCase.family3 b0 (by omega) (by omega)
      · have hXY_sum : X + Y = 3 * P - 1 := by simp only [X, Y]; omega
        have hX_bounds : 2 ≤ X ∧ X ≤ 3 * P - 3 := by simp only [X]; omega
        have hY_bounds : 2 ≤ Y ∧ Y ≤ 3 * P - 3 := by simp only [Y]; omega
        have hb3_eq : b3 = P - b0 := by omega
        have hb4_eq : b4 = P - b1 := by omega
        have hb5_eq : b5 = P - 1 - b2 := by omega
        rcases hXY_zmod with h2 | h2P
        · have hdvd_X1 : ((P : ℤ) + 1) ∣ ((X : ℤ) + 1) := by
            rw [Int.modEq_iff_dvd] at h2; rcases h2 with ⟨q, hq⟩
            have hsumz : (X : ℤ) + (Y : ℤ) = 3 * (P : ℤ) - 1 := by
              zify [(by omega : 1 ≤ 3 * P)] at hXY_sum; exact hXY_sum
            rw [hP2_fac] at hq
            exact ⟨q + 3, mul_left_cancel₀ (show ((P : ℤ) - 1) ≠ 0 by omega) (by linear_combination hq + (P : ℤ) * hsumz)⟩
          have hX1_dvd : P + 1 ∣ X + 1 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_X1)
          rcases hX1_dvd with ⟨k, hk⟩
          have hk12 : k = 1 ∨ k = 2 := by
            by_cases hk0 : k = 0
            · subst hk0; omega
            · have hk3 : k < 3 := by
                by_contra h; have := Nat.mul_le_mul_left (P + 1) (Nat.le_of_not_lt h); omega
              omega
          rcases hk12 with rfl | rfl
          · left
            have hX_P : X = P := by omega
            have heps0 : b2 + b0 = b1 := by simp only [X] at hX_P; omega
            rw [hd_pack, hb3_eq, hb4_eq, hb5_eq]
            exact BasePCase.family4 b0 b1 b2 (by omega) hb0 (by omega) hb1 hb2 (Or.inl heps0)
          · right
            refine ⟨d', hd'_pos, hd'_le, hd'_shift, ?_⟩
            have hX_2P1 : X = 2 * P + 1 := by omega
            have heps2 : b5 + b3 + 2 = b4 := by simp only [X] at hX_2P1; omega
            have hd'_eq : d' = pack6 P b3 b4 b5 (P - b3) (P - b4) (P - 1 - b5) := by
              simp only [d']
              rw [show P - b3 = b0 by omega, show P - b4 = b1 by omega, show P - 1 - b5 = b2 by omega]
            rw [hd'_eq]
            exact BasePCase.family4 b3 b4 b5 (by omega) hb3 (by omega) hb4 hb5 (Or.inr heps2)
        · have hdvd_Y1 : ((P : ℤ) + 1) ∣ ((Y : ℤ) + 1) := by
            rw [Int.modEq_iff_dvd] at h2P; rcases h2P with ⟨q, hq⟩
            have hsumz : (X : ℤ) + (Y : ℤ) = 3 * (P : ℤ) - 1 := by
              zify [(by omega : 1 ≤ 3 * P)] at hXY_sum; exact hXY_sum
            rw [hP2_fac] at hq
            exact ⟨-q, mul_left_cancel₀ (show ((P : ℤ) - 1) ≠ 0 by omega) (by linear_combination -hq - hsumz)⟩
          have hY1_dvd : P + 1 ∣ Y + 1 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_Y1)
          rcases hY1_dvd with ⟨k, hk⟩
          have hk12 : k = 1 ∨ k = 2 := by
            by_cases hk0 : k = 0
            · subst hk0; omega
            · have hk3 : k < 3 := by
                by_contra h; have := Nat.mul_le_mul_left (P + 1) (Nat.le_of_not_lt h); omega
              omega
          rcases hk12 with rfl | rfl
          · right
            refine ⟨d', hd'_pos, hd'_le, hd'_shift, ?_⟩
            have hY_P : Y = P := by omega
            have heps0 : b5 + b3 = b4 := by simp only [Y] at hY_P; omega
            have hd'_eq : d' = pack6 P b3 b4 b5 (P - b3) (P - b4) (P - 1 - b5) := by
              simp only [d']
              rw [show P - b3 = b0 by omega, show P - b4 = b1 by omega, show P - 1 - b5 = b2 by omega]
            rw [hd'_eq]
            exact BasePCase.family4 b3 b4 b5 (by omega) hb3 (by omega) hb4 hb5 (Or.inl heps0)
          · left
            have hY_2P1 : Y = 2 * P + 1 := by omega
            have heps2 : b2 + b0 + 2 = b1 := by simp only [Y] at hY_2P1; omega
            rw [hd_pack, hb3_eq, hb4_eq, hb5_eq]
            exact BasePCase.family4 b0 b1 b2 (by omega) hb0 (by omega) hb1 hb2 (Or.inr heps2)

/-! ## Section 2: Complete All-`r` Proofs of Families 1, 2, and 3 (`p ≥ 5`) -/

/-- **Family 1 (`c = (0, 0, 1)`):** `d = (0, 0, P - 1, 0, 1, 1)_P` violates Stickelberger
for ALL `r ≥ 1` and ALL `p ≥ 5` via `e = 2 + P^4 + P^5` (`Δ = 3r(p - 1) + 4`). -/
theorem family1_violates {p r : ℕ} (hp : 5 ≤ p) (hr : 1 ≤ r) :
    ViolatesStickelberger p (6 * r) (pack6 (p ^ r) 0 0 (p ^ r - 1) 0 1 1) := by
  set P := p ^ r
  have hP : 5 ≤ P := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hr)
  set d := pack6 P 0 0 (P - 1) 0 1 1
  set e := pack6 P 2 0 0 0 1 1
  have hdig_e : digitSum p e = 4 := by
    simp only [e, pack6]
    rw [digitSum_blocks6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        digitSum_lt (p := p) (by omega) (by omega : 2 < p), digitSum_zero, digitSum_one (p := p) (by omega)]
  have hd_pos : 1 ≤ d := by
    have : 1 ≤ P ^ 5 := Nat.one_le_pow 5 P (by omega)
    simp only [d, pack6]; omega
  apply violates_blocks6 (e := e) (b0 := P - 1) (b1 := P - 1) (b2 := P - 1) (b3 := 3) (b4 := 3) (b5 := 2)
    (by omega) hr (by simp only [e, pack6]; omega)
    (pack6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hd_pos
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp only [pack6]; omega)
  · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(P - 1) ↑(P - 1) ↑(P - 1) 3 3 2 [ZMOD (P : ℤ) ^ 6 - 1]
    have hdZ : (d : ℤ) = pack6Z P 0 0 ((P : ℤ) - 1) 0 1 1 := by
      rw [pack6_cast]; zify [(by omega : 1 ≤ P)]
    have heZ : (e : ℤ) = 2 + (P : ℤ) ^ 4 + (P : ℤ) ^ 5 := by simp only [e, pack6]; push_cast; ring
    rw [heZ, hdZ, add_mul, add_mul]
    have h4 := pack6Z_mul_P4_modEq P 0 0 ((P : ℤ) - 1) 0 1 1
    have h5 := pack6Z_mul_P5_modEq P 0 0 ((P : ℤ) - 1) 0 1 1
    refine ((Int.ModEq.refl _).add h4 |>.add h5).trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨0, ?_⟩
    simp only [pack6Z]; zify [(by omega : 1 ≤ P)]; ring
  · rw [hdig_e, digitSum_pow_pred (by omega) r,
        digitSum_lt (p := p) (by omega) (by omega : 3 < p), digitSum_lt (p := p) (by omega) (by omega : 2 < p)]
    have h3r : 3 * r * (p - 1) = 3 * (r * (p - 1)) := by ring
    omega

set_option maxHeartbeats 800000 in
/-- **Family 2 (`c = (0, 1, 1)`):** `d = (0, t, t, 0, P + 1 - t, P - 1 - t)_P` (`2 ≤ t ≤ P - 1`)
violates Stickelberger for ALL `r ≥ 1` and ALL primes `p ≥ 5`! -/
theorem family2_violates {p r t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (ht2 : 2 ≤ t) (htP : t ≤ p ^ r - 1) :
    ViolatesStickelberger p (6 * r) (pack6 (p ^ r) 0 t t 0 (p ^ r + 1 - t) (p ^ r - 1 - t)) := by
  set P := p ^ r
  have hP : 5 ≤ P := le_trans hp5 (by simpa using Nat.pow_le_pow_right hp.pos hr)
  have h3r : 3 * r * (p - 1) = 3 * (r * (p - 1)) := by ring
  set d := pack6 P 0 t t 0 (P + 1 - t) (P - 1 - t)
  have hd_pos : 1 ≤ d := by
    have : 1 ≤ t * P := Nat.mul_pos (by omega) (by omega)
    simp only [d, pack6]; omega
  have hdZ : (d : ℤ) = pack6Z P 0 t t 0 ((P : ℤ) + 1 - t) ((P : ℤ) - 1 - t) := by
    rw [pack6_cast]; zify [(by omega : t ≤ P + 1), (by omega : t ≤ P - 1), (by omega : 1 ≤ P)]
  -- Key identity: (P^3 + 1) * d ≡ pack6Z P 1 1 0 1 1 0 [ZMOD P^6 - 1]
  have hP3d : ((P : ℤ) ^ 3 + 1) * (d : ℤ) ≡ pack6Z P 1 1 0 1 1 0 [ZMOD (P : ℤ) ^ 6 - 1] := by
    rw [hdZ, add_mul, one_mul]
    refine ((pack6Z_mul_P3_modEq P 0 t t 0 ((P : ℤ) + 1 - t) ((P : ℤ) - 1 - t)).add (Int.ModEq.refl _)).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨-1, by simp only [pack6Z]; ring⟩
  -- Case 1: t % p ∉ {0, 1} -> e = 1 + P^2
  by_cases hC1 : t % p ≠ 0 ∧ t % p ≠ 1
  · set e := pack6 P 1 0 1 0 0 0
    have hdig_e : digitSum p e = 2 := by
      simp only [e, pack6]
      rw [digitSum_blocks6 hp.two_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          digitSum_one hp.two_le, digitSum_zero]
    apply violates_blocks6 (e := e) (b0 := P + 1 - t) (b1 := P - 1) (b2 := t) (b3 := t) (b4 := 1) (b5 := P - t)
      hp.two_le hr (by simp only [e, pack6]; omega)
      (pack6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      hd_pos (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp only [pack6]; omega)
    · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(P + 1 - t) ↑(P - 1) ↑t ↑t 1 ↑(P - t) [ZMOD (P : ℤ) ^ 6 - 1]
      have heZ : (e : ℤ) = 1 + (P : ℤ) ^ 2 := by simp only [e, pack6]; push_cast; ring
      rw [heZ, hdZ, add_mul, one_mul]
      refine ((Int.ModEq.refl _).add (pack6Z_mul_P2_modEq P 0 t t 0 ((P : ℤ) + 1 - t) ((P : ℤ) - 1 - t))).trans ?_
      rw [Int.modEq_iff_dvd]; refine ⟨0, ?_⟩
      simp only [pack6Z]; zify [(by omega : 1 ≤ P), (by omega : t ≤ P), (by omega : t ≤ P + 1)]; ring
    · have hndvd : ¬ p ∣ t := fun h => hC1.1 (Nat.mod_eq_zero_of_dvd h)
      have hp1 := digitSum_add_sub_pow_add_one hp.two_le hr (by omega) (by omega) hC1.1 hC1.2
      have hp2 := digitSum_add_sub_pow_of_not_dvd hp.two_le (by omega) (by omega : t < P) hndvd
      rw [hdig_e, digitSum_pow_pred hp.two_le r, digitSum_one hp.two_le]
      dsimp only [P] at *; omega
  -- Case 2: t % p = 1 -> e = 2 + P^4 + P^5 (4 intervals)
  by_cases hC2 : t % p = 1
  · set e := pack6 P 2 0 0 0 1 1
    have he_pos : 1 ≤ e := by simp only [e, pack6]; omega
    have he_le : e ≤ P ^ 6 - 1 := pack6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hdig_e : digitSum p e = 4 := by
      simp only [e, pack6]
      rw [digitSum_blocks6 hp.two_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          digitSum_lt hp.two_le (by omega : 2 < p), digitSum_zero, digitSum_one hp.two_le]
    have ht_lo : p + 1 ≤ t := by
      have hdiv := (Nat.mod_add_div t p).symm; rw [hC2] at hdiv
      have hq1 : 1 ≤ t / p := by
        by_contra h0; have hq0 : t / p = 0 := Nat.eq_zero_of_not_pos h0; rw [hq0, mul_zero] at hdiv; omega
      have hm := Nat.mul_le_mul_left p hq1; omega
    have ht_hi : t ≤ P - p + 1 := by
      have hP_eq : P = p * (P / p) := (Nat.mul_div_cancel' (dvd_pow_self p (by omega))).symm
      have ht_eq : t = 1 + p * (t / p) := by rw [← hC2]; exact (Nat.mod_add_div t p).symm
      have hlt : t / p < P / p := by
        by_contra hge; have := Nat.mul_le_mul_left p (Nat.le_of_not_lt hge); omega
      have hle := Nat.mul_le_mul_left p (by omega : t / p + 1 ≤ P / p)
      have : p * (t / p + 1) = p * (t / p) + p := by ring
      omega
    have hraw : (e : ℤ) * (d : ℤ) ≡
        pack6Z P (2 * (t : ℤ)) (3 * (t : ℤ)) ((P : ℤ) + 1 + t)
          (2 * (P : ℤ) - 2 * t) (3 * (P : ℤ) + 1 - 3 * t) (2 * (P : ℤ) - 2 - t)
        [ZMOD (P : ℤ) ^ 6 - 1] := by
      have heZ : (e : ℤ) = 2 + (P : ℤ) ^ 4 + (P : ℤ) ^ 5 := by simp only [e, pack6]; push_cast; ring
      rw [heZ, hdZ, add_mul, add_mul]
      have h4 := pack6Z_mul_P4_modEq P 0 t t 0 ((P : ℤ) + 1 - t) ((P : ℤ) - 1 - t)
      have h5 := pack6Z_mul_P5_modEq P 0 t t 0 ((P : ℤ) + 1 - t) ((P : ℤ) - 1 - t)
      refine ((Int.ModEq.refl _).add h4 |>.add h5).trans ?_
      exact Int.modEq_iff_dvd.mpr ⟨0, by simp only [pack6Z]; ring⟩
    have hP_dvd : p ∣ P := dvd_pow_self p (by omega)
    have hP_mod : P % p = 0 := Nat.mod_eq_zero_of_dvd hP_dvd
    have h2P_mod : (2 * P) % p = 0 := by rw [Nat.mul_mod, hP_mod]; simp
    have hmod_2t : (2 * t) % p = 2 := by rw [Nat.mul_mod, hC2]; simp [Nat.mod_eq_of_lt (by omega : 2 < p)]
    have hmod_2t1 : (2 * t + 1) % p = 3 := by rw [Nat.add_mod, hmod_2t]; simp [Nat.mod_eq_of_lt (by omega : 3 < p)]
    have hmod_3t : (3 * t) % p = 3 := by rw [Nat.mul_mod, hC2]; simp [Nat.mod_eq_of_lt (by omega : 3 < p)]
    have hmod_3t1 : (3 * t + 1) % p = 4 := by rw [Nat.add_mod, hmod_3t]; simp [Nat.mod_eq_of_lt (by omega : 4 < p)]
    have hmod_t1 : (t + 1) % p = 2 := by rw [Nat.add_mod, hC2]; simp [Nat.mod_eq_of_lt (by omega : 2 < p)]
    have hmod_t2 : (t + 2) % p = 3 := by rw [Nat.add_mod, hC2]; simp [Nat.mod_eq_of_lt (by omega : 3 < p)]
    have hmod_t3 : (t + 3) % p = 4 := by rw [Nat.add_mod, hC2]; simp [Nat.mod_eq_of_lt (by omega : 4 < p)]
    have hsub_mod : ∀ a c : ℕ, c * P ≤ a → (a - c * P) % p = a % p := fun a c hle => by
      set q := P / p
      have h1 : a = (a - c * P) + p * (c * q) := by
        have hP_eq : P = p * q := (Nat.mul_div_cancel' hP_dvd).symm
        have hPz : (P : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hP_eq
        zify [hle]; rw [hPz]; ring
      conv_rhs => rw [h1, Nat.add_mul_mod_self_left]
    have hmod_P1 : (P + 1) % p = 1 := by rw [Nat.add_mod, hP_mod]; simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hmod_P2 : (P + 2) % p = 2 := by rw [Nat.add_mod, hP_mod]; simp [Nat.mod_eq_of_lt (by omega : 2 < p)]
    have hmod_2P1 : (2 * P + 1) % p = 1 := by rw [Nat.add_mod, h2P_mod]; simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hmod_2P2 : (2 * P + 2) % p = 2 := by rw [Nat.add_mod, h2P_mod]; simp [Nat.mod_eq_of_lt (by omega : 2 < p)]
    by_cases hI1 : 3 * t < P
    · apply violates_blocks6 (e := e) (b0 := 2 * t + 1) (b1 := 3 * t) (b2 := t + 1)
        (b3 := P + 1 - 2 * t) (b4 := P + 2 - 3 * t) (b5 := P - t)
        hp.two_le hr he_pos he_le hd_pos
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp only [pack6]; omega)
      · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(2 * t + 1) ↑(3 * t) ↑(t + 1)
            ↑(P + 1 - 2 * t) ↑(P + 2 - 3 * t) ↑(P - t) [ZMOD (P : ℤ) ^ 6 - 1]
        refine hraw.trans (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
        simp only [pack6Z]
        zify [(by omega : 2 * t ≤ P + 1), (by omega : 3 * t ≤ P + 2), (by omega : t ≤ P)]
        ring
      · have hp0 := digitSum_add_sub_pow_add_two hp5 hr (by omega) (by omega : 2 * t + 1 < P)
          (by omega) (by omega) (by omega)
        have hp1 := digitSum_add_sub_pow_add_two hp5 hr (by omega) hI1 (by omega) (by omega) (by omega)
        have hp2 := digitSum_add_sub_pow_add_one hp.two_le hr (by omega) (by omega : t + 1 < P)
          (by omega) (by omega)
        have heq0 : P + 2 - (2 * t + 1) = P + 1 - 2 * t := by omega
        have heq2 : P + 1 - (t + 1) = P - t := by omega
        rw [heq0] at hp0; rw [heq2] at hp2; rw [hdig_e]; dsimp only [P] at *; omega
    · have h3t_ge : P + 3 ≤ 3 * t := by
        have hne0 : 3 * t ≠ P := fun h => by have := h ▸ hP_mod; omega
        have hne1 : 3 * t ≠ P + 1 := fun h => by have := h ▸ hmod_P1; omega
        have hne2 : 3 * t ≠ P + 2 := fun h => by have := h ▸ hmod_P2; omega
        omega
      by_cases hI2 : 2 * t < P
      · have h2t1_lt : 2 * t + 1 < P := by
          have hne : 2 * t + 1 ≠ P := fun h => by have := h ▸ hP_mod; omega
          omega
        apply violates_blocks6 (e := e) (b0 := 2 * t + 1) (b1 := 3 * t - P) (b2 := t + 2)
          (b3 := P + 1 - 2 * t) (b4 := 2 * P + 2 - 3 * t) (b5 := P - 1 - t)
          hp.two_le hr he_pos he_le hd_pos
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp only [pack6]; omega)
        · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(2 * t + 1) ↑(3 * t - P) ↑(t + 2)
              ↑(P + 1 - 2 * t) ↑(2 * P + 2 - 3 * t) ↑(P - 1 - t) [ZMOD (P : ℤ) ^ 6 - 1]
          refine hraw.trans (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
          simp only [pack6Z]
          zify [(by omega : P ≤ 3 * t), (by omega : 2 * t ≤ P + 1),
                (by omega : 3 * t ≤ 2 * P + 2), (by omega : t ≤ P - 1), (by omega : 1 ≤ P)]
          ring
        · have hmod_b1 : (3 * t - P) % p = 3 := by simpa [one_mul, hmod_3t] using hsub_mod (3 * t) 1 (by omega)
          have hp0 := digitSum_add_sub_pow_add_two hp5 hr (by omega) h2t1_lt
            (by omega) (by omega) (by omega)
          have hp1 := digitSum_add_sub_pow_add_two hp5 hr (by omega) (by omega : 3 * t - P < P)
            (by omega) (by omega) (by omega)
          have hp2 := digitSum_add_sub_pow_add_one hp.two_le hr (by omega) (by omega : t + 2 < P)
            (by omega) (by omega)
          have heq0 : P + 2 - (2 * t + 1) = P + 1 - 2 * t := by omega
          have heq1 : P + 2 - (3 * t - P) = 2 * P + 2 - 3 * t := by omega
          have heq2 : P + 1 - (t + 2) = P - 1 - t := by omega
          rw [heq0] at hp0; rw [heq1] at hp1; rw [heq2] at hp2; rw [hdig_e]; dsimp only [P] at *; omega
      · have h2t_ge : P + 2 ≤ 2 * t := by
          have hne0 : 2 * t ≠ P := fun h => by have := h ▸ hP_mod; omega
          have hne1 : 2 * t ≠ P + 1 := fun h => by have := h ▸ hmod_P1; omega
          omega
        by_cases hI3 : 3 * t < 2 * P
        · have h3t1_lt : 3 * t + 1 < 2 * P := by
            have hne : 3 * t + 1 ≠ 2 * P := fun h => by have := h ▸ h2P_mod; omega
            omega
          apply violates_blocks6 (e := e) (b0 := 2 * t + 1 - P) (b1 := 3 * t + 1 - P) (b2 := t + 2)
            (b3 := 2 * P + 1 - 2 * t) (b4 := 2 * P + 1 - 3 * t) (b5 := P - 1 - t)
            hp.two_le hr he_pos he_le hd_pos
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp only [pack6]; omega)
          · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(2 * t + 1 - P) ↑(3 * t + 1 - P) ↑(t + 2)
                ↑(2 * P + 1 - 2 * t) ↑(2 * P + 1 - 3 * t) ↑(P - 1 - t) [ZMOD (P : ℤ) ^ 6 - 1]
            refine hraw.trans (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
            simp only [pack6Z]
            zify [(by omega : P ≤ 2 * t + 1), (by omega : P ≤ 3 * t + 1),
                  (by omega : 2 * t ≤ 2 * P + 1), (by omega : 3 * t ≤ 2 * P + 1),
                  (by omega : t ≤ P - 1), (by omega : 1 ≤ P)]
            ring
          · have hmod_b0 : (2 * t + 1 - P) % p = 3 := by simpa [one_mul, hmod_2t1] using hsub_mod (2 * t + 1) 1 (by omega)
            have hmod_b1 : (3 * t + 1 - P) % p = 4 := by simpa [one_mul, hmod_3t1] using hsub_mod (3 * t + 1) 1 (by omega)
            have hp0 := digitSum_add_sub_pow_add_two hp5 hr (by omega) (by omega : 2 * t + 1 - P < P)
              (by omega) (by omega) (by omega)
            have hp1 := digitSum_add_sub_pow_add_two hp5 hr (by omega) (by omega : 3 * t + 1 - P < P)
              (by omega) (by omega) (by omega)
            have hp2 := digitSum_add_sub_pow_add_one hp.two_le hr (by omega) (by omega : t + 2 < P)
              (by omega) (by omega)
            have heq0 : P + 2 - (2 * t + 1 - P) = 2 * P + 1 - 2 * t := by omega
            have heq1 : P + 2 - (3 * t + 1 - P) = 2 * P + 1 - 3 * t := by omega
            have heq2 : P + 1 - (t + 2) = P - 1 - t := by omega
            rw [heq0] at hp0; rw [heq1] at hp1; rw [heq2] at hp2; rw [hdig_e]; dsimp only [P] at *; omega
        · have h3t_ge2 : 2 * P + 3 ≤ 3 * t := by
            have hne0 : 3 * t ≠ 2 * P := fun h => by have := h ▸ h2P_mod; omega
            have hne1 : 3 * t ≠ 2 * P + 1 := fun h => by have := h ▸ hmod_2P1; omega
            have hne2 : 3 * t ≠ 2 * P + 2 := fun h => by have := h ▸ hmod_2P2; omega
            omega
          apply violates_blocks6 (e := e) (b0 := 2 * t + 1 - P) (b1 := 3 * t + 1 - 2 * P) (b2 := t + 3)
            (b3 := 2 * P + 1 - 2 * t) (b4 := 3 * P + 1 - 3 * t) (b5 := P - 2 - t)
            hp.two_le hr he_pos he_le hd_pos
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp only [pack6]; omega)
          · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(2 * t + 1 - P) ↑(3 * t + 1 - 2 * P) ↑(t + 3)
                ↑(2 * P + 1 - 2 * t) ↑(3 * P + 1 - 3 * t) ↑(P - 2 - t) [ZMOD (P : ℤ) ^ 6 - 1]
            refine hraw.trans (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
            simp only [pack6Z]
            zify [(by omega : P ≤ 2 * t + 1), (by omega : 2 * P ≤ 3 * t + 1),
                  (by omega : 2 * t ≤ 2 * P + 1), (by omega : 3 * t ≤ 3 * P + 1),
                  (by omega : t ≤ P - 2), (by omega : 2 ≤ P)]
            ring
          · have hmod_b0 : (2 * t + 1 - P) % p = 3 := by simpa [one_mul, hmod_2t1] using hsub_mod (2 * t + 1) 1 (by omega)
            have hmod_b1 : (3 * t + 1 - 2 * P) % p = 4 := by simpa [hmod_3t1] using hsub_mod (3 * t + 1) 2 (by omega)
            have hp0 := digitSum_add_sub_pow_add_two hp5 hr (by omega) (by omega : 2 * t + 1 - P < P)
              (by omega) (by omega) (by omega)
            have hp1 := digitSum_add_sub_pow_add_two hp5 hr (by omega) (by omega : 3 * t + 1 - 2 * P < P)
              (by omega) (by omega) (by omega)
            have hp2 := digitSum_add_sub_pow_add_one hp.two_le hr (by omega) (by omega : t + 3 < P)
              (by omega) (by omega)
            have heq0 : P + 2 - (2 * t + 1 - P) = 2 * P + 1 - 2 * t := by omega
            have heq1 : P + 2 - (3 * t + 1 - 2 * P) = 3 * P + 1 - 3 * t := by omega
            have heq2 : P + 1 - (t + 3) = P - 2 - t := by omega
            rw [heq0] at hp0; rw [heq1] at hp1; rw [heq2] at hp2; rw [hdig_e]; dsimp only [P] at *; omega
  -- Case 3 & 4: p ∣ t -> write t = p^v * t' with 1 ≤ v < r, ¬ p ∣ t'!
  · have ht_dvd : p ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨v, t', hv1, hvr, ht'1, ht'r, ht'ndvd, ht_eq⟩ :=
      padic_val_extract hp.two_le r t hr (by omega) (by omega) ht_dvd
    set pv := p ^ v
    set Prv := p ^ (r - v)
    have hpv_ge : 5 ≤ pv := le_trans hp5 (by simpa using Nat.pow_le_pow_right hp.pos hv1)
    have hpv_lt : pv < P := Nat.pow_lt_pow_right (by omega) hvr
    have hP_fac : P = pv * Prv := by simp only [P, pv, Prv]; rw [← pow_add, Nat.add_sub_of_le (le_of_lt hvr)]
    have hPz : (P : ℤ) = (pv : ℤ) * (Prv : ℤ) := by exact_mod_cast hP_fac
    have htz : (t : ℤ) = (pv : ℤ) * (t' : ℤ) := by exact_mod_cast ht_eq
    have hPrv_ge : 5 ≤ Prv := le_trans hp5 (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ r - v))
    have ht'_mod0 : t' % p ≠ 0 := fun h => ht'ndvd (Nat.dvd_of_mod_eq_zero h)
    have ht_ge_pv : pv ≤ t := by rw [ht_eq]; exact Nat.le_mul_of_pos_right pv ht'1
    have ht_add_pv_le : t + pv ≤ P := by
      have hm := Nat.mul_le_mul_left pv (by omega : t' + 1 ≤ Prv)
      have : pv * (t' + 1) = t + pv := by rw [ht_eq]; ring
      omega
    have hr_add : v * (p - 1) + (r - v) * (p - 1) = r * (p - 1) := by
      calc v * (p - 1) + (r - v) * (p - 1) = (v + (r - v)) * (p - 1) := by ring
        _ = r * (p - 1) := by rw [Nat.add_sub_of_le (le_of_lt hvr)]
    by_cases ht'1_mod : t' % p ≠ 1
    · -- Case 3: t' % p ≠ 1 -> e = H_2(v) = (1, 0, pv, 0, 0, pv - 1)_P = (pv - 1) * P^2 * (P^3 + 1) + 1 + P^2
      have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      have ht'2 : 2 ≤ t' := by
        by_contra h
        have ht'eq : t' = 1 := by omega
        rw [ht'eq] at ht'1_mod; exact ht'1_mod h1mod
      have ht_ge_2pv : 2 * pv ≤ t := by
        have := Nat.mul_le_mul_left pv ht'2; rw [← ht_eq] at this; linarith
      set e := pack6 P 1 0 pv 0 0 (pv - 1)
      have hdig_e : digitSum p e = v * (p - 1) + 2 := by
        simp only [e, pack6]
        rw [digitSum_blocks6 hp.two_le (by omega) (by omega) hpv_lt (by omega) (by omega) (by omega),
            digitSum_one hp.two_le, digitSum_zero, digitSum_pow hp.two_le v, digitSum_pow_pred hp.two_le v]
        omega
      apply violates_blocks6 (e := e) (b0 := P - t + pv) (b1 := P - 1) (b2 := t + pv - 1)
        (b3 := t + pv - 1) (b4 := 1) (b5 := P - t + pv - 1)
        hp.two_le hr (by simp only [e, pack6]; omega)
        (pack6_le (by omega) (by omega) (by omega) hpv_lt (by omega) (by omega) (by omega))
        hd_pos (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp only [pack6]; omega)
      · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(P - t + pv) ↑(P - 1) ↑(t + pv - 1)
            ↑(t + pv - 1) 1 ↑(P - t + pv - 1) [ZMOD (P : ℤ) ^ 6 - 1]
        have heZ : (e : ℤ) = ((pv : ℤ) - 1) * ((P : ℤ) ^ 2 * ((P : ℤ) ^ 3 + 1)) + (1 + (P : ℤ) ^ 2) := by
          simp only [e, pack6]; zify [(by omega : 1 ≤ pv)]; ring
        have hP2_P3d : (P : ℤ) ^ 2 * (((P : ℤ) ^ 3 + 1) * (d : ℤ)) ≡ pack6Z P 1 0 1 1 0 1 [ZMOD (P : ℤ) ^ 6 - 1] :=
          (hP3d.mul_left ((P : ℤ) ^ 2)).trans (pack6Z_mul_P2_modEq P 1 1 0 1 1 0)
        have h1P2d : (1 + (P : ℤ) ^ 2) * (d : ℤ) ≡
            pack6Z P ((P : ℤ) + 1 - t) ((P : ℤ) - 1) t t 1 ((P : ℤ) - t) [ZMOD (P : ℤ) ^ 6 - 1] := by
          rw [hdZ, add_mul, one_mul]
          refine ((Int.ModEq.refl _).add (pack6Z_mul_P2_modEq P 0 t t 0 ((P : ℤ) + 1 - t) ((P : ℤ) - 1 - t))).trans ?_
          exact Int.modEq_iff_dvd.mpr ⟨0, by simp only [pack6Z]; ring⟩
        rw [heZ, add_mul, mul_assoc, mul_assoc]
        refine ((hP2_P3d.mul_left ((pv : ℤ) - 1)).add h1P2d).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
        simp only [pack6Z]
        zify [(by omega : t ≤ P), (by omega : 1 ≤ P), (by omega : 1 ≤ pv), (by omega : 1 ≤ t + pv),
              (by omega : 1 ≤ P - t + pv)]
        ring
      · have hb0_eq : P - t + pv = pv * (Prv + 1 - t') := by
          zify [(by omega : t ≤ P), (by omega : t' ≤ Prv + 1)]; rw [hPz, htz]; ring
        have hb2_eq : t + pv - 1 = (pv - 1) + pv * t' := by
          zify [(by omega : 1 ≤ t + pv), (by omega : 1 ≤ pv)]; rw [htz]; ring
        have hb5_eq : P - t + pv - 1 = (pv - 1) + pv * (Prv - t') := by
          zify [(by omega : t ≤ P), (by omega : 1 ≤ P - t + pv), (by omega : 1 ≤ pv), (by omega : t' ≤ Prv)]
          rw [hPz, htz]; ring
        rw [hb5_eq, hb0_eq, hb2_eq,
            digitSum_mul_pow hp.two_le v,
            digitSum_add_mul_pow hp.two_le v (pv - 1) t' (by omega),
            digitSum_add_mul_pow hp.two_le v (pv - 1) (Prv - t') (by omega),
            digitSum_pow_pred hp.two_le v, digitSum_pow_pred hp.two_le r, digitSum_one hp.two_le, hdig_e]
        have hp0 := digitSum_add_sub_pow_add_one hp.two_le (by omega : 1 ≤ r - v) ht'1 ht'r ht'_mod0 ht'1_mod
        have hp2 := digitSum_add_sub_pow_of_not_dvd hp.two_le ht'1 ht'r ht'ndvd
        dsimp only [P, pv, Prv] at *; omega
    · -- Case 4: t' % p = 1 -> e = K_0(v) = (pv, 0, 0, pv - 2, 1, 0)_P = (pv - 1) * (P^3 + 1) + (1 - P^3 + P^4)
      push_neg at ht'1_mod
      set e := pack6 P pv 0 0 (pv - 2) 1 0
      have he_pos : 1 ≤ e := by simp only [e, pack6]; omega
      have he_le : e ≤ P ^ 6 - 1 := pack6_le (by omega) hpv_lt (by omega) (by omega) (by omega) (by omega) (by omega)
      have hv_pos : 1 ≤ v * (p - 1) := Nat.mul_pos (by omega) (by omega)
      have hdig_e : digitSum p e = v * (p - 1) + 1 := by
        simp only [e, pack6]
        rw [digitSum_blocks6 hp.two_le hpv_lt (by omega) (by omega) (by omega) (by omega) (by omega),
            digitSum_pow hp.two_le v, digitSum_zero, digitSum_pow_sub_small hp.two_le hv1 (by omega) (by omega),
            digitSum_one hp.two_le]
        omega
      have hrawK0 : (e : ℤ) * (d : ℤ) ≡
          pack6Z P ((t : ℤ) + pv - 1) (2 * (t : ℤ) + pv - 2 - P) ((t : ℤ) + 2)
            ((P : ℤ) - t + pv - 2) ((P : ℤ) - 2 * t + pv) ((P : ℤ) - 1 - t)
          [ZMOD (P : ℤ) ^ 6 - 1] := by
        have heZ : (e : ℤ) = ((pv : ℤ) - 1) * ((P : ℤ) ^ 3 + 1) + (1 - (P : ℤ) ^ 3 + (P : ℤ) ^ 4) := by
          simp only [e, pack6]; zify [(by omega : 1 ≤ pv), (by omega : 2 ≤ pv)]; ring
        have hbase : (1 - (P : ℤ) ^ 3 + (P : ℤ) ^ 4) * (d : ℤ) ≡
            pack6Z P t (2 * (t : ℤ) - 1 - P) ((t : ℤ) + 2)
              ((P : ℤ) - 1 - t) ((P : ℤ) + 1 - 2 * t) ((P : ℤ) - 1 - t)
            [ZMOD (P : ℤ) ^ 6 - 1] := by
          rw [hdZ, add_mul, sub_mul, one_mul]
          have h3 := pack6Z_mul_P3_modEq P 0 t t 0 ((P : ℤ) + 1 - t) ((P : ℤ) - 1 - t)
          have h4 := pack6Z_mul_P4_modEq P 0 t t 0 ((P : ℤ) + 1 - t) ((P : ℤ) - 1 - t)
          refine (((Int.ModEq.refl _).sub h3).add h4).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
          simp only [pack6Z]; ring
        rw [heZ, add_mul, mul_assoc]
        refine ((hP3d.mul_left ((pv : ℤ) - 1)).add hbase).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
        simp only [pack6Z]; ring
      have hPrv_mod : Prv % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))
      have h2t'_mod : (2 * t') % p = 2 := by
        rw [Nat.mul_mod, ht'1_mod]; simp [Nat.mod_eq_of_lt (by omega : 2 < p)]
      have h2t'_ne_Prv : 2 * t' ≠ Prv := fun h => by have := h ▸ hPrv_mod; omega
      have ht'_hi : t' ≤ Prv - p + 1 := by
        have hP_eq : Prv = p * (Prv / p) := (Nat.mul_div_cancel' (dvd_pow_self p (by omega))).symm
        have ht_eq' : t' = 1 + p * (t' / p) := by rw [← ht'1_mod]; exact (Nat.mod_add_div t' p).symm
        have hlt : t' / p < Prv / p := by
          by_contra hge; have := Nat.mul_le_mul_left p (Nat.le_of_not_lt hge); omega
        have hle := Nat.mul_le_mul_left p (by omega : t' / p + 1 ≤ Prv / p)
        have : p * (t' / p + 1) = p * (t' / p) + p := by ring
        omega
      by_cases h2t : 2 * t < P
      · have h2t'_lt : 2 * t' < Prv := by
          apply Nat.lt_of_mul_lt_mul_left (a := pv)
          have h1 : pv * (2 * t') = 2 * t := by rw [ht_eq]; ring
          omega
        have h2t'_le : 2 * t' + 2 ≤ Prv := by
          have hne1 : Prv ≠ 2 * t' + 1 := by
            intro h; have : (2 * t' + 1) % p = 3 := by rw [Nat.add_mod, h2t'_mod]; simp [Nat.mod_eq_of_lt (by omega : 3 < p)]
            rw [← h, hPrv_mod] at this; omega
          omega
        have h2t_add_pv : 2 * t + pv ≤ P := by
          have hm := Nat.mul_le_mul_left pv (by omega : 2 * t' + 1 ≤ Prv)
          have : pv * (2 * t' + 1) = 2 * t + pv := by rw [ht_eq]; ring
          omega
        apply violates_blocks6 (e := e) (b0 := t + pv - 1) (b1 := 2 * t + pv - 2) (b2 := t + 1)
          (b3 := P - t + pv - 2) (b4 := P - 2 * t + pv) (b5 := P - 1 - t)
          hp.two_le hr he_pos he_le hd_pos
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp only [pack6]; omega)
        · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(t + pv - 1) ↑(2 * t + pv - 2) ↑(t + 1)
              ↑(P - t + pv - 2) ↑(P - 2 * t + pv) ↑(P - 1 - t) [ZMOD (P : ℤ) ^ 6 - 1]
          refine hrawK0.trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
          simp only [pack6Z]
          zify [(by omega : 1 ≤ t + pv), (by omega : 2 ≤ 2 * t + pv), (by omega : t ≤ P),
                (by omega : 2 ≤ P - t + pv), (by omega : 2 * t ≤ P), (by omega : t ≤ P - 1), (by omega : 1 ≤ P)]
          ring
        · have hb0 : t + pv - 1 = (pv - 1) + pv * t' := by zify [(by omega : 1 ≤ pv), (by omega : 1 ≤ t + pv)]; rw [htz]; ring
          have hb1 : 2 * t + pv - 2 = (pv - 2) + pv * (2 * t') := by zify [(by omega : 2 ≤ pv), (by omega : 2 ≤ 2 * t + pv)]; rw [htz]; ring
          have hb2 : t + 1 = 1 + pv * t' := by rw [ht_eq]; ring
          have hb3 : P - t + pv - 2 = (pv - 2) + pv * (Prv - t') := by
            zify [(by omega : t ≤ P), (by omega : 2 ≤ P - t + pv), (by omega : 2 ≤ pv), (by omega : t' ≤ Prv)]
            rw [hPz, htz]; ring
          have hb4 : P - 2 * t + pv = pv * (Prv + 1 - 2 * t') := by
            zify [(by omega : 2 * t ≤ P), (by omega : 2 * t' ≤ Prv + 1)]
            rw [hPz, htz]; ring
          have hb5 : P - 1 - t = (pv - 1) + pv * (Prv - 1 - t') := by
            zify [(by omega : t ≤ P - 1), (by omega : 1 ≤ P), (by omega : 1 ≤ pv), (by omega : t' ≤ Prv - 1), (by omega : 1 ≤ Prv)]
            rw [hPz, htz]; ring
          rw [hb0, hb1, hb2, hb3, hb4, hb5,
              digitSum_add_mul_pow hp.two_le v (pv - 1) t' (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 2) (2 * t') (by omega),
              digitSum_add_mul_pow hp.two_le v 1 t' (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 2) (Prv - t') (by omega),
              digitSum_mul_pow hp.two_le v,
              digitSum_add_mul_pow hp.two_le v (pv - 1) (Prv - 1 - t') (by omega),
              digitSum_pow_pred hp.two_le v, digitSum_pow_sub_small hp.two_le hv1 (by omega) (by omega),
              digitSum_one hp.two_le, hdig_e]
          have hp0 := digitSum_add_sub_pow_of_not_dvd hp.two_le ht'1 ht'r ht'ndvd
          have hp1 := digitSum_add_sub_pow_add_one hp.two_le (by omega : 1 ≤ r - v) (by omega) h2t'_lt (by omega) (by omega)
          have hp2 := digitSum_add_sub_pow_pred hp.two_le (r - v) t' ht'r
          dsimp only [P, pv, Prv] at *; omega
      · have h2t'_gt : Prv < 2 * t' := by
          have h1 : pv * (2 * t') = 2 * t := by rw [ht_eq]; ring
          have hge : Prv ≤ 2 * t' := Nat.le_of_mul_le_mul_left (by omega : pv * Prv ≤ pv * (2 * t')) (by omega)
          omega
        have h2t'_ge : Prv + 2 ≤ 2 * t' := by
          have hne1 : 2 * t' ≠ Prv + 1 := by
            intro h; have : (Prv + 1) % p = 1 := by rw [Nat.add_mod, hPrv_mod]; simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
            rw [← h, h2t'_mod] at this; omega
          omega
        have h2t_ge : P + 2 * pv ≤ 2 * t := by
          have hm := Nat.mul_le_mul_left pv h2t'_ge
          have h1 : pv * (Prv + 2) = P + 2 * pv := by rw [hP_fac]; ring
          have h2 : pv * (2 * t') = 2 * t := by rw [ht_eq]; ring
          omega
        have h2t_add_pv_lt : 2 * t + pv < 2 * P := by
          have hm := Nat.mul_le_mul_left pv (by omega : 2 * t' + 2 ≤ 2 * Prv)
          have h1 : pv * (2 * t' + 2) = 2 * t + 2 * pv := by rw [ht_eq]; ring
          have h2 : pv * (2 * Prv) = 2 * P := by rw [hP_fac]; ring
          omega
        set u := 2 * t' - Prv
        have hu_mod : u % p = 2 := by
          set q := Prv / p
          have h1 : 2 * t' = u + p * q := by
            have hP_eq : Prv = p * q := (Nat.mul_div_cancel' (dvd_pow_self p (by omega))).symm
            have hPrvz : (Prv : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hP_eq
            simp only [u]; zify [(by omega : Prv ≤ 2 * t')]; rw [hPrvz]; ring
          have h2 : (2 * t') % p = u % p := by conv_lhs => rw [h1, Nat.add_mul_mod_self_left]
          omega
        apply violates_blocks6 (e := e) (b0 := t + pv - 1) (b1 := 2 * t + pv - 2 - P) (b2 := t + 2)
          (b3 := P - t + pv - 2) (b4 := 2 * P - 2 * t + pv) (b5 := P - 2 - t)
          hp.two_le hr he_pos he_le hd_pos
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp only [pack6]; omega)
        · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(t + pv - 1) ↑(2 * t + pv - 2 - P) ↑(t + 2)
              ↑(P - t + pv - 2) ↑(2 * P - 2 * t + pv) ↑(P - 2 - t) [ZMOD (P : ℤ) ^ 6 - 1]
          refine hrawK0.trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
          simp only [pack6Z]
          zify [(by omega : 1 ≤ t + pv), (by omega : P ≤ 2 * t + pv - 2), (by omega : 2 ≤ 2 * t + pv),
                (by omega : t ≤ P - 2), (by omega : 2 * t ≤ 2 * P), (by omega : t ≤ P),
                (by omega : 2 ≤ P - t + pv), (by omega : 2 ≤ P)]
          ring
        · have hb0 : t + pv - 1 = (pv - 1) + pv * t' := by zify [(by omega : 1 ≤ pv), (by omega : 1 ≤ t + pv)]; rw [htz]; ring
          have hb1 : 2 * t + pv - 2 - P = (pv - 2) + pv * u := by
            simp only [u]
            zify [(by omega : P ≤ 2 * t + pv - 2), (by omega : 2 ≤ 2 * t + pv), (by omega : 2 ≤ pv), (by omega : Prv ≤ 2 * t')]
            rw [hPz, htz]; ring
          have hb2 : t + 2 = 2 + pv * t' := by rw [ht_eq]; ring
          have hb3 : P - t + pv - 2 = (pv - 2) + pv * (Prv - t') := by
            zify [(by omega : t ≤ P), (by omega : 2 ≤ P - t + pv), (by omega : 2 ≤ pv), (by omega : t' ≤ Prv)]
            rw [hPz, htz]; ring
          have hb4 : 2 * P - 2 * t + pv = pv * (Prv + 1 - u) := by
            simp only [u]
            zify [(by omega : 2 * t ≤ 2 * P), (by omega : 2 * t' - Prv ≤ Prv + 1), (by omega : Prv ≤ 2 * t')]
            rw [hPz, htz]; ring
          have hb5 : P - 2 - t = (pv - 2) + pv * (Prv - 1 - t') := by
            zify [(by omega : t ≤ P - 2), (by omega : 2 ≤ P), (by omega : 2 ≤ pv), (by omega : t' ≤ Prv - 1), (by omega : 1 ≤ Prv)]
            rw [hPz, htz]; ring
          rw [hb0, hb1, hb2, hb3, hb4, hb5,
              digitSum_add_mul_pow hp.two_le v (pv - 1) t' (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 2) u (by omega),
              digitSum_add_mul_pow hp.two_le v 2 t' (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 2) (Prv - t') (by omega),
              digitSum_mul_pow hp.two_le v,
              digitSum_add_mul_pow hp.two_le v (pv - 2) (Prv - 1 - t') (by omega),
              digitSum_pow_pred hp.two_le v, digitSum_pow_sub_small hp.two_le hv1 (by omega) (by omega),
              digitSum_lt hp.two_le (by omega : 2 < p), hdig_e]
          have hp0 := digitSum_add_sub_pow_of_not_dvd hp.two_le ht'1 ht'r ht'ndvd
          have hp1 := digitSum_add_sub_pow_add_one hp.two_le (by omega : 1 ≤ r - v) (by omega) (by omega : u < Prv) (by omega) (by omega)
          have hp2 := digitSum_add_sub_pow_pred hp.two_le (r - v) t' ht'r
          dsimp only [P, pv, Prv] at *; omega

set_option maxHeartbeats 800000 in
/-- **Family 3 (`c = (1, 0, 1)`):** `d = (t, 0, P - 1 - t, P - t, 0, t + 1)_P` (`1 ≤ t ≤ P - 2`)
violates Stickelberger for ALL `r ≥ 1` and ALL primes `p ≥ 5`! -/
theorem family3_violates {p r t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (ht1 : 1 ≤ t) (htP : t ≤ p ^ r - 2) :
    ViolatesStickelberger p (6 * r) (pack6 (p ^ r) t 0 (p ^ r - 1 - t) (p ^ r - t) 0 (t + 1)) := by
  set P := p ^ r
  have hP : 5 ≤ P := le_trans hp5 (by simpa using Nat.pow_le_pow_right hp.pos hr)
  have h3r : 3 * r * (p - 1) = 3 * (r * (p - 1)) := by ring
  set d := pack6 P t 0 (P - 1 - t) (P - t) 0 (t + 1)
  have hd_pos : 1 ≤ d := by simp only [d, pack6]; omega
  have hdZ : (d : ℤ) = pack6Z P t 0 ((P : ℤ) - 1 - t) ((P : ℤ) - t) 0 ((t : ℤ) + 1) := by
    rw [pack6_cast]; zify [(by omega : t ≤ P - 1), (by omega : t ≤ P), (by omega : 1 ≤ P)]
  have hP3d : ((P : ℤ) ^ 3 + 1) * (d : ℤ) ≡ pack6Z P 1 1 0 1 1 0 [ZMOD (P : ℤ) ^ 6 - 1] := by
    rw [hdZ, add_mul, one_mul]
    refine ((pack6Z_mul_P3_modEq P t 0 ((P : ℤ) - 1 - t) ((P : ℤ) - t) 0 ((t : ℤ) + 1)).add (Int.ModEq.refl _)).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨-1, by simp only [pack6Z]; ring⟩
  have h1P2d : (1 + (P : ℤ) ^ 2) * (d : ℤ) ≡
      pack6Z P ((t : ℤ) + 1) ((t : ℤ) + 1) ((P : ℤ) - 1) ((P : ℤ) - t) ((P : ℤ) - 1 - t) 1
      [ZMOD (P : ℤ) ^ 6 - 1] := by
    rw [hdZ, add_mul, one_mul]
    refine ((Int.ModEq.refl _).add (pack6Z_mul_P2_modEq P t 0 ((P : ℤ) - 1 - t) ((P : ℤ) - t) 0 ((t : ℤ) + 1))).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨-1, by simp only [pack6Z]; ring⟩
  -- Case 1: t % p ∉ {0, p - 1} -> e = 1 + P^2
  by_cases hC1 : t % p ≠ 0 ∧ t % p ≠ p - 1
  · set e := pack6 P 1 0 1 0 0 0
    have hdig_e : digitSum p e = 2 := by
      simp only [e, pack6]
      rw [digitSum_blocks6 hp.two_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          digitSum_one hp.two_le, digitSum_zero]
    apply violates_blocks6 (e := e) (b0 := t + 1) (b1 := t + 1) (b2 := P - 1)
      (b3 := P - t) (b4 := P - 1 - t) (b5 := 1)
      hp.two_le hr (by simp only [e, pack6]; omega)
      (pack6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      hd_pos (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp only [pack6]; omega)
    · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(t + 1) ↑(t + 1) ↑(P - 1) ↑(P - t) ↑(P - 1 - t) 1 [ZMOD (P : ℤ) ^ 6 - 1]
      have heZ : (e : ℤ) = 1 + (P : ℤ) ^ 2 := by simp only [e, pack6]; push_cast; ring
      rw [heZ]; refine h1P2d.trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
      simp only [pack6Z]; zify [(by omega : 1 ≤ P), (by omega : t ≤ P), (by omega : t ≤ P - 1)]; ring
    · have htmod_lt : t % p < p := Nat.mod_lt t hp.pos
      have ht1_mod_eq : (t + 1) % p = t % p + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mod_eq_of_lt (by omega)]
      have ht1_mod0 : (t + 1) % p ≠ 0 := by omega
      have ht1_mod1 : (t + 1) % p ≠ 1 := by omega
      have hndvd : ¬ p ∣ t + 1 := fun h => ht1_mod0 (Nat.mod_eq_zero_of_dvd h)
      have hp0 := digitSum_add_sub_pow_add_one hp.two_le hr (by omega) (by omega : t + 1 < P) ht1_mod0 ht1_mod1
      have hp1 := digitSum_add_sub_pow_of_not_dvd hp.two_le (by omega) (by omega : t + 1 < P) hndvd
      have heq0 : P + 1 - (t + 1) = P - t := by omega
      have heq1 : P - (t + 1) = P - 1 - t := by omega
      rw [heq0] at hp0; rw [heq1] at hp1
      rw [hdig_e, digitSum_pow_pred hp.two_le r, digitSum_one hp.two_le]; omega
  -- Case 2 & 3: p ∣ (t + 1) -> write t + 1 = p^v * t'
  by_cases hC23 : p ∣ t + 1
  · obtain ⟨v, t', hv1, hvr, ht'1, ht'r, ht'ndvd, ht1_eq⟩ :=
      padic_val_extract hp.two_le r (t + 1) hr (by omega) (by omega) hC23
    set pv := p ^ v
    set Prv := p ^ (r - v)
    have hpv_ge : 5 ≤ pv := le_trans hp5 (by simpa using Nat.pow_le_pow_right hp.pos hv1)
    have hpv_lt : pv < P := Nat.pow_lt_pow_right (by omega) hvr
    have hP_fac : P = pv * Prv := by simp only [P, pv, Prv]; rw [← pow_add, Nat.add_sub_of_le (le_of_lt hvr)]
    have hPz : (P : ℤ) = (pv : ℤ) * (Prv : ℤ) := by exact_mod_cast hP_fac
    have ht1z : (t : ℤ) + 1 = (pv : ℤ) * (t' : ℤ) := by exact_mod_cast ht1_eq
    have hPrv_ge : 5 ≤ Prv := le_trans hp5 (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ r - v))
    have ht'_mod0 : t' % p ≠ 0 := fun h => ht'ndvd (Nat.dvd_of_mod_eq_zero h)
    have ht1_ge_pv : pv ≤ t + 1 := by rw [ht1_eq]; exact Nat.le_mul_of_pos_right pv ht'1
    have ht_add_pv_lt : t + pv < P := by
      have hm := Nat.mul_le_mul_left pv (by omega : t' + 1 ≤ Prv)
      have : pv * (t' + 1) = t + 1 + pv := by rw [ht1_eq]; ring
      omega
    have hr_add : v * (p - 1) + (r - v) * (p - 1) = r * (p - 1) := by
      calc v * (p - 1) + (r - v) * (p - 1) = (v + (r - v)) * (p - 1) := by ring
        _ = r * (p - 1) := by rw [Nat.add_sub_of_le (le_of_lt hvr)]
    by_cases ht'1_mod : t' % p ≠ 1
    · -- Case 2: t' % p ≠ 1 -> e = H_0(v) = (pv, 0, 1, pv - 1, 0, 0)_P = (pv - 1) * (P^3 + 1) + (1 + P^2)
      have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      have ht'2 : 2 ≤ t' := by
        by_contra h
        have ht'eq : t' = 1 := by omega
        rw [ht'eq] at ht'1_mod; exact ht'1_mod h1mod
      have ht1_ge_2pv : 2 * pv ≤ t + 1 := by
        have := Nat.mul_le_mul_left pv ht'2; rw [← ht1_eq] at this; linarith
      set e := pack6 P pv 0 1 (pv - 1) 0 0
      have hdig_e : digitSum p e = v * (p - 1) + 2 := by
        simp only [e, pack6]
        rw [digitSum_blocks6 hp.two_le hpv_lt (by omega) (by omega) (by omega) (by omega) (by omega),
            digitSum_pow hp.two_le v, digitSum_zero, digitSum_one hp.two_le, digitSum_pow_pred hp.two_le v]
        omega
      apply violates_blocks6 (e := e) (b0 := t + pv) (b1 := t + pv) (b2 := P - 1)
        (b3 := P - t + pv - 1) (b4 := P - t + pv - 2) (b5 := 1)
        hp.two_le hr (by simp only [e, pack6]; omega)
        (pack6_le (by omega) hpv_lt (by omega) (by omega) (by omega) (by omega) (by omega))
        hd_pos ht_add_pv_lt ht_add_pv_lt (by omega)
        (by omega) (by omega) (by omega) (by simp only [pack6]; omega)
      · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(t + pv) ↑(t + pv) ↑(P - 1)
            ↑(P - t + pv - 1) ↑(P - t + pv - 2) 1 [ZMOD (P : ℤ) ^ 6 - 1]
        have heZ : (e : ℤ) = ((pv : ℤ) - 1) * ((P : ℤ) ^ 3 + 1) + (1 + (P : ℤ) ^ 2) := by
          simp only [e, pack6]; zify [(by omega : 1 ≤ pv)]; ring
        rw [heZ, add_mul, mul_assoc]
        refine ((hP3d.mul_left ((pv : ℤ) - 1)).add h1P2d).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
        simp only [pack6Z]
        zify [(by omega : 1 ≤ P), (by omega : t ≤ P), (by omega : 1 ≤ P - t + pv), (by omega : 2 ≤ P - t + pv)]
        ring
      · have hb0 : t + pv = (pv - 1) + pv * t' := by zify [(by omega : 1 ≤ pv)]; linarith
        have hb3 : P - t + pv - 1 = pv * (Prv + 1 - t') := by
          zify [(by omega : t ≤ P), (by omega : 1 ≤ P - t + pv), (by omega : t' ≤ Prv + 1)]
          rw [hPz]; linarith
        have hb4 : P - t + pv - 2 = (pv - 1) + pv * (Prv - t') := by
          zify [(by omega : t ≤ P), (by omega : 2 ≤ P - t + pv), (by omega : 1 ≤ pv), (by omega : t' ≤ Prv)]
          rw [hPz]; linarith
        rw [hb0, hb3, hb4,
            digitSum_add_mul_pow hp.two_le v (pv - 1) t' (by omega),
            digitSum_mul_pow hp.two_le v,
            digitSum_add_mul_pow hp.two_le v (pv - 1) (Prv - t') (by omega),
            digitSum_pow_pred hp.two_le v, digitSum_pow_pred hp.two_le r, digitSum_one hp.two_le, hdig_e]
        have hp0 := digitSum_add_sub_pow_add_one hp.two_le (by omega : 1 ≤ r - v) ht'1 ht'r ht'_mod0 ht'1_mod
        have hp1 := digitSum_add_sub_pow_of_not_dvd hp.two_le ht'1 ht'r ht'ndvd
        dsimp only [P, pv, Prv] at *; omega
    · -- Case 3: t' % p = 1 -> e = Q_0(v) = (pv, 0, 1, pv - 2, 0, 0)_P = (pv - 1) * (P^3 + 1) + (1 + P^2 - P^3)
      push_neg at ht'1_mod
      set e := pack6 P pv 0 1 (pv - 2) 0 0
      have he_pos : 1 ≤ e := by simp only [e, pack6]; omega
      have he_le : e ≤ P ^ 6 - 1 := pack6_le (by omega) hpv_lt (by omega) (by omega) (by omega) (by omega) (by omega)
      have hv_pos : 4 ≤ v * (p - 1) := Nat.mul_le_mul hv1 (by omega : 4 ≤ p - 1)
      have hdig_e : digitSum p e = v * (p - 1) + 1 := by
        simp only [e, pack6]
        rw [digitSum_blocks6 hp.two_le hpv_lt (by omega) (by omega) (by omega) (by omega) (by omega),
            digitSum_pow hp.two_le v, digitSum_zero, digitSum_one hp.two_le,
            digitSum_pow_sub_small hp.two_le hv1 (by omega) (by omega)]
        omega
      have hrawQ0 : (e : ℤ) * (d : ℤ) ≡
          pack6Z P (2 * (t : ℤ) - P + pv - 1) ((t : ℤ) + pv) ((P : ℤ) - 2 - t)
            ((P : ℤ) - 2 * t + pv - 1) ((P : ℤ) - 2 - t + pv) ((t : ℤ) + 2)
          [ZMOD (P : ℤ) ^ 6 - 1] := by
        have heZ : (e : ℤ) = ((pv : ℤ) - 1) * ((P : ℤ) ^ 3 + 1) + (1 + (P : ℤ) ^ 2 - (P : ℤ) ^ 3) := by
          simp only [e, pack6]; zify [(by omega : 1 ≤ pv), (by omega : 2 ≤ pv)]; ring
        have hbase : (1 + (P : ℤ) ^ 2 - (P : ℤ) ^ 3) * (d : ℤ) ≡
            pack6Z P (2 * (t : ℤ) - P) ((t : ℤ) + 1) ((P : ℤ) - 2 - t)
              ((P : ℤ) - 2 * t) ((P : ℤ) - 1 - t) ((t : ℤ) + 2)
            [ZMOD (P : ℤ) ^ 6 - 1] := by
          rw [sub_mul]
          have h3 : (P : ℤ) ^ 3 * (d : ℤ) ≡
              pack6Z P ((P : ℤ) - t) 0 ((t : ℤ) + 1) t 0 ((P : ℤ) - 1 - t) [ZMOD (P : ℤ) ^ 6 - 1] := by
            rw [hdZ]; exact pack6Z_mul_P3_modEq P t 0 ((P : ℤ) - 1 - t) ((P : ℤ) - t) 0 ((t : ℤ) + 1)
          refine (h1P2d.sub h3).trans (Int.modEq_iff_dvd.mpr ⟨1, ?_⟩)
          simp only [pack6Z]; ring
        rw [heZ, add_mul, mul_assoc]
        refine ((hP3d.mul_left ((pv : ℤ) - 1)).add hbase).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
        simp only [pack6Z]; ring
      have hPrv_mod : Prv % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))
      have h2t'_mod : (2 * t') % p = 2 := by
        rw [Nat.mul_mod, ht'1_mod]; simp [Nat.mod_eq_of_lt (by omega : 2 < p)]
      have ht'_hi : t' ≤ Prv - p + 1 := by
        have hP_eq : Prv = p * (Prv / p) := (Nat.mul_div_cancel' (dvd_pow_self p (by omega))).symm
        have ht_eq' : t' = 1 + p * (t' / p) := by rw [← ht'1_mod]; exact (Nat.mod_add_div t' p).symm
        have hlt : t' / p < Prv / p := by
          by_contra hge; have := Nat.mul_le_mul_left p (Nat.le_of_not_lt hge); omega
        have hle := Nat.mul_le_mul_left p (by omega : t' / p + 1 ≤ Prv / p)
        have : p * (t' / p + 1) = p * (t' / p) + p := by ring
        omega
      have ht_add_4pv_le : t + 1 + 4 * pv ≤ P := by
        have hm := Nat.mul_le_mul_left pv (by omega : t' + 4 ≤ Prv)
        have : pv * (t' + 4) = t + 1 + 4 * pv := by rw [ht1_eq]; ring
        omega
      by_cases h2t : 2 * t < P
      · have h2t'_lt : 2 * t' < Prv := by
          by_contra hge
          have hne : 2 * t' ≠ Prv := fun h => by have := h ▸ hPrv_mod; omega
          have hge1 : Prv + 1 ≤ 2 * t' := by omega
          have hm := Nat.mul_le_mul_left pv hge1
          have h1 : pv * (Prv + 1) = P + pv := by rw [hP_fac]; ring
          have h2 : pv * (2 * t') = 2 * t + 2 := by
            have : 2 * t + 2 = 2 * (t + 1) := by ring
            rw [this, ht1_eq]; ring
          omega
        have h2t'_le : 2 * t' + 2 ≤ Prv := by
          have hne1 : Prv ≠ 2 * t' + 1 := by
            intro h; have : (2 * t' + 1) % p = 3 := by rw [Nat.add_mod, h2t'_mod]; simp [Nat.mod_eq_of_lt (by omega : 3 < p)]
            rw [← h, hPrv_mod] at this; omega
          omega
        have h2t_add_pv : 2 * t + 2 + 2 * pv ≤ P := by
          have hm := Nat.mul_le_mul_left pv h2t'_le
          have h1 : pv * (2 * t' + 2) = 2 * t + 2 + 2 * pv := by
            have : 2 * t + 2 + 2 * pv = 2 * (t + 1) + 2 * pv := by ring
            rw [this, ht1_eq]; ring
          omega
        apply violates_blocks6 (e := e) (b0 := 2 * t + pv - 1) (b1 := t + pv - 1) (b2 := P - 2 - t)
          (b3 := P - 2 * t + pv - 1) (b4 := P - 2 - t + pv) (b5 := t + 2)
          hp.two_le hr he_pos he_le hd_pos
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp only [pack6]; omega)
        · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(2 * t + pv - 1) ↑(t + pv - 1) ↑(P - 2 - t)
              ↑(P - 2 * t + pv - 1) ↑(P - 2 - t + pv) ↑(t + 2) [ZMOD (P : ℤ) ^ 6 - 1]
          refine hrawQ0.trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
          simp only [pack6Z]
          zify [(by omega : 1 ≤ 2 * t + pv), (by omega : 1 ≤ t + pv), (by omega : t ≤ P - 2),
                (by omega : 2 ≤ P), (by omega : 2 * t ≤ P), (by omega : 1 ≤ P - 2 * t + pv)]
          ring
        · have hb0 : 2 * t + pv - 1 = (pv - 3) + pv * (2 * t') := by
            zify [(by omega : 1 ≤ 2 * t + pv), (by omega : 3 ≤ pv)]; linarith
          have hb1 : t + pv - 1 = (pv - 2) + pv * t' := by
            zify [(by omega : 1 ≤ t + pv), (by omega : 2 ≤ pv)]; linarith
          have hb2 : P - 2 - t = (pv - 1) + pv * (Prv - 1 - t') := by
            zify [(by omega : t ≤ P - 2), (by omega : 2 ≤ P), (by omega : 1 ≤ pv), (by omega : t' ≤ Prv - 1), (by omega : 1 ≤ Prv)]
            rw [hPz]; linarith
          have hb3 : P - 2 * t + pv - 1 = 1 + pv * (Prv + 1 - 2 * t') := by
            zify [(by omega : 2 * t ≤ P), (by omega : 1 ≤ P - 2 * t + pv), (by omega : 2 * t' ≤ Prv + 1)]
            rw [hPz]; linarith
          have hb4 : P - 2 - t + pv = (pv - 1) + pv * (Prv - t') := by
            zify [(by omega : t ≤ P - 2), (by omega : 2 ≤ P), (by omega : 1 ≤ pv), (by omega : t' ≤ Prv)]
            rw [hPz]; linarith
          have hb5 : t + 2 = 1 + pv * t' := by omega
          rw [hb0, hb1, hb4, hb2, hb3, hb5,
              digitSum_add_mul_pow hp.two_le v (pv - 3) (2 * t') (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 2) t' (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 1) (Prv - 1 - t') (by omega),
              digitSum_add_mul_pow hp.two_le v 1 (Prv + 1 - 2 * t') (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 1) (Prv - t') (by omega),
              digitSum_add_mul_pow hp.two_le v 1 t' (by omega),
              digitSum_pow_pred hp.two_le v,
              digitSum_pow_sub_small (c := 3) hp.two_le hv1 (by omega) (by omega),
              digitSum_pow_sub_small (c := 2) hp.two_le hv1 (by omega) (by omega),
              digitSum_one hp.two_le, hdig_e]
          have hp0 := digitSum_add_sub_pow_add_one hp.two_le (by omega : 1 ≤ r - v) (by omega) h2t'_lt (by omega) (by omega)
          have hp1 := digitSum_add_sub_pow_of_not_dvd hp.two_le ht'1 ht'r ht'ndvd
          have hp2 := digitSum_add_sub_pow_pred hp.two_le (r - v) t' ht'r
          dsimp only [P, pv, Prv] at *; omega
      · have h2t'_gt : Prv < 2 * t' := by
          apply Nat.lt_of_mul_lt_mul_left (a := pv)
          have h1 : pv * (2 * t') = 2 * t + 2 := by
            have : 2 * t + 2 = 2 * (t + 1) := by ring
            rw [this, ht1_eq]; ring
          omega
        have h2t'_ge : Prv + 2 ≤ 2 * t' := by
          have hne1 : 2 * t' ≠ Prv + 1 := by
            intro h; have : (Prv + 1) % p = 1 := by rw [Nat.add_mod, hPrv_mod]; simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
            rw [← h, h2t'_mod] at this; omega
          omega
        have h2t_ge : P + 2 * pv ≤ 2 * t + 2 := by
          have hm := Nat.mul_le_mul_left pv h2t'_ge
          have h1 : pv * (Prv + 2) = P + 2 * pv := by rw [hP_fac]; ring
          have h2 : pv * (2 * t') = 2 * t + 2 := by
            have : 2 * t + 2 = 2 * (t + 1) := by ring
            rw [this, ht1_eq]; ring
          omega
        have h2t_add_pv_lt : 2 * t + pv < 2 * P := by
          have hm := Nat.mul_le_mul_left pv (by omega : 2 * t' + 2 ≤ 2 * Prv)
          have h1 : pv * (2 * t' + 2) = 2 * t + 2 + 2 * pv := by
            have : 2 * t + 2 + 2 * pv = 2 * (t + 1) + 2 * pv := by ring
            rw [this, ht1_eq]; ring
          have h2 : pv * (2 * Prv) = 2 * P := by rw [hP_fac]; ring
          omega
        set u := 2 * t' - Prv
        have hu_mod : u % p = 2 := by
          set q := Prv / p
          have h1 : 2 * t' = u + p * q := by
            have hP_eq : Prv = p * q := (Nat.mul_div_cancel' (dvd_pow_self p (by omega))).symm
            have hPrvz : (Prv : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hP_eq
            simp only [u]; zify [(by omega : Prv ≤ 2 * t')]; rw [hPrvz]; ring
          have h2 : (2 * t') % p = u % p := by conv_lhs => rw [h1, Nat.add_mul_mod_self_left]
          omega
        apply violates_blocks6 (e := e) (b0 := 2 * t - P + pv - 1) (b1 := t + pv) (b2 := P - 2 - t)
          (b3 := 2 * P - 2 * t + pv - 1) (b4 := P - 3 - t + pv) (b5 := t + 2)
          hp.two_le hr he_pos he_le hd_pos
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp only [pack6]; omega)
        · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(2 * t - P + pv - 1) ↑(t + pv) ↑(P - 2 - t)
              ↑(2 * P - 2 * t + pv - 1) ↑(P - 3 - t + pv) ↑(t + 2) [ZMOD (P : ℤ) ^ 6 - 1]
          refine hrawQ0.trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
          simp only [pack6Z]
          zify [(by omega : P ≤ 2 * t), (by omega : t ≤ P - 3), (by omega : 2 * t ≤ 2 * P),
                (by omega : 1 ≤ 2 * t - P + pv), (by omega : 2 ≤ P), (by omega : 3 ≤ P),
                (by omega : 1 ≤ 2 * P - 2 * t + pv), (by omega : t ≤ P - 2)]
          ring
        · have hb0 : 2 * t - P + pv - 1 = (pv - 3) + pv * u := by
            simp only [u]
            zify [(by omega : P ≤ 2 * t), (by omega : 1 ≤ 2 * t - P + pv), (by omega : 3 ≤ pv), (by omega : Prv ≤ 2 * t')]
            rw [hPz]; linarith
          have hb1 : t + pv = (pv - 1) + pv * t' := by zify [(by omega : 1 ≤ pv)]; linarith
          have hb2 : P - 2 - t = (pv - 1) + pv * (Prv - 1 - t') := by
            zify [(by omega : t ≤ P - 2), (by omega : 2 ≤ P), (by omega : 1 ≤ pv), (by omega : t' ≤ Prv - 1), (by omega : 1 ≤ Prv)]
            rw [hPz]; linarith
          have hb3 : 2 * P - 2 * t + pv - 1 = 1 + pv * (Prv + 1 - u) := by
            simp only [u]
            zify [(by omega : 2 * t ≤ 2 * P), (by omega : 1 ≤ 2 * P - 2 * t + pv),
                  (by omega : 2 * t' - Prv ≤ Prv + 1), (by omega : Prv ≤ 2 * t')]
            rw [hPz]; linarith
          have hb4 : P - 3 - t + pv = (pv - 2) + pv * (Prv - t') := by
            zify [(by omega : t ≤ P - 3), (by omega : 3 ≤ P), (by omega : 2 ≤ pv), (by omega : t' ≤ Prv)]
            rw [hPz]; linarith
          have hb5 : t + 2 = 1 + pv * t' := by omega
          rw [hb0, hb1, hb2, hb3, hb4, hb5,
              digitSum_add_mul_pow hp.two_le v (pv - 3) u (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 1) t' (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 1) (Prv - 1 - t') (by omega),
              digitSum_add_mul_pow hp.two_le v 1 (Prv + 1 - u) (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 2) (Prv - t') (by omega),
              digitSum_add_mul_pow hp.two_le v 1 t' (by omega),
              digitSum_pow_pred hp.two_le v,
              digitSum_pow_sub_small (c := 3) hp.two_le hv1 (by omega) (by omega),
              digitSum_pow_sub_small (c := 2) hp.two_le hv1 (by omega) (by omega),
              digitSum_one hp.two_le, hdig_e]
          have hp0 := digitSum_add_sub_pow_add_one hp.two_le (by omega : 1 ≤ r - v) (by omega) (by omega : u < Prv) (by omega) (by omega)
          have hp1 := digitSum_add_sub_pow_of_not_dvd hp.two_le ht'1 ht'r ht'ndvd
          have hp2 := digitSum_add_sub_pow_pred hp.two_le (r - v) t' ht'r
          dsimp only [P, pv, Prv] at *; omega
  -- Case 4: p ∣ t -> write t = p^v * t'
  · have ht_dvd : p ∣ t := by
      have hmod_ne : t % p ≠ p - 1 := fun h => hC23 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h]; simp [Nat.sub_add_cancel hp.pos]))
      exact Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨v, t', hv1, hvr, ht'1, ht'r, ht'ndvd, ht_eq⟩ :=
      padic_val_extract hp.two_le r t hr (by omega) (by omega) ht_dvd
    set pv := p ^ v
    set Prv := p ^ (r - v)
    have hpv_ge : 5 ≤ pv := le_trans hp5 (by simpa using Nat.pow_le_pow_right hp.pos hv1)
    have hpv_lt : pv < P := Nat.pow_lt_pow_right (by omega) hvr
    have hP_fac : P = pv * Prv := by simp only [P, pv, Prv]; rw [← pow_add, Nat.add_sub_of_le (le_of_lt hvr)]
    have hPz : (P : ℤ) = (pv : ℤ) * (Prv : ℤ) := by exact_mod_cast hP_fac
    have htz : (t : ℤ) = (pv : ℤ) * (t' : ℤ) := by exact_mod_cast ht_eq
    have hPrv_ge : 5 ≤ Prv := le_trans hp5 (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ r - v))
    have ht'_mod0 : t' % p ≠ 0 := fun h => ht'ndvd (Nat.dvd_of_mod_eq_zero h)
    have ht_ge_pv : pv ≤ t := by rw [ht_eq]; exact Nat.le_mul_of_pos_right pv ht'1
    have ht_add_pv_le : t + pv ≤ P := by
      have hm := Nat.mul_le_mul_left pv (by omega : t' + 1 ≤ Prv)
      have : pv * (t' + 1) = t + pv := by rw [ht_eq]; ring
      omega
    have hv_pos : 4 ≤ v * (p - 1) := Nat.mul_le_mul hv1 (by omega : 4 ≤ p - 1)
    have hr_add : v * (p - 1) + (r - v) * (p - 1) = r * (p - 1) := by
      calc v * (p - 1) + (r - v) * (p - 1) = (v + (r - v)) * (p - 1) := by ring
        _ = r * (p - 1) := by rw [Nat.add_sub_of_le (le_of_lt hvr)]
    have hPrv_mod : Prv % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))
    have h2t_ne_P : 2 * t ≠ P := by
      intro h
      have h1' : pv * (2 * t') = 2 * t := by rw [ht_eq]; ring
      have h1 : 2 * t' = Prv :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < pv) (by omega : pv * (2 * t') = pv * Prv)
      have h2t' : p ∣ 2 * t' := h1 ▸ dvd_pow_self p (by omega)
      rcases hp.dvd_mul.mp h2t' with h2 | h'
      · have := Nat.le_of_dvd (by omega) h2; omega
      · exact ht'ndvd h'
    by_cases huseQ0 : t' % p = 1 ∧ 2 * t < P
    · -- Subcase 4c: t' % p = 1 and 2 * t < P -> Q_0(v)
      rcases huseQ0 with ⟨ht'1_mod, h2t_lt⟩
      have h2t'_lt : 2 * t' < Prv := by
        apply Nat.lt_of_mul_lt_mul_left (a := pv)
        have : pv * (2 * t') = 2 * t := by rw [ht_eq]; ring
        omega
      have h2t'_mod : (2 * t') % p = 2 := by rw [Nat.mul_mod, ht'1_mod]; simp [Nat.mod_eq_of_lt (by omega : 2 < p)]
      have h2t'_le : 2 * t' + 2 ≤ Prv := by
        have hne1 : Prv ≠ 2 * t' + 1 := by
          intro h; have : (2 * t' + 1) % p = 3 := by rw [Nat.add_mod, h2t'_mod]; simp [Nat.mod_eq_of_lt (by omega : 3 < p)]
          rw [← h, hPrv_mod] at this; omega
        omega
      have h2t_add_pv : 2 * t + 2 * pv ≤ P := by
        have hm := Nat.mul_le_mul_left pv h2t'_le
        have : pv * (2 * t' + 2) = 2 * t + 2 * pv := by rw [ht_eq]; ring
        omega
      set e := pack6 P pv 0 1 (pv - 2) 0 0
      have hdig_e : digitSum p e = v * (p - 1) + 1 := by
        simp only [e, pack6]
        rw [digitSum_blocks6 hp.two_le hpv_lt (by omega) (by omega) (by omega) (by omega) (by omega),
            digitSum_pow hp.two_le v, digitSum_zero, digitSum_one hp.two_le,
            digitSum_pow_sub_small hp.two_le hv1 (by omega) (by omega)]
        omega
      apply violates_blocks6 (e := e) (b0 := 2 * t + pv - 1) (b1 := t + pv - 1) (b2 := P - 2 - t)
        (b3 := P - 2 * t + pv - 1) (b4 := P - 2 - t + pv) (b5 := t + 2)
        hp.two_le hr (by simp only [e, pack6]; omega)
        (pack6_le (by omega) hpv_lt (by omega) (by omega) (by omega) (by omega) (by omega))
        hd_pos (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp only [pack6]; omega)
      · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(2 * t + pv - 1) ↑(t + pv - 1) ↑(P - 2 - t)
            ↑(P - 2 * t + pv - 1) ↑(P - 2 - t + pv) ↑(t + 2) [ZMOD (P : ℤ) ^ 6 - 1]
        have heZ : (e : ℤ) = ((pv : ℤ) - 1) * ((P : ℤ) ^ 3 + 1) + (1 + (P : ℤ) ^ 2 - (P : ℤ) ^ 3) := by
          simp only [e, pack6]; zify [(by omega : 1 ≤ pv), (by omega : 2 ≤ pv)]; ring
        have hbase : (1 + (P : ℤ) ^ 2 - (P : ℤ) ^ 3) * (d : ℤ) ≡
            pack6Z P (2 * (t : ℤ) - P) ((t : ℤ) + 1) ((P : ℤ) - 2 - t)
              ((P : ℤ) - 2 * t) ((P : ℤ) - 1 - t) ((t : ℤ) + 2) [ZMOD (P : ℤ) ^ 6 - 1] := by
          rw [sub_mul]
          have h3 : (P : ℤ) ^ 3 * (d : ℤ) ≡
              pack6Z P ((P : ℤ) - t) 0 ((t : ℤ) + 1) t 0 ((P : ℤ) - 1 - t) [ZMOD (P : ℤ) ^ 6 - 1] := by
            rw [hdZ]; exact pack6Z_mul_P3_modEq P t 0 ((P : ℤ) - 1 - t) ((P : ℤ) - t) 0 ((t : ℤ) + 1)
          refine (h1P2d.sub h3).trans (Int.modEq_iff_dvd.mpr ⟨1, ?_⟩)
          simp only [pack6Z]; ring
        rw [heZ, add_mul, mul_assoc]
        refine ((hP3d.mul_left ((pv : ℤ) - 1)).add hbase).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
        simp only [pack6Z]
        zify [(by omega : 1 ≤ 2 * t + pv), (by omega : 1 ≤ t + pv), (by omega : t ≤ P - 2),
              (by omega : 2 ≤ P), (by omega : 2 * t ≤ P), (by omega : 1 ≤ P - 2 * t + pv)]
        ring
      · have hb0 : 2 * t + pv - 1 = (pv - 1) + pv * (2 * t') := by zify [(by omega : 1 ≤ pv), (by omega : 1 ≤ 2 * t + pv)]; rw [htz]; ring
        have hb1 : t + pv - 1 = (pv - 1) + pv * t' := by zify [(by omega : 1 ≤ pv), (by omega : 1 ≤ t + pv)]; rw [htz]; ring
        have hb2 : P - 2 - t = (pv - 2) + pv * (Prv - 1 - t') := by
          zify [(by omega : t ≤ P - 2), (by omega : 2 ≤ P), (by omega : 2 ≤ pv), (by omega : t' ≤ Prv - 1), (by omega : 1 ≤ Prv)]
          rw [hPz, htz]; ring
        have hb3 : P - 2 * t + pv - 1 = (pv - 1) + pv * (Prv - 2 * t') := by
          zify [(by omega : 2 * t ≤ P), (by omega : 1 ≤ P - 2 * t + pv), (by omega : 1 ≤ pv), (by omega : 2 * t' ≤ Prv)]
          rw [hPz, htz]; ring
        have hb4 : P - 2 - t + pv = (pv - 2) + pv * (Prv - t') := by
          zify [(by omega : t ≤ P - 2), (by omega : 2 ≤ P), (by omega : 2 ≤ pv), (by omega : t' ≤ Prv)]
          rw [hPz, htz]; ring
        have hb5 : t + 2 = 2 + pv * t' := by rw [ht_eq]; ring
        rw [hb0, hb1, hb4, hb2, hb3, hb5,
            digitSum_add_mul_pow hp.two_le v (pv - 1) (2 * t') (by omega),
            digitSum_add_mul_pow hp.two_le v (pv - 1) t' (by omega),
            digitSum_add_mul_pow hp.two_le v (pv - 2) (Prv - 1 - t') (by omega),
            digitSum_add_mul_pow hp.two_le v (pv - 1) (Prv - 2 * t') (by omega),
            digitSum_add_mul_pow hp.two_le v (pv - 2) (Prv - t') (by omega),
            digitSum_add_mul_pow hp.two_le v 2 t' (by omega),
            digitSum_pow_pred hp.two_le v, digitSum_pow_sub_small hp.two_le hv1 (by omega) (by omega),
            digitSum_lt hp.two_le (by omega : 2 < p), hdig_e]
        have hndvd2 : ¬ p ∣ 2 * t' := by
          intro h; rcases hp.dvd_mul.mp h with h2 | h'
          · have := Nat.le_of_dvd (by omega) h2; omega
          · exact ht'ndvd h'
        have hp0 := digitSum_add_sub_pow_of_not_dvd hp.two_le (by omega) h2t'_lt hndvd2
        have hp1 := digitSum_add_sub_pow_of_not_dvd hp.two_le ht'1 ht'r ht'ndvd
        have hp2 := digitSum_add_sub_pow_pred hp.two_le (r - v) t' ht'r
        dsimp only [P, pv, Prv] at *; omega
    · -- Subcases 4a & 4b: e = K_0(v) = (pv, 0, 0, pv - 2, 1, 0)_P = (pv - 1) * (P^3 + 1) + (1 - P^3 + P^4)
      set e := pack6 P pv 0 0 (pv - 2) 1 0
      have he_pos : 1 ≤ e := by simp only [e, pack6]; omega
      have he_le : e ≤ P ^ 6 - 1 := pack6_le (by omega) hpv_lt (by omega) (by omega) (by omega) (by omega) (by omega)
      have hdig_e : digitSum p e = v * (p - 1) + 1 := by
        simp only [e, pack6]
        rw [digitSum_blocks6 hp.two_le hpv_lt (by omega) (by omega) (by omega) (by omega) (by omega),
            digitSum_pow hp.two_le v, digitSum_zero, digitSum_pow_sub_small hp.two_le hv1 (by omega) (by omega),
            digitSum_one hp.two_le]
        omega
      have hrawK0 : (e : ℤ) * (d : ℤ) ≡
          pack6Z P ((t : ℤ) + pv - 2) ((P : ℤ) - t + pv - 1) ((P : ℤ) - 2 - 2 * t)
            ((P : ℤ) - t + pv) ((t : ℤ) + pv - 1) (2 * (t : ℤ) + 2 - P)
          [ZMOD (P : ℤ) ^ 6 - 1] := by
        have heZ : (e : ℤ) = ((pv : ℤ) - 1) * ((P : ℤ) ^ 3 + 1) + (1 - (P : ℤ) ^ 3 + (P : ℤ) ^ 4) := by
          simp only [e, pack6]; zify [(by omega : 1 ≤ pv), (by omega : 2 ≤ pv)]; ring
        have hbase : (1 - (P : ℤ) ^ 3 + (P : ℤ) ^ 4) * (d : ℤ) ≡
            pack6Z P ((t : ℤ) - 1) ((P : ℤ) - t) ((P : ℤ) - 2 - 2 * t)
              ((P : ℤ) - t + 1) t (2 * (t : ℤ) + 2 - P) [ZMOD (P : ℤ) ^ 6 - 1] := by
          rw [hdZ, add_mul, sub_mul, one_mul]
          have h3 := pack6Z_mul_P3_modEq P t 0 ((P : ℤ) - 1 - t) ((P : ℤ) - t) 0 ((t : ℤ) + 1)
          have h4 := pack6Z_mul_P4_modEq P t 0 ((P : ℤ) - 1 - t) ((P : ℤ) - t) 0 ((t : ℤ) + 1)
          refine (((Int.ModEq.refl _).sub h3).add h4).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
          simp only [pack6Z]; ring
        rw [heZ, add_mul, mul_assoc]
        refine ((hP3d.mul_left ((pv : ℤ) - 1)).add hbase).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
        simp only [pack6Z]; ring
      by_cases h2t : 2 * t < P
      · -- Subcase 4a: 2 * t < P and t' % p ≠ 1 (so t' ≥ 2!)
        have ht'1_mod : t' % p ≠ 1 := fun h => huseQ0 ⟨h, h2t⟩
        have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
        have ht'2 : 2 ≤ t' := by
          by_contra h
          have ht'eq : t' = 1 := by omega
          rw [ht'eq] at ht'1_mod; exact ht'1_mod h1mod
        have ht_ge_2pv : 2 * pv ≤ t := by
          have := Nat.mul_le_mul_left pv ht'2; rw [← ht_eq] at this; linarith
        have h2t'_lt : 2 * t' < Prv := by
          apply Nat.lt_of_mul_lt_mul_left (a := pv)
          have : pv * (2 * t') = 2 * t := by rw [ht_eq]; ring
          omega
        have h2t_add_pv : 2 * t + pv ≤ P := by
          have hm := Nat.mul_le_mul_left pv (by omega : 2 * t' + 1 ≤ Prv)
          have : pv * (2 * t' + 1) = 2 * t + pv := by rw [ht_eq]; ring
          omega
        apply violates_blocks6 (e := e) (b0 := t + pv - 3) (b1 := P - t + pv - 1) (b2 := P - 2 - 2 * t)
          (b3 := P - t + pv) (b4 := t + pv - 1) (b5 := 2 * t + 2)
          hp.two_le hr he_pos he_le hd_pos
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp only [pack6]; omega)
        · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(t + pv - 3) ↑(P - t + pv - 1) ↑(P - 2 - 2 * t)
              ↑(P - t + pv) ↑(t + pv - 1) ↑(2 * t + 2) [ZMOD (P : ℤ) ^ 6 - 1]
          refine hrawK0.trans (Int.modEq_iff_dvd.mpr ⟨1, ?_⟩)
          simp only [pack6Z]
          zify [(by omega : 3 ≤ t + pv), (by omega : t ≤ P), (by omega : 1 ≤ P - t + pv),
                (by omega : 2 * t ≤ P - 2), (by omega : 2 ≤ P), (by omega : 1 ≤ t + pv)]
          ring
        · have hb0 : t + pv - 3 = (pv - 3) + pv * t' := by zify [(by omega : 3 ≤ pv), (by omega : 3 ≤ t + pv)]; rw [htz]; ring
          have hb1 : P - t + pv - 1 = (pv - 1) + pv * (Prv - t') := by
            zify [(by omega : t ≤ P), (by omega : 1 ≤ P - t + pv), (by omega : 1 ≤ pv), (by omega : t' ≤ Prv)]
            rw [hPz, htz]; ring
          have hb2 : P - 2 - 2 * t = (pv - 2) + pv * (Prv - 1 - 2 * t') := by
            zify [(by omega : 2 * t ≤ P - 2), (by omega : 2 ≤ P), (by omega : 2 ≤ pv), (by omega : 2 * t' ≤ Prv - 1), (by omega : 1 ≤ Prv)]
            rw [hPz, htz]; ring
          have hb3 : P - t + pv = pv * (Prv + 1 - t') := by
            zify [(by omega : t ≤ P), (by omega : t' ≤ Prv + 1)]
            rw [hPz, htz]; ring
          have hb4 : t + pv - 1 = (pv - 1) + pv * t' := by zify [(by omega : 1 ≤ pv), (by omega : 1 ≤ t + pv)]; rw [htz]; ring
          have hb5 : 2 * t + 2 = 2 + pv * (2 * t') := by rw [ht_eq]; ring
          rw [hb0, hb1, hb2, hb3, hb4, hb5,
              digitSum_add_mul_pow hp.two_le v (pv - 3) t' (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 1) (Prv - t') (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 2) (Prv - 1 - 2 * t') (by omega),
              digitSum_mul_pow hp.two_le v,
              digitSum_add_mul_pow hp.two_le v (pv - 1) t' (by omega),
              digitSum_add_mul_pow hp.two_le v 2 (2 * t') (by omega),
              digitSum_pow_pred hp.two_le v,
              digitSum_pow_sub_small (c := 3) hp.two_le hv1 (by omega) (by omega),
              digitSum_pow_sub_small (c := 2) hp.two_le hv1 (by omega) (by omega),
              digitSum_lt hp.two_le (by omega : 2 < p), hdig_e]
          have hp0 := digitSum_add_sub_pow_add_one hp.two_le (by omega : 1 ≤ r - v) ht'1 ht'r ht'_mod0 ht'1_mod
          have hp1 := digitSum_add_sub_pow_of_not_dvd hp.two_le ht'1 ht'r ht'ndvd
          have hp2 := digitSum_add_sub_pow_pred hp.two_le (r - v) (2 * t') h2t'_lt
          dsimp only [P, pv, Prv] at *; omega
      · -- Subcase 4b: 2 * t > P!
        have h2t_gt : P < 2 * t := by omega
        have h2t'_gt : Prv < 2 * t' := by
          apply Nat.lt_of_mul_lt_mul_left (a := pv)
          have : pv * (2 * t') = 2 * t := by rw [ht_eq]; ring
          omega
        have ht'_ge2 : 2 ≤ t' := by omega
        have ht_ge_2pv : 2 * pv ≤ t := by
          have := Nat.mul_le_mul_left pv ht'_ge2; rw [← ht_eq] at this; linarith
        have h2t_add_2pv : 2 * t + 2 * pv ≤ 2 * P := by
          have hm := Nat.mul_le_mul_left pv (by omega : 2 * t' + 2 ≤ 2 * Prv)
          have h1 : pv * (2 * t' + 2) = 2 * t + 2 * pv := by rw [ht_eq]; ring
          have h2 : pv * (2 * Prv) = 2 * P := by rw [hP_fac]; ring
          omega
        set u := 2 * t' - Prv
        have hu_lt : u < Prv := by omega
        apply violates_blocks6 (e := e) (b0 := t + pv - 2) (b1 := P - t + pv - 1) (b2 := 2 * P - 2 - 2 * t)
          (b3 := P - t + pv - 1) (b4 := t + pv - 1) (b5 := 2 * t + 2 - P)
          hp.two_le hr he_pos he_le hd_pos
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp only [pack6]; omega)
        · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(t + pv - 2) ↑(P - t + pv - 1) ↑(2 * P - 2 - 2 * t)
              ↑(P - t + pv - 1) ↑(t + pv - 1) ↑(2 * t + 2 - P) [ZMOD (P : ℤ) ^ 6 - 1]
          refine hrawK0.trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
          simp only [pack6Z]
          zify [(by omega : 2 * t ≤ 2 * P - 2), (by omega : 2 ≤ t + pv), (by omega : t ≤ P),
                (by omega : 1 ≤ P - t + pv), (by omega : 2 ≤ 2 * P), (by omega : 1 ≤ t + pv),
                (by omega : P ≤ 2 * t + 2)]
          ring
        · have hb0 : t + pv - 2 = (pv - 2) + pv * t' := by zify [(by omega : 2 ≤ pv), (by omega : 2 ≤ t + pv)]; rw [htz]; ring
          have hb1 : P - t + pv - 1 = (pv - 1) + pv * (Prv - t') := by
            zify [(by omega : t ≤ P), (by omega : 1 ≤ P - t + pv), (by omega : 1 ≤ pv), (by omega : t' ≤ Prv)]
            rw [hPz, htz]; ring
          have hb2 : 2 * P - 2 - 2 * t = (pv - 2) + pv * (Prv - 1 - u) := by
            simp only [u]
            zify [(by omega : 2 * t ≤ 2 * P - 2), (by omega : 2 ≤ 2 * P), (by omega : 2 ≤ pv),
                  (by omega : 2 * t' - Prv ≤ Prv - 1), (by omega : 1 ≤ Prv), (by omega : Prv ≤ 2 * t')]
            rw [hPz, htz]; ring
          have hb4 : t + pv - 1 = (pv - 1) + pv * t' := by zify [(by omega : 1 ≤ pv), (by omega : 1 ≤ t + pv)]; rw [htz]; ring
          have hb5 : 2 * t + 2 - P = 2 + pv * u := by
            simp only [u]
            zify [(by omega : P ≤ 2 * t + 2), (by omega : Prv ≤ 2 * t')]
            rw [hPz, htz]; ring
          rw [hb0, hb1, hb2, hb4, hb5,
              digitSum_add_mul_pow hp.two_le v (pv - 2) t' (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 1) (Prv - t') (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 2) (Prv - 1 - u) (by omega),
              digitSum_add_mul_pow hp.two_le v (pv - 1) t' (by omega),
              digitSum_add_mul_pow hp.two_le v 2 u (by omega),
              digitSum_pow_pred hp.two_le v, digitSum_pow_sub_small hp.two_le hv1 (by omega) (by omega),
              digitSum_lt hp.two_le (by omega : 2 < p), hdig_e]
          have hp0 := digitSum_add_sub_pow_of_not_dvd hp.two_le ht'1 ht'r ht'ndvd
          have hp2 := digitSum_add_sub_pow_pred hp.two_le (r - v) u hu_lt
          dsimp only [P, pv, Prv] at *; omega

/-! ## Section 3: Family 4 (`c = (1, 1, 1)`) Universal Sub-Theorems 1–3 (All `r ≥ 1`, `p ≥ 5`) -/

/-- **Family 4 Universal Sub-Theorem 1 (`v₀ = v₁ = 0`):**
If `¬ p ∣ d0` and `¬ p ∣ d1`, then `s_p(d) = 3r(p - 1) + 2`, so `e = 1` IMMEDIATELY violates
Stickelberger! (This alone completes Family 4 for `n = 6`, i.e., `r = 1`!) -/
theorem family4_v0_v1_zero {p r d0 d1 d2 : ℕ} (hp : 5 ≤ p) (hr : 1 ≤ r)
    (hd0_1 : 1 ≤ d0) (hd0_P : d0 < p ^ r) (hd1_1 : 1 ≤ d1) (hd1_P : d1 < p ^ r) (hd2_P : d2 < p ^ r)
    (hndvd0 : ¬ p ∣ d0) (hndvd1 : ¬ p ∣ d1) :
    ViolatesStickelberger p (6 * r) (pack6 (p ^ r) d0 d1 d2 (p ^ r - d0) (p ^ r - d1) (p ^ r - 1 - d2)) := by
  set P := p ^ r
  have hP : 5 ≤ P := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hr)
  set d := pack6 P d0 d1 d2 (P - d0) (P - d1) (P - 1 - d2)
  have hd_pos : 1 ≤ d := by simp only [d, pack6]; omega
  have hd_le : d ≤ p ^ (6 * r) - 1 := by
    rw [show p ^ (6 * r) = P ^ 6 by rw [mul_comm, pow_mul]]
    exact pack6_le (by omega) hd0_P hd1_P hd2_P (by omega) (by omega) (by omega)
  apply violatesStickelberger_of_digitSum_large (by omega) (by omega) hd_pos hd_le
  simp only [d, pack6]
  rw [digitSum_blocks6 (by omega) hd0_P hd1_P hd2_P (by omega) (by omega) (by omega)]
  have h0 := digitSum_add_sub_pow_of_not_dvd (by omega) hd0_1 hd0_P hndvd0
  have h1 := digitSum_add_sub_pow_of_not_dvd (by omega) hd1_1 hd1_P hndvd1
  have h2 := digitSum_add_sub_pow_pred (by omega) r d2 hd2_P
  have h6r : 6 * r * (p - 1) = 2 * (r * (p - 1) + r * (p - 1) + r * (p - 1)) := by ring
  dsimp only [P] at *; omega

/-- Helper congruence for `Op1(v) = (p^v - 1) * (P^3 + 1) + 1 = (p^v, 0, 0, p^v - 1, 0, 0)_P`
acting on Family 4 `d = (d0, d1, d2, P - d0, P - d1, P - 1 - d2)_P`. -/
lemma family4_op1_modEq {p r v d0 d1 d2 : ℕ} (hp : 5 ≤ p) (hr : 1 ≤ r) (hv : 1 ≤ v) (hvr : v < r)
    (hd0_P : d0 < p ^ r) (hd1_P : d1 < p ^ r) (hd2_P : d2 < p ^ r) :
    let P := p ^ r
    let pv := p ^ v
    ((pack6 P pv 0 0 (pv - 1) 0 0 : ℕ) : ℤ) *
      ((pack6 P d0 d1 d2 (P - d0) (P - d1) (P - 1 - d2) : ℕ) : ℤ) ≡
      pack6Z P ((d0 : ℤ) + pv - 1) ((d1 : ℤ) + pv - 1) d2
        ((P : ℤ) - d0 + pv - 1) ((P : ℤ) - d1 + pv - 1) ((P : ℤ) - 1 - d2)
      [ZMOD (P : ℤ) ^ 6 - 1] := by
  intro P pv
  have hP : 5 ≤ P := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hr)
  have hpv : 5 ≤ pv := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hv)
  have hdZ : ((pack6 P d0 d1 d2 (P - d0) (P - d1) (P - 1 - d2) : ℕ) : ℤ) =
      pack6Z P d0 d1 d2 ((P : ℤ) - d0) ((P : ℤ) - d1) ((P : ℤ) - 1 - d2) := by
    rw [pack6_cast]
    zify [(by omega : d0 ≤ P), (by omega : d1 ≤ P), (by omega : d2 ≤ P - 1), (by omega : 1 ≤ P)]
  have hP3d : ((P : ℤ) ^ 3 + 1) * ((pack6 P d0 d1 d2 (P - d0) (P - d1) (P - 1 - d2) : ℕ) : ℤ) ≡
      pack6Z P 1 1 0 1 1 0 [ZMOD (P : ℤ) ^ 6 - 1] := by
    rw [hdZ, add_mul, one_mul]
    refine ((pack6Z_mul_P3_modEq P d0 d1 d2 ((P : ℤ) - d0) ((P : ℤ) - d1) ((P : ℤ) - 1 - d2)).add
      (Int.ModEq.refl _)).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨-1, by simp only [pack6Z]; ring⟩
  have heZ : ((pack6 P pv 0 0 (pv - 1) 0 0 : ℕ) : ℤ) = ((pv : ℤ) - 1) * ((P : ℤ) ^ 3 + 1) + 1 := by
    simp only [pack6]; zify [(by omega : 1 ≤ pv)]; ring
  rw [heZ, add_mul, one_mul, mul_assoc]
  refine ((hP3d.mul_left ((pv : ℤ) - 1)).add (by rw [hdZ])).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
  simp only [pack6Z]; ring

/-- **Family 4 Universal Sub-Theorem 2 (Balanced Valuations `v₀, v₁ ≥ 1`, `max(v₀, v₁) ≤ 2 min(v₀, v₁)`):**
Taking `Op1(v_min) = (p^{v_min} - 1) (P^3 + 1) + 1` eliminates EVERY balanced-valuation point
for ALL `r ≥ 2` and ALL `p ≥ 5`! -/
theorem family4_op1_balanced {p r v0 v1 a b d2 : ℕ} (hp : 5 ≤ p) (hr : 1 ≤ r)
    (hv0_1 : 1 ≤ v0) (hv0_r : v0 < r) (hv1_1 : 1 ≤ v1) (hv1_r : v1 < r)
    (hbal : max v0 v1 ≤ 2 * min v0 v1)
    (ha1 : 1 ≤ a) (har : a < p ^ (r - v0)) (handvd : ¬ p ∣ a)
    (hb1 : 1 ≤ b) (hbr : b < p ^ (r - v1)) (hbndvd : ¬ p ∣ b)
    (hd2_P : d2 < p ^ r) :
    ViolatesStickelberger p (6 * r)
      (pack6 (p ^ r) (p ^ v0 * a) (p ^ v1 * b) d2
        (p ^ r - p ^ v0 * a) (p ^ r - p ^ v1 * b) (p ^ r - 1 - d2)) := by
  set P := p ^ r
  set vm := min v0 v1
  set pv := p ^ vm
  have hvm1 : 1 ≤ vm := le_min hv0_1 hv1_1
  have hvmr : vm < r := lt_of_le_of_lt (min_le_left _ _) hv0_r
  have hpv_lt : pv < P := Nat.pow_lt_pow_right (by omega) hvmr
  have hP : 5 ≤ P := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hr)
  have hpv : 5 ≤ pv := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hvm1)
  have hd0_lt : p ^ v0 * a < P := by
    have hfac : P = p ^ v0 * p ^ (r - v0) := by simp only [P]; rw [← pow_add, Nat.add_sub_of_le (le_of_lt hv0_r)]
    rw [hfac]; exact Nat.mul_lt_mul_of_pos_left har (pow_pos (by omega) v0)
  have hd1_lt : p ^ v1 * b < P := by
    have hfac : P = p ^ v1 * p ^ (r - v1) := by simp only [P]; rw [← pow_add, Nat.add_sub_of_le (le_of_lt hv1_r)]
    rw [hfac]; exact Nat.mul_lt_mul_of_pos_left hbr (pow_pos (by omega) v1)
  have hpv_le0 : pv ≤ p ^ v0 := Nat.pow_le_pow_right (by omega) (min_le_left _ _)
  have hpv_le1 : pv ≤ p ^ v1 := Nat.pow_le_pow_right (by omega) (min_le_right _ _)
  have hd0_ge : pv ≤ p ^ v0 * a := le_trans hpv_le0 (Nat.le_mul_of_pos_right _ ha1)
  have hd1_ge : pv ≤ p ^ v1 * b := le_trans hpv_le1 (Nat.le_mul_of_pos_right _ hb1)
  have hd0_hi : p ^ v0 * a + pv - 1 < P := by
    have hfac : P = p ^ v0 * p ^ (r - v0) := by simp only [P]; rw [← pow_add, Nat.add_sub_of_le (le_of_lt hv0_r)]
    have hm := Nat.mul_le_mul_left (p ^ v0) (by omega : a + 1 ≤ p ^ (r - v0))
    have : p ^ v0 * (a + 1) = p ^ v0 * a + p ^ v0 := by ring
    omega
  have hd1_hi : p ^ v1 * b + pv - 1 < P := by
    have hfac : P = p ^ v1 * p ^ (r - v1) := by simp only [P]; rw [← pow_add, Nat.add_sub_of_le (le_of_lt hv1_r)]
    have hm := Nat.mul_le_mul_left (p ^ v1) (by omega : b + 1 ≤ p ^ (r - v1))
    have : p ^ v1 * (b + 1) = p ^ v1 * b + p ^ v1 := by ring
    omega
  set e := pack6 P pv 0 0 (pv - 1) 0 0
  have hdig_e : digitSum p e = vm * (p - 1) + 1 := by
    simp only [e, pack6]
    rw [digitSum_blocks6 (by omega) hpv_lt (by omega) (by omega) (by omega) (by omega) (by omega),
        digitSum_pow (by omega) vm, digitSum_zero, digitSum_pow_pred (by omega) vm]
    omega
  apply violates_blocks6 (e := e)
    (b0 := p ^ v0 * a + pv - 1) (b1 := p ^ v1 * b + pv - 1) (b2 := d2)
    (b3 := P - p ^ v0 * a + pv - 1) (b4 := P - p ^ v1 * b + pv - 1) (b5 := P - 1 - d2)
    (by omega) hr (by simp only [e, pack6]; omega)
    (pack6_le (by omega) hpv_lt (by omega) (by omega) (by omega) (by omega) (by omega))
    (by simp only [pack6]; omega)
    hd0_hi hd1_hi hd2_P (by omega) (by omega) (by omega) (by simp only [pack6]; omega)
  · change (e : ℤ) * ((pack6 P (p ^ v0 * a) (p ^ v1 * b) d2 (P - p ^ v0 * a) (P - p ^ v1 * b) (P - 1 - d2) : ℕ) : ℤ) ≡
        pack6Z (P : ℤ) ↑(p ^ v0 * a + pv - 1) ↑(p ^ v1 * b + pv - 1) ↑d2
          ↑(P - p ^ v0 * a + pv - 1) ↑(P - p ^ v1 * b + pv - 1) ↑(P - 1 - d2) [ZMOD (P : ℤ) ^ 6 - 1]
    refine (family4_op1_modEq hp hr hvm1 hvmr hd0_lt hd1_lt hd2_P).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
    simp only [pack6Z, P, pv]
    zify [(by omega : 1 ≤ p ^ v0 * a + p ^ vm), (by omega : 1 ≤ p ^ v1 * b + p ^ vm),
          (by omega : p ^ v0 * a ≤ p ^ r), (by omega : p ^ v1 * b ≤ p ^ r),
          (by omega : 1 ≤ p ^ r - p ^ v0 * a + p ^ vm), (by omega : 1 ≤ p ^ r - p ^ v1 * b + p ^ vm),
          (by omega : d2 ≤ p ^ r - 1), (by omega : 1 ≤ p ^ r)]
    ring
  · -- Zero carries on bottom vm digits in blocks 0, 1, 3, 4!
    have hsplit0 : p ^ v0 * a = pv * (p ^ (v0 - vm) * a) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (min_le_left _ _)]
    have hsplit1 : p ^ v1 * b = pv * (p ^ (v1 - vm) * b) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (min_le_right _ _)]
    have hPsplit : P = pv * p ^ (r - vm) := by simp only [P, pv]; rw [← pow_add, Nat.add_sub_of_le (le_of_lt hvmr)]
    have hPsplitZ : (P : ℤ) = (pv : ℤ) * (p : ℤ) ^ (r - vm) := by exact_mod_cast hPsplit
    have hsplit0Z : (p : ℤ) ^ v0 * (a : ℤ) = (pv : ℤ) * ((p : ℤ) ^ (v0 - vm) * (a : ℤ)) := by exact_mod_cast hsplit0
    have hsplit1Z : (p : ℤ) ^ v1 * (b : ℤ) = (pv : ℤ) * ((p : ℤ) ^ (v1 - vm) * (b : ℤ)) := by exact_mod_cast hsplit1
    have h0_eq : p ^ v0 * a + pv - 1 = (pv - 1) + pv * (p ^ (v0 - vm) * a) := by
      rw [hsplit0]; zify [(by omega : 1 ≤ pv), (by omega : 1 ≤ pv * (p ^ (v0 - vm) * a) + pv)]; ring
    have h1_eq : p ^ v1 * b + pv - 1 = (pv - 1) + pv * (p ^ (v1 - vm) * b) := by
      rw [hsplit1]; zify [(by omega : 1 ≤ pv), (by omega : 1 ≤ pv * (p ^ (v1 - vm) * b) + pv)]; ring
    have h3_eq : P - p ^ v0 * a + pv - 1 = (pv - 1) + pv * (p ^ (r - vm) - p ^ (v0 - vm) * a) := by
      have hle : p ^ (v0 - vm) * a ≤ p ^ (r - vm) := by
        have := le_of_lt hd0_lt; rw [hPsplit, hsplit0] at this; exact Nat.le_of_mul_le_mul_left this (by omega)
      zify [(by omega : p ^ v0 * a ≤ P), (by omega : 1 ≤ P - p ^ v0 * a + pv), (by omega : 1 ≤ pv), hle]
      rw [hPsplitZ, hsplit0Z]; ring
    have h4_eq : P - p ^ v1 * b + pv - 1 = (pv - 1) + pv * (p ^ (r - vm) - p ^ (v1 - vm) * b) := by
      have hle : p ^ (v1 - vm) * b ≤ p ^ (r - vm) := by
        have := le_of_lt hd1_lt; rw [hPsplit, hsplit1] at this; exact Nat.le_of_mul_le_mul_left this (by omega)
      zify [(by omega : p ^ v1 * b ≤ P), (by omega : 1 ≤ P - p ^ v1 * b + pv), (by omega : 1 ≤ pv), hle]
      rw [hPsplitZ, hsplit1Z]; ring
    rw [h0_eq, h1_eq, h3_eq, h4_eq,
        digitSum_add_mul_pow (by omega) vm (pv - 1) _ (by omega),
        digitSum_add_mul_pow (by omega) vm (pv - 1) _ (by omega),
        digitSum_add_mul_pow (by omega) vm (pv - 1) _ (by omega),
        digitSum_add_mul_pow (by omega) vm (pv - 1) _ (by omega),
        digitSum_pow_pred (by omega) vm, hdig_e]
    have hp0 := digitSum_add_sub_pow_general (p := p) (r := r - vm) (v := v0 - vm) (t' := a)
      (by omega) (by omega) ha1 (by rwa [show r - vm - (v0 - vm) = r - v0 by omega]) handvd
    have hp1 := digitSum_add_sub_pow_general (p := p) (r := r - vm) (v := v1 - vm) (t' := b)
      (by omega) (by omega) hb1 (by rwa [show r - vm - (v1 - vm) = r - v1 by omega]) hbndvd
    have hp2 := digitSum_add_sub_pow_pred (by omega) r d2 hd2_P
    rw [show r - vm - (v0 - vm) = r - v0 by omega] at hp0
    rw [show r - vm - (v1 - vm) = r - v1 by omega] at hp1
    have hsum_v : v0 + v1 = min v0 v1 + max v0 v1 := (min_add_max v0 v1).symm
    have htot : (r - v0) * (p - 1) + (r - v1) * (p - 1) + 3 * vm * (p - 1) ≥ 2 * r * (p - 1) := by
      have h1 : (r - v0) + (r - v1) + 3 * vm ≥ 2 * r := by omega
      calc 2 * r * (p - 1) ≤ ((r - v0) + (r - v1) + 3 * vm) * (p - 1) := Nat.mul_le_mul_right _ h1
        _ = (r - v0) * (p - 1) + (r - v1) * (p - 1) + 3 * vm * (p - 1) := by ring
    have h3r : 3 * r * (p - 1) = 2 * r * (p - 1) + r * (p - 1) := by ring
    have h3vm : 3 * vm * (p - 1) = 3 * (vm * (p - 1)) := by ring
    dsimp only [P] at *; omega

/-- Helper: if `1 ≤ x < p^r`, `¬ p ∣ x`, and digit `v` (`1 ≤ v < r`) of `x` satisfies
`1 ≤ (x / p^v) % p ≤ p - 2`, then
`s_p(x + p^v - 1) + s_p(p^r - x + p^v - 1) = r * (p - 1) + 1`. -/
lemma digitSum_op1_interior_pair {p r v x : ℕ} (hp : 5 ≤ p) (hv : 1 ≤ v) (hvr : v < r)
    (hx1 : 1 ≤ x) (hxr : x < p ^ r) (hndvd : ¬ p ∣ x)
    (hlo : 1 ≤ (x / p ^ v) % p) (hhi : (x / p ^ v) % p ≤ p - 2) :
    x + p ^ v - 1 < p ^ r ∧
    p ^ r - x + p ^ v - 1 < p ^ r ∧
    digitSum p (x + p ^ v - 1) + digitSum p (p ^ r - x + p ^ v - 1) = r * (p - 1) + 1 := by
  set pv := p ^ v
  set lo := x % pv
  set xv := (x / pv) % p
  set hi := x / p ^ (v + 1)
  have hpv : 5 ≤ pv := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hv)
  have hp_rem : 1 ≤ p ^ (r - v - 1) := Nat.one_le_pow (r - v - 1) p (by omega)
  have hpow : p ^ r = pv * (p * p ^ (r - v - 1)) := by
    simp only [pv]; rw [← pow_succ', ← pow_add]; congr 1; omega
  have hlo_lt : lo < pv := Nat.mod_lt x (by omega)
  have hlo_pos : 1 ≤ lo := by
    by_contra h0
    have hlo0 : lo = 0 := by omega
    have hdvd_pv : pv ∣ x := Nat.dvd_of_mod_eq_zero hlo0
    exact hndvd (dvd_trans (dvd_pow_self p (by omega)) hdvd_pv)
  have hlo_ndvd : ¬ p ∣ lo := by
    intro h
    set q := x / pv
    have h1 : x = lo + p * (p ^ (v - 1) * q) := by
      have hdiv : x = lo + pv * q := (Nat.mod_add_div x pv).symm
      have hpowv : pv = p * p ^ (v - 1) := by simp only [pv]; conv_lhs => rw [← Nat.sub_add_cancel hv, pow_succ']
      rw [hdiv, hpowv, mul_assoc]
    exact hndvd (by rw [h1]; exact dvd_add h (dvd_mul_right p _))
  have hhi_lt : hi < p ^ (r - v - 1) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) (v + 1))]
    have : p ^ (r - v - 1) * p ^ (v + 1) = p ^ r := by rw [← pow_add]; congr 1; omega
    omega
  have hx_eq : x = lo + pv * (xv + p * hi) := by
    have h1 : x = lo + pv * (x / pv) := (Nat.mod_add_div x pv).symm
    have h2 : x / pv = xv + p * (x / pv / p) := (Nat.mod_add_div (x / pv) p).symm
    have h3 : x / pv / p = hi := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [h1, h2, h3]
  -- Now add pv - 1 to x (zero carry past digit v because xv + 1 < p!)
  have hx_add : x + pv - 1 = (lo - 1) + pv * ((xv + 1) + p * hi) := by
    have hxz : (x : ℤ) = (lo : ℤ) + (pv : ℤ) * ((xv : ℤ) + (p : ℤ) * (hi : ℤ)) := by exact_mod_cast hx_eq
    zify [(by omega : 1 ≤ x + pv), hlo_pos]; rw [hxz]; ring
  -- And p^r - x = (pv - lo) + pv * ((p - 1 - xv) + p * (p^(r-v-1) - 1 - hi)),
  -- so adding pv - 1 gives (pv - 1 - lo) + pv * ((p - xv) + p * (p^(r-v-1) - 1 - hi)) (zero carry because p - xv < p since xv ≥ 1!)
  have hc_add : p ^ r - x + pv - 1 =
      (pv - 1 - lo) + pv * ((p - xv) + p * (p ^ (r - v - 1) - 1 - hi)) := by
    zify [(by omega : x ≤ p ^ r), (by omega : 1 ≤ p ^ r - x + pv), (by omega : lo ≤ pv - 1),
          (by omega : 1 ≤ pv), (by omega : xv ≤ p), (by omega : hi ≤ p ^ (r - v - 1) - 1), hp_rem]
    have hxz : (x : ℤ) = (lo : ℤ) + (pv : ℤ) * ((xv : ℤ) + (p : ℤ) * (hi : ℤ)) := by exact_mod_cast hx_eq
    have hpowz : (p : ℤ) ^ r = (pv : ℤ) * ((p : ℤ) * (p : ℤ) ^ (r - v - 1)) := by exact_mod_cast hpow
    rw [hxz, hpowz]; ring
  have hx_add_lt : x + pv - 1 < p ^ r := by
    rw [hx_add, hpow]
    have h1 : (xv + 1) + p * hi < p * p ^ (r - v - 1) := by
      have hm := Nat.mul_le_mul_left p (by omega : hi + 1 ≤ p ^ (r - v - 1))
      have : p * (hi + 1) = p * hi + p := by ring
      omega
    have hm := Nat.mul_le_mul_left pv (by omega : (xv + 1) + p * hi + 1 ≤ p * p ^ (r - v - 1))
    have : pv * ((xv + 1) + p * hi + 1) = pv * ((xv + 1) + p * hi) + pv := by ring
    omega
  have hc_add_lt : p ^ r - x + pv - 1 < p ^ r := by
    rw [hc_add, hpow]
    have h1 : (p - xv) + p * (p ^ (r - v - 1) - 1 - hi) < p * p ^ (r - v - 1) := by
      have hle : (p ^ (r - v - 1) - 1 - hi) + 1 ≤ p ^ (r - v - 1) :=
        Nat.add_le_of_le_sub hp_rem (Nat.sub_le _ _)
      have hm := Nat.mul_le_mul_left p hle
      have : p * ((p ^ (r - v - 1) - 1 - hi) + 1) = p * (p ^ (r - v - 1) - 1 - hi) + p := by ring
      omega
    have hm := Nat.mul_le_mul_left pv (by omega : (p - xv) + p * (p ^ (r - v - 1) - 1 - hi) + 1 ≤ p * p ^ (r - v - 1))
    have : pv * ((p - xv) + p * (p ^ (r - v - 1) - 1 - hi) + 1) =
        pv * ((p - xv) + p * (p ^ (r - v - 1) - 1 - hi)) + pv := by ring
    omega
  refine ⟨hx_add_lt, hc_add_lt, ?_⟩
  rw [hx_add, hc_add,
      digitSum_add_mul_pow (by omega) v (lo - 1) _ (by omega),
      digitSum_add_mul_pow (by omega) v (pv - 1 - lo) _ (by omega),
      digitSum_add_mul (by omega) (by omega),
      digitSum_add_mul (by omega) (by omega)]
  have hsum_lo := digitSum_add_sub_pow_pred (by omega) v lo hlo_lt
  have hsub1 := digitSum_sub_one_of_not_dvd (by omega) hlo_pos hlo_ndvd
  have hsum_hi := digitSum_add_sub_pow_pred (by omega) (r - v - 1) hi hhi_lt
  have hmul_r : v * (p - 1) + (p - 1) + (r - v - 1) * (p - 1) = r * (p - 1) := by
    calc v * (p - 1) + (p - 1) + (r - v - 1) * (p - 1)
        = (v + 1 + (r - v - 1)) * (p - 1) := by ring
      _ = r * (p - 1) := by congr 1; omega
  dsimp only [pv] at *; omega

/-- **Family 4 Universal Sub-Theorem 3 (`v₀ ≥ 1, v₁ = 0` with `1 ≤ d_{1, v₀} ≤ p - 2`, and symmetric):**
Taking `Op1(v)` eliminates every mixed-valuation point whose other block has an interior digit
at position `v`, for ALL `r ≥ 2` and ALL `p ≥ 5`! -/
theorem family4_op1_interior_digit {p r v d0 d1 d2 : ℕ} (hp : 5 ≤ p) (hr : 1 ≤ r)
    (hv1 : 1 ≤ v) (hvr : v < r)
    (hd0_1 : 1 ≤ d0) (hd0_P : d0 < p ^ r) (hd1_1 : 1 ≤ d1) (hd1_P : d1 < p ^ r) (hd2_P : d2 < p ^ r)
    (hcase :
      ((p ^ v ∣ d0 ∧ ¬ p ^ (v + 1) ∣ d0) ∧ ¬ p ∣ d1 ∧ 1 ≤ (d1 / p ^ v) % p ∧ (d1 / p ^ v) % p ≤ p - 2) ∨
      ((p ^ v ∣ d1 ∧ ¬ p ^ (v + 1) ∣ d1) ∧ ¬ p ∣ d0 ∧ 1 ≤ (d0 / p ^ v) % p ∧ (d0 / p ^ v) % p ≤ p - 2)) :
    ViolatesStickelberger p (6 * r)
      (pack6 (p ^ r) d0 d1 d2 (p ^ r - d0) (p ^ r - d1) (p ^ r - 1 - d2)) := by
  set P := p ^ r
  set pv := p ^ v
  have hP : 5 ≤ P := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hr)
  have hpv : 5 ≤ pv := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hv1)
  have hpv_lt : pv < P := Nat.pow_lt_pow_right (by omega) hvr
  have hPsplit : P = pv * p ^ (r - v) := by simp only [P, pv]; rw [← pow_add, Nat.add_sub_of_le (le_of_lt hvr)]
  have hPsplitZ : (P : ℤ) = (pv : ℤ) * (p : ℤ) ^ (r - v) := by exact_mod_cast hPsplit
  set e := pack6 P pv 0 0 (pv - 1) 0 0
  have hdig_e : digitSum p e = v * (p - 1) + 1 := by
    simp only [e, pack6]
    rw [digitSum_blocks6 (by omega) hpv_lt (by omega) (by omega) (by omega) (by omega) (by omega),
        digitSum_pow (by omega) v, digitSum_zero, digitSum_pow_pred (by omega) v]
    omega
  -- Helper for the `p^v ∥ x` pair: `s_p(x + pv - 1) + s_p(P - x + pv - 1) = (r + v) * (p - 1) + 1`!
  have hval_pair : ∀ x : ℕ, 1 ≤ x → x < P → p ^ v ∣ x → ¬ p ^ (v + 1) ∣ x →
      x + pv - 1 < P ∧ P - x + pv - 1 < P ∧
      digitSum p (x + pv - 1) + digitSum p (P - x + pv - 1) = (r + v) * (p - 1) + 1 := by
    intro x hx1 hxP hdv hndv1
    rcases hdv with ⟨a, rfl⟩
    change 1 ≤ pv * a at hx1
    have ha1 : 1 ≤ a := Nat.pos_of_mul_pos_left (by omega : 0 < pv * a)
    have har : a < p ^ (r - v) := by rw [hPsplit] at hxP; exact Nat.lt_of_mul_lt_mul_left hxP
    have handvd : ¬ p ∣ a := by
      intro h; rcases h with ⟨q, rfl⟩
      apply hndv1; exact ⟨q, by rw [pow_succ]; ring⟩
    have h1 : pv * a + pv - 1 < P := by
      have hm := Nat.mul_le_mul_left pv (by omega : a + 1 ≤ p ^ (r - v))
      have : pv * (a + 1) = pv * a + pv := by ring
      omega
    have h2 : P - pv * a + pv - 1 < P := by
      have hm : pv ≤ pv * a := Nat.le_mul_of_pos_right pv ha1
      omega
    refine ⟨h1, h2, ?_⟩
    have heq1 : pv * a + pv - 1 = (pv - 1) + pv * a := by zify [(by omega : 1 ≤ pv), (by omega : 1 ≤ pv * a + pv)]; ring
    have heq2 : P - pv * a + pv - 1 = (pv - 1) + pv * (p ^ (r - v) - a) := by
      zify [(by omega : pv * a ≤ P), (by omega : 1 ≤ P - pv * a + pv), (by omega : 1 ≤ pv), (by omega : a ≤ p ^ (r - v))]
      rw [hPsplitZ]; ring
    rw [heq1, heq2,
        digitSum_add_mul_pow (by omega) v (pv - 1) a (by omega),
        digitSum_add_mul_pow (by omega) v (pv - 1) (p ^ (r - v) - a) (by omega),
        digitSum_pow_pred (by omega) v]
    have hpair := digitSum_add_sub_pow_of_not_dvd (by omega) ha1 har handvd
    have hr_add : v * (p - 1) + (r - v) * (p - 1) = r * (p - 1) := by
      calc v * (p - 1) + (r - v) * (p - 1) = (v + (r - v)) * (p - 1) := by ring
        _ = r * (p - 1) := by rw [Nat.add_sub_of_le (le_of_lt hvr)]
    have hrv : (r + v) * (p - 1) = r * (p - 1) + v * (p - 1) := by ring
    omega
  have hpair_both : d0 + pv - 1 < P ∧ P - d0 + pv - 1 < P ∧
      d1 + pv - 1 < P ∧ P - d1 + pv - 1 < P ∧
      digitSum p (d0 + pv - 1) + digitSum p (P - d0 + pv - 1) +
        (digitSum p (d1 + pv - 1) + digitSum p (P - d1 + pv - 1)) =
      (r + v) * (p - 1) + r * (p - 1) + 2 := by
    rcases hcase with ⟨⟨h0a, h0b⟩, h1a, h1b, h1c⟩ | ⟨⟨h1a, h1b⟩, h0a, h0b, h0c⟩
    · have h0 := hval_pair d0 hd0_1 hd0_P h0a h0b
      have h1 := digitSum_op1_interior_pair hp hv1 hvr hd1_1 hd1_P h1a h1b h1c
      exact ⟨h0.1, h0.2.1, h1.1, h1.2.1, by dsimp only [P, pv] at h0 h1 ⊢; omega⟩
    · have h0 := digitSum_op1_interior_pair hp hv1 hvr hd0_1 hd0_P h0a h0b h0c
      have h1 := hval_pair d1 hd1_1 hd1_P h1a h1b
      exact ⟨h0.1, h0.2.1, h1.1, h1.2.1, by dsimp only [P, pv] at h0 h1 ⊢; omega⟩
  apply violates_blocks6 (e := e)
    (b0 := d0 + pv - 1) (b1 := d1 + pv - 1) (b2 := d2)
    (b3 := P - d0 + pv - 1) (b4 := P - d1 + pv - 1) (b5 := P - 1 - d2)
    (by omega) hr (by simp only [e, pack6]; omega)
    (pack6_le (by omega) hpv_lt (by omega) (by omega) (by omega) (by omega) (by omega))
    (by simp only [pack6]; omega)
    hpair_both.1 hpair_both.2.2.1 hd2_P hpair_both.2.1 hpair_both.2.2.2.1 (by omega)
    (by simp only [pack6]; omega)
  · change (e : ℤ) * ((pack6 P d0 d1 d2 (P - d0) (P - d1) (P - 1 - d2) : ℕ) : ℤ) ≡
        pack6Z (P : ℤ) ↑(d0 + pv - 1) ↑(d1 + pv - 1) ↑d2
          ↑(P - d0 + pv - 1) ↑(P - d1 + pv - 1) ↑(P - 1 - d2) [ZMOD (P : ℤ) ^ 6 - 1]
    refine (family4_op1_modEq hp hr hv1 hvr hd0_P hd1_P hd2_P).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
    simp only [pack6Z, P, pv]
    zify [(by omega : 1 ≤ d0 + p ^ v), (by omega : 1 ≤ d1 + p ^ v),
          (by omega : d0 ≤ p ^ r), (by omega : d1 ≤ p ^ r),
          (by omega : 1 ≤ p ^ r - d0 + p ^ v), (by omega : 1 ≤ p ^ r - d1 + p ^ v),
          (by omega : d2 ≤ p ^ r - 1), (by omega : 1 ≤ p ^ r)]
    ring
  · have hp2 := digitSum_add_sub_pow_pred (by omega) r d2 hd2_P
    rw [hdig_e]
    have hsum := hpair_both.2.2.2.2
    have h3r : 3 * r * (p - 1) = 3 * (r * (p - 1)) := by ring
    have hrv : (r + v) * (p - 1) = r * (p - 1) + v * (p - 1) := by ring
    dsimp only [P] at *; omega

end DembowskiOstromPlanar

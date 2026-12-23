import DembowskiOstromPlanar.BasePFamilies

/-!
# Theorem 3: Complete Classification of Planar Monomials over `F_{p^6}` and `F_{p^{12}}` (`p > 5`)

This module proves:
1. `family4_n6_violates`: 1-line closure of Family 4 for `n = 6` (`r = 1`, `P = p`).
2. `family4_n12_violates`: Complete, zero-gap proof of Family 4 for `n = 12` (`r = 2`, `P = p²`,
   ALL primes `p ≥ 5`):
   - `{1, Op1(1)}` reduces to Mode 0 (`d0 ∈ [1, p-1], d1 = b*p`) and Mode 1 (`d0 = a*p, d1 = P - p + b0`).
   - `1 + P²` eliminates EVERY point of Mode 0 and Mode 1 except exactly 6 one-parameter lines.
   - Exact 12-digit closed-form witnesses eliminate Lines 1–6 for ALL `p ≥ 5`.
3. `classification_n6_arithmetic` & `classification_n12_arithmetic`: Complete arithmetic
   classifications for `n = 6` and `n = 12` combining Case A (`beierle_beyne_caseA_even`),
   CRT (`crt_reduction_3_mul_pow2`), and Families 1–4.
-/

namespace DembowskiOstromPlanar

/-! ## Section 1: 12-Digit Packing and Cyclic Shift Algebra mod `p^12 - 1` -/

/-- Pack 12 base-`p` digits into a natural number. -/
def pack12 (p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ) : ℕ :=
  a0 + a1 * p + a2 * p ^ 2 + a3 * p ^ 3 + a4 * p ^ 4 + a5 * p ^ 5 +
  a6 * p ^ 6 + a7 * p ^ 7 + a8 * p ^ 8 + a9 * p ^ 9 + a10 * p ^ 10 + a11 * p ^ 11

/-- Integer version of `pack12` for clean modular arithmetic mod `p^12 - 1`. -/
def pack12Z (p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℤ) : ℤ :=
  a0 + a1 * p + a2 * p ^ 2 + a3 * p ^ 3 + a4 * p ^ 4 + a5 * p ^ 5 +
  a6 * p ^ 6 + a7 * p ^ 7 + a8 * p ^ 8 + a9 * p ^ 9 + a10 * p ^ 10 + a11 * p ^ 11

lemma pack12_cast (p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ) :
    (pack12 p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℤ) =
    pack12Z p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 := by
  simp only [pack12, pack12Z]; push_cast; ring

lemma pack12_le {p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ} (hp : 2 ≤ p)
    (h0 : a0 < p) (h1 : a1 < p) (h2 : a2 < p) (h3 : a3 < p)
    (h4 : a4 < p) (h5 : a5 < p) (h6 : a6 < p) (h7 : a7 < p)
    (h8 : a8 < p) (h9 : a9 < p) (h10 : a10 < p) (h11 : a11 < p) :
    pack12 p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ≤ p ^ 12 - 1 := by
  have hmax : pack12 p (p - 1) (p - 1) (p - 1) (p - 1) (p - 1) (p - 1)
      (p - 1) (p - 1) (p - 1) (p - 1) (p - 1) (p - 1) = p ^ 12 - 1 := by
    have hp12 : 1 ≤ p ^ 12 := Nat.one_le_pow 12 p (by omega)
    simp only [pack12]; zify [hp12, (by omega : 1 ≤ p)]; ring
  have hle : pack12 p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ≤
      pack12 p (p - 1) (p - 1) (p - 1) (p - 1) (p - 1) (p - 1)
        (p - 1) (p - 1) (p - 1) (p - 1) (p - 1) (p - 1) := by
    simp only [pack12]
    have m1 := Nat.mul_le_mul_right p (by omega : a1 ≤ p - 1)
    have m2 := Nat.mul_le_mul_right (p ^ 2) (by omega : a2 ≤ p - 1)
    have m3 := Nat.mul_le_mul_right (p ^ 3) (by omega : a3 ≤ p - 1)
    have m4 := Nat.mul_le_mul_right (p ^ 4) (by omega : a4 ≤ p - 1)
    have m5 := Nat.mul_le_mul_right (p ^ 5) (by omega : a5 ≤ p - 1)
    have m6 := Nat.mul_le_mul_right (p ^ 6) (by omega : a6 ≤ p - 1)
    have m7 := Nat.mul_le_mul_right (p ^ 7) (by omega : a7 ≤ p - 1)
    have m8 := Nat.mul_le_mul_right (p ^ 8) (by omega : a8 ≤ p - 1)
    have m9 := Nat.mul_le_mul_right (p ^ 9) (by omega : a9 ≤ p - 1)
    have m10 := Nat.mul_le_mul_right (p ^ 10) (by omega : a10 ≤ p - 1)
    have m11 := Nat.mul_le_mul_right (p ^ 11) (by omega : a11 ≤ p - 1)
    omega
  omega

lemma pack12Z_mul_p2_modEq (p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℤ) :
    p ^ 2 * pack12Z p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ≡
    pack12Z p a10 a11 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 [ZMOD p ^ 12 - 1] :=
  Int.modEq_iff_dvd.mpr ⟨-(a10 + a11 * p), by simp only [pack12Z]; ring⟩

lemma pack12Z_mul_p3_modEq (p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℤ) :
    p ^ 3 * pack12Z p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ≡
    pack12Z p a9 a10 a11 a0 a1 a2 a3 a4 a5 a6 a7 a8 [ZMOD p ^ 12 - 1] :=
  Int.modEq_iff_dvd.mpr ⟨-(a9 + a10 * p + a11 * p ^ 2), by simp only [pack12Z]; ring⟩

lemma pack12Z_mul_p5_modEq (p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℤ) :
    p ^ 5 * pack12Z p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ≡
    pack12Z p a7 a8 a9 a10 a11 a0 a1 a2 a3 a4 a5 a6 [ZMOD p ^ 12 - 1] :=
  Int.modEq_iff_dvd.mpr ⟨-(a7 + a8 * p + a9 * p ^ 2 + a10 * p ^ 3 + a11 * p ^ 4),
    by simp only [pack12Z]; ring⟩

/-- Reusable 12-digit violation helper for `n = 12`. -/
lemma violates_digits12 {p e d a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ}
    (hp : 5 ≤ p) (he1 : 1 ≤ e) (he2 : e ≤ p ^ 12 - 1) (hd1 : 1 ≤ d)
    (h0 : a0 < p) (h1 : a1 < p) (h2 : a2 < p) (h3 : a3 < p)
    (h4 : a4 < p) (h5 : a5 < p) (h6 : a6 < p) (h7 : a7 < p)
    (h8 : a8 < p) (h9 : a9 < p) (h10 : a10 < p) (h11 : a11 < p)
    (hpos : 1 ≤ pack12 p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
    (hmod : (e : ℤ) * (d : ℤ) ≡
      pack12Z p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 [ZMOD (p : ℤ) ^ 12 - 1])
    (hgt : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 >
      digitSum p e + 6 * (p - 1)) :
    ViolatesStickelberger p 12 d := by
  have hp12 : 1 ≤ p ^ 12 := Nat.one_le_pow 12 p (by omega)
  have hle := pack12_le (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine ⟨e, he1, he2, ?_⟩
  have hstar : starOp p 12 e d = pack12 p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 := by
    apply starOp_eq_of_int_modEq (by omega) (by omega) he1 hd1 hpos hle
    rw [pack12_cast]
    have hqm1 : ((p ^ 12 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 12 - 1 := by zify [hp12]
    rw [hqm1]; exact hmod
  rw [hstar, pack12, digitSum_blocks12 (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11]
  omega

/-- Helper: `(1 + p^s)` digit sum is `2` for `1 ≤ s`, and `1 + p^s ≤ p^12 - 1` for `s ≤ 11`. -/
lemma digitSum_one_add_pow {p s : ℕ} (hp : 5 ≤ p) (hs1 : 1 ≤ s) :
    digitSum p (1 + p ^ s) = 2 := by
  have h1 : 1 < p ^ s := by
    calc 1 < p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) hs1
  rw [show 1 + p ^ s = 1 + p ^ s * 1 by ring,
      digitSum_add_mul_pow (by omega) s 1 1 h1, digitSum_one (by omega)]

lemma one_add_pow_le_pow12_sub_one {p s : ℕ} (hp : 5 ≤ p) (hs : s ≤ 11) :
    1 + p ^ s ≤ p ^ 12 - 1 := by
  have h1 : p ^ s ≤ p ^ 11 := Nat.pow_le_pow_right (by omega) hs
  have h2 : p ^ 12 = p * p ^ 11 := pow_succ' p 11
  have h3 : 5 * p ^ 11 ≤ p ^ 12 := by rw [h2]; exact Nat.mul_le_mul_right _ hp
  have h4 : 1 ≤ p ^ 11 := Nat.one_le_pow 11 p (by omega)
  omega

/-! ## Section 2: Family 4 Complete for `n = 6` (`r = 1`) -/

/-- **Family 4 for `n = 6` (`r = 1`, `P = p`):** 1-line corollary of `family4_v0_v1_zero`! -/
theorem family4_n6_violates {p d0 d1 d2 : ℕ} (hp : 5 ≤ p)
    (hd0_1 : 1 ≤ d0) (hd0_p : d0 < p) (hd1_1 : 1 ≤ d1) (hd1_p : d1 < p) (hd2_p : d2 < p) :
    ViolatesStickelberger p 6 (pack6 p d0 d1 d2 (p - d0) (p - d1) (p - 1 - d2)) := by
  have hndvd0 : ¬ p ∣ d0 := Nat.not_dvd_of_pos_of_lt hd0_1 hd0_p
  have hndvd1 : ¬ p ∣ d1 := Nat.not_dvd_of_pos_of_lt hd1_1 hd1_p
  simpa only [pow_one] using
    family4_v0_v1_zero (p := p) (r := 1) hp le_rfl
      hd0_1 (by simpa using hd0_p) hd1_1 (by simpa using hd1_p) (by simpa using hd2_p)
      hndvd0 hndvd1

/-! ## Section 3: Family 4 Complete for `n = 12` (`r = 2`, `P = p²`, ALL Primes `p ≥ 5`) -/

set_option maxHeartbeats 800000 in
/-- **Family 4 for `n = 12` (`r = 2`, `P = p²`, ALL Primes `p ≥ 5`):**
Every Family 4 exponent `d = (d0, d1, d2, P - d0, P - d1, P - 1 - d2)_P` with
`d2 = d1 - d0 - ε` (`ε ∈ {0, 2}`) violates Stickelberger's degree bound! -/
theorem family4_n12_violates {p d0 d1 d2 : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd0_1 : 1 ≤ d0) (hd0_P : d0 < p ^ 2) (hd1_1 : 1 ≤ d1) (hd1_P : d1 < p ^ 2)
    (hd2_P : d2 < p ^ 2) (heps : d2 + d0 = d1 ∨ d2 + d0 + 2 = d1) :
    ViolatesStickelberger p 12
      (pack6 (p ^ 2) d0 d1 d2 (p ^ 2 - d0) (p ^ 2 - d1) (p ^ 2 - 1 - d2)) := by
  set P := p ^ 2
  have hP_sq_nat : P = p * p := sq p
  have hP : 25 ≤ P := by rw [hP_sq_nat]; exact Nat.mul_le_mul hp5 hp5
  have h5p_le_P : 5 * p ≤ P := by rw [hP_sq_nat]; exact Nat.mul_le_mul_right p hp5
  have hp_lt_P : p < P := by omega
  set d := pack6 P d0 d1 d2 (P - d0) (P - d1) (P - 1 - d2)
  have hd_pos : 1 ≤ d := by simp only [d, pack6]; omega
  have hp_odd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  -- Step 1: If ¬ p ∣ d0 ∧ ¬ p ∣ d1 -> e = 1 wins!
  by_cases h00 : ¬ p ∣ d0 ∧ ¬ p ∣ d1
  · exact family4_v0_v1_zero (p := p) (r := 2) hp5 (by omega)
      hd0_1 hd0_P hd1_1 hd1_P hd2_P h00.1 h00.2
  -- Step 2: If p ∣ d0 ∧ p ∣ d1 -> Op1(1) wins via Universal Sub-Theorem 2 (`v0 = v1 = 1`)!
  by_cases h11 : p ∣ d0 ∧ p ∣ d1
  · rcases h11.1 with ⟨a, ha⟩
    rcases h11.2 with ⟨b, hb⟩
    have ha1 : 1 ≤ a := Nat.pos_of_mul_pos_left (by omega : 0 < p * a)
    have hap : a < p := by rw [ha, hP_sq_nat] at hd0_P; exact Nat.lt_of_mul_lt_mul_left hd0_P
    have hb1 : 1 ≤ b := Nat.pos_of_mul_pos_left (by omega : 0 < p * b)
    have hbp : b < p := by rw [hb, hP_sq_nat] at hd1_P; exact Nat.lt_of_mul_lt_mul_left hd1_P
    have handvd : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt ha1 hap
    have hbndvd : ¬ p ∣ b := Nat.not_dvd_of_pos_of_lt hb1 hbp
    have h := family4_op1_balanced (p := p) (r := 2) (v0 := 1) (v1 := 1) (a := a) (b := b) (d2 := d2)
      hp5 (by omega) le_rfl (by omega) le_rfl (by omega) (by decide)
      ha1 (by simpa using hap) handvd hb1 (by simpa using hbp) hbndvd hd2_P
    simpa only [pow_one, ← ha, ← hb] using h
  -- Shared congruence for (P^3 + 1) * d ≡ pack6Z P 1 1 0 1 1 0 [ZMOD p^12 - 1]
  have hdZ : (d : ℤ) = pack6Z P d0 d1 d2 ((P : ℤ) - d0) ((P : ℤ) - d1) ((P : ℤ) - 1 - d2) := by
    rw [pack6_cast]
    zify [(by omega : d0 ≤ P), (by omega : d1 ≤ P), (by omega : d2 ≤ P - 1), (by omega : 1 ≤ P)]
  have hP3d : ((P : ℤ) ^ 3 + 1) * (d : ℤ) ≡ pack6Z P 1 1 0 1 1 0 [ZMOD (P : ℤ) ^ 6 - 1] := by
    rw [hdZ, add_mul, one_mul]
    refine ((pack6Z_mul_P3_modEq P d0 d1 d2 ((P : ℤ) - d0) ((P : ℤ) - d1) ((P : ℤ) - 1 - d2)).add
      (Int.ModEq.refl _)).trans (Int.modEq_iff_dvd.mpr ⟨-1, by simp only [pack6Z]; ring⟩)
  -- Shared helper for `(1 + P^2) * d` outside the 6 lines!
  have h1P2_killer : ∀ eps : ℕ, (eps = 0 ∨ eps = 2) → d2 + d0 + eps = d1 →
      2 ≤ d1 - d0 → d1 - d0 ≤ P - 1 →
      (d1 - d0) % p ≠ 0 → (d1 - d0) % p ≠ 1 →
      1 ≤ d0 + eps - 1 → d0 + eps - 1 < P → (d0 + eps - 1) % p ≠ 0 →
      1 ≤ d1 + 1 - eps → d1 + 1 - eps < P → (d1 + 1 - eps) % p ≠ 0 →
      ViolatesStickelberger p 12 d := by
    intro eps heps_v hrel hdiff_lo hdiff_hi hdm0 hdm1 hB1_lo hB1_hi hB1_m hB2_lo hB2_hi hB2_m
    set e := pack6 P 1 0 1 0 0 0
    have hdig_e : digitSum p e = 2 := by
      simp only [e, pack6]
      rw [digitSum_blocks6 hp.two_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          digitSum_one hp.two_le, digitSum_zero]
    apply violates_blocks6 (p := p) (r := 2) (e := e)
      (b0 := P + 1 - (d1 - d0)) (b1 := d0 + eps - 1) (b2 := d1 + 1 - eps)
      (b3 := d1 - d0) (b4 := P + 1 - d0 - eps) (b5 := P - 1 - d1 + eps)
      hp.two_le (by omega) (by simp only [e, pack6]; omega)
      (pack6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      hd_pos (by omega) hB1_hi hB2_hi (by omega) (by omega) (by omega) (by simp only [pack6]; omega)
    · change (e : ℤ) * (d : ℤ) ≡ pack6Z (P : ℤ) ↑(P + 1 - (d1 - d0)) ↑(d0 + eps - 1) ↑(d1 + 1 - eps)
          ↑(d1 - d0) ↑(P + 1 - d0 - eps) ↑(P - 1 - d1 + eps) [ZMOD (P : ℤ) ^ 6 - 1]
      have heZ : (e : ℤ) = 1 + (P : ℤ) ^ 2 := by simp only [e, pack6]; push_cast; ring
      rw [heZ, hdZ, add_mul, one_mul]
      refine ((Int.ModEq.refl _).add
        (pack6Z_mul_P2_modEq P d0 d1 d2 ((P : ℤ) - d0) ((P : ℤ) - d1) ((P : ℤ) - 1 - d2))).trans
        (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
      have hrelz : (d2 : ℤ) + (d0 : ℤ) + (eps : ℤ) = (d1 : ℤ) := by exact_mod_cast hrel
      simp only [pack6Z]
      zify [(by omega : d0 ≤ d1), (by omega : d1 - d0 ≤ P + 1), (by omega : 1 ≤ d0 + eps),
            (by omega : eps ≤ d1 + 1), (by omega : eps ≤ P + 1 - d0), (by omega : d0 ≤ P + 1),
            (by omega : d1 ≤ P - 1), (by omega : 1 ≤ P)]
      linear_combination ((P : ℤ) ^ 5 - (P : ℤ) ^ 4 - (P : ℤ) ^ 2 + (P : ℤ)) * hrelz
    · have hp0 := digitSum_add_sub_pow_add_one hp.two_le (r := 2) (by omega) (by omega) (by omega : d1 - d0 < P) hdm0 hdm1
      have hp1 := digitSum_add_sub_pow_of_not_dvd hp.two_le (r := 2) hB1_lo hB1_hi (fun h => hB1_m (Nat.mod_eq_zero_of_dvd h))
      have hp2 := digitSum_add_sub_pow_of_not_dvd hp.two_le (r := 2) hB2_lo hB2_hi (fun h => hB2_m (Nat.mod_eq_zero_of_dvd h))
      have hB4 : P - (d0 + eps - 1) = P + 1 - d0 - eps := by omega
      have hB5 : P - (d1 + 1 - eps) = P - 1 - d1 + eps := by omega
      have h6 : 3 * 2 * (p - 1) = 3 * (2 * (p - 1)) := by ring
      dsimp only [P] at hB4 hB5 hp0 hp1 hp2 ⊢
      rw [hB4] at hp1; rw [hB5] at hp2; rw [hdig_e]; omega
  -- Helper: convert pack6 P to pack12Z p (since P = p^2!)
  have hP_sq : (P : ℤ) = (p : ℤ) ^ 2 := by simp only [P]; push_cast; ring
  have hP6_eq : (P : ℤ) ^ 6 - 1 = (p : ℤ) ^ 12 - 1 := by rw [hP_sq]; ring
  -- Now split Mode 0 (`p ∣ d1 ∧ ¬ p ∣ d0`) vs Mode 1 (`p ∣ d0 ∧ ¬ p ∣ d1`)!
  by_cases hMode0 : p ∣ d1
  · -- Mode 0: p ∣ d1 and ¬ p ∣ d0!
    have hndvd0 : ¬ p ∣ d0 := fun h => h11 ⟨h, hMode0⟩
    -- If 1 ≤ (d0 / p) % p ≤ p - 2 -> Op1(1) wins via Universal Sub-Theorem 3!
    by_cases hint : 1 ≤ (d0 / p) % p ∧ (d0 / p) % p ≤ p - 2
    · have hndvd1_2 : ¬ p ^ 2 ∣ d1 := Nat.not_dvd_of_pos_of_lt hd1_1 hd1_P
      exact family4_op1_interior_digit (p := p) (r := 2) (v := 1) hp5 (by omega) le_rfl (by omega)
        hd0_1 hd0_P hd1_1 hd1_P hd2_P
        (Or.inr ⟨⟨by simpa using hMode0, hndvd1_2⟩, hndvd0, by simpa using hint.1, by simpa using hint.2⟩)
    · -- Since d1 = b * p with 1 ≤ b ≤ p - 1 and d0 ≤ d1 ≤ P - p, d0 / p < p - 1, so d0 / p = 0!
      rcases hMode0 with ⟨b, hb_eq⟩
      have hb1 : 1 ≤ b := Nat.pos_of_mul_pos_left (by omega : 0 < p * b)
      have hbp : b < p := by rw [hb_eq, hP_sq_nat] at hd1_P; exact Nat.lt_of_mul_lt_mul_left hd1_P
      have hd1_ge_p : p ≤ d1 := by rw [hb_eq]; exact Nat.le_mul_of_pos_right p hb1
      have hd1_le_P_sub_p : d1 ≤ P - p := by
        have hm := Nat.mul_le_mul_left p (by omega : b + 1 ≤ p)
        have : p * (b + 1) = d1 + p := by rw [hb_eq]; ring
        rw [← hP_sq_nat] at hm; omega
      have hd1z_b : (d1 : ℤ) = (p : ℤ) * (b : ℤ) := by exact_mod_cast hb_eq
      have hd0_le_d1 : d0 ≤ d1 := by omega
      have hd0_div_lt : d0 / p < p - 1 := by
        rw [Nat.div_lt_iff_lt_mul hp.pos]
        have h1 : (p - 1) * p = P - p := by zify [(by omega : 1 ≤ p), (by omega : p ≤ P)]; rw [hP_sq]; ring
        have hne : d0 ≠ d1 := fun h => hndvd0 (h ▸ ⟨b, hb_eq⟩)
        omega
      have hd0_div0 : d0 / p = 0 := by
        have hmod : (d0 / p) % p = d0 / p := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hint; omega
      have hd0_lt_p : d0 < p := by
        have := (Nat.mod_add_div d0 p).symm
        rw [hd0_div0, mul_zero, add_zero] at this
        have := Nat.mod_lt d0 hp.pos; omega
      -- Now d0 ∈ {1, …, p - 1}, d1 = p * b (1 ≤ b ≤ p - 1)!
      -- Check the 3 lines in Mode 0 vs the interior (killed by 1 + P^2)!
      by_cases hL1 : d0 = 1 ∧ d2 + d0 = d1
      · -- **Line 1**: d0 = 1, d1 = b * p, d2 = b * p - 1 (ε = 0) -> e = Op1_P(1) = (p - 1) * P * (P^3 + 1) + 1
        rcases hL1 with ⟨hd0_1', hd2_eq⟩
        set e := pack6 P 1 (p - 1) 0 0 (p - 1) 0
        have he_pos : 1 ≤ e := by simp only [e, pack6]; omega
        have he_le : e ≤ p ^ 12 - 1 := by
          rw [show p ^ 12 = P ^ 6 by simp only [P]; ring]
          exact pack6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hdig_e : digitSum p e = 2 * p - 1 := by
          simp only [e, pack6]
          rw [digitSum_blocks6 hp.two_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              digitSum_one hp.two_le, digitSum_lt hp.two_le (by omega : p - 1 < p), digitSum_zero]
          omega
        apply violates_digits12 (e := e)
          (a0 := 1) (a1 := 0) (a2 := p - 1) (a3 := b) (a4 := p - 2) (a5 := b)
          (a6 := p - 1) (a7 := p - 1) (a8 := p - 1) (a9 := p - b) (a10 := p - 1) (a11 := p - b)
          hp5 he_pos he_le hd_pos
          (by omega) (by omega) (by omega) hbp (by omega) hbp
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp only [pack12]; omega)
        · have heZ : (e : ℤ) = ((p : ℤ) - 1) * ((P : ℤ) * ((P : ℤ) ^ 3 + 1)) + 1 := by
            simp only [e, pack6]; zify [(by omega : 1 ≤ p)]; ring
          have hP_P3d : (P : ℤ) * (((P : ℤ) ^ 3 + 1) * (d : ℤ)) ≡ pack6Z P 0 1 1 0 1 1 [ZMOD (P : ℤ) ^ 6 - 1] :=
            (hP3d.mul_left (P : ℤ)).trans (pack6Z_mul_P_modEq P 1 1 0 1 1 0)
          rw [← hP6_eq, heZ, add_mul, one_mul, mul_assoc]
          have hd_mod : (d : ℤ) ≡ pack6Z P d0 d1 d2 ((P : ℤ) - d0) ((P : ℤ) - d1) ((P : ℤ) - 1 - d2)
              [ZMOD (P : ℤ) ^ 6 - 1] := by rw [hdZ]
          refine ((hP_P3d.mul_left ((p : ℤ) - 1)).add hd_mod).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
          have hd0z : (d0 : ℤ) = 1 := by exact_mod_cast hd0_1'
          have hd2z : (d2 : ℤ) = (p : ℤ) * (b : ℤ) - 1 := by
            have hrel : (d2 : ℤ) + (d0 : ℤ) = (d1 : ℤ) := by exact_mod_cast hd2_eq
            linarith
          simp only [pack6Z, pack12Z]
          zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : b ≤ p)]
          rw [hd0z, hd1z_b, hd2z, hP_sq]; ring
        · rw [hdig_e]; omega
      by_cases hL23 : d0 = p - 1
      · have hd0z : (d0 : ℤ) = (p : ℤ) - 1 := by rw [hL23]; zify [(by omega : 1 ≤ p)]
        rcases heps with heps0 | heps2
        · -- **Line 2**: d0 = p - 1, d1 = b * p, d2 = (b - 1) * p + 1 (ε = 0)
          by_cases hb_eq1 : b = 1
          · -- Line 2 (b = 1): e = K0(1) = (p, 0, 0, p - 2, 1, 0)_P
            set e := pack6 P p 0 0 (p - 2) 1 0
            have he_pos : 1 ≤ e := by simp only [e, pack6]; omega
            have he_le : e ≤ p ^ 12 - 1 := by
              rw [show p ^ 12 = P ^ 6 by simp only [P]; ring]
              exact pack6_le (by omega) hp_lt_P (by omega) (by omega) (by omega) (by omega) (by omega)
            have hdig_e : digitSum p e = p := by
              have hp_dig : digitSum p p = 1 := by simpa using digitSum_pow hp.two_le 1
              simp only [e, pack6]
              rw [digitSum_blocks6 hp.two_le hp_lt_P (by omega) (by omega) (by omega) (by omega) (by omega),
                  hp_dig, digitSum_zero,
                  digitSum_lt hp.two_le (by omega : p - 2 < p), digitSum_one hp.two_le]
              omega
            apply violates_digits12 (e := e)
              (a0 := p - 1) (a1 := 2) (a2 := p - 1) (a3 := 1) (a4 := 3) (a5 := p - 1)
              (a6 := p - 2) (a7 := p - 2) (a8 := p - 1) (a9 := p - 1) (a10 := p - 3) (a11 := 0)
              hp5 he_pos he_le hd_pos
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by simp only [pack12]; omega)
            · have heZ : (e : ℤ) = ((p : ℤ) - 1) * ((P : ℤ) ^ 3 + 1) + (1 - (P : ℤ) ^ 3 + (P : ℤ) ^ 4) := by
                simp only [e, pack6]; zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p)]; ring
              have hbase : (1 - (P : ℤ) ^ 3 + (P : ℤ) ^ 4) * (d : ℤ) ≡
                  pack6Z P (d0 - ((P : ℤ) - d0) + d2) (d1 - ((P : ℤ) - d1) + ((P : ℤ) - d0))
                    (d2 - ((P : ℤ) - 1 - d2) + ((P : ℤ) - d1))
                    (((P : ℤ) - d0) - d0 + ((P : ℤ) - 1 - d2))
                    (((P : ℤ) - d1) - d1 + d0) (((P : ℤ) - 1 - d2) - d2 + d1)
                  [ZMOD (P : ℤ) ^ 6 - 1] := by
                rw [hdZ, add_mul, sub_mul, one_mul]
                have h3 := pack6Z_mul_P3_modEq P d0 d1 d2 ((P : ℤ) - d0) ((P : ℤ) - d1) ((P : ℤ) - 1 - d2)
                have h4 := pack6Z_mul_P4_modEq P d0 d1 d2 ((P : ℤ) - d0) ((P : ℤ) - d1) ((P : ℤ) - 1 - d2)
                refine (((Int.ModEq.refl _).sub h3).add h4).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
                simp only [pack6Z]; ring
              rw [← hP6_eq, heZ, add_mul, mul_assoc]
              refine ((hP3d.mul_left ((p : ℤ) - 1)).add hbase).trans (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
              have hd1z : (d1 : ℤ) = (p : ℤ) := by rw [hb_eq, hb_eq1, mul_one]
              have hd2z : (d2 : ℤ) = 1 := by
                have hrel : (d2 : ℤ) + (d0 : ℤ) = (d1 : ℤ) := by exact_mod_cast heps0
                linarith
              simp only [pack6Z, pack12Z]
              zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : 3 ≤ p)]
              rw [hd0z, hd1z, hd2z, hP_sq]; ring
            · rw [hdig_e]; omega
          · -- Line 2 (2 ≤ b ≤ p - 1): e = 1 + P = 1 + p^2!
            have hb2 : 2 ≤ b := by omega
            set e := 1 + p ^ 2
            have he_pos : 1 ≤ e := by omega
            have he_le : e ≤ p ^ 12 - 1 := one_add_pow_le_pow12_sub_one hp5 (by omega)
            have hdig_e : digitSum p e = 2 := digitSum_one_add_pow hp5 (by omega)
            have hd_12 : (d : ℤ) = pack12Z p ((p : ℤ) - 1) 0 0 b 1 ((b : ℤ) - 1)
                1 ((p : ℤ) - 1) 0 ((p : ℤ) - b) ((p : ℤ) - 2) ((p : ℤ) - b) := by
              rw [hdZ]
              have hd2z : (d2 : ℤ) = ((b : ℤ) - 1) * (p : ℤ) + 1 := by
                have hrel : (d2 : ℤ) + (d0 : ℤ) = (d1 : ℤ) := by exact_mod_cast heps0
                linarith
              simp only [pack6Z, pack12Z]; rw [hd0z, hd1z_b, hd2z, hP_sq]; ring
            have hraw1P : (e : ℤ) * (d : ℤ) ≡
                pack12Z p ((p : ℤ) - 1) 0 0 b 1 ((b : ℤ) - 1) 1 ((p : ℤ) - 1) 0 ((p : ℤ) - b) ((p : ℤ) - 2) ((p : ℤ) - b) +
                pack12Z p ((p : ℤ) - 2) ((p : ℤ) - b) ((p : ℤ) - 1) 0 0 b 1 ((b : ℤ) - 1) 1 ((p : ℤ) - 1) 0 ((p : ℤ) - b)
                [ZMOD (p : ℤ) ^ 12 - 1] := by
              have heZ : (e : ℤ) = 1 + (p : ℤ) ^ 2 := by simp only [e]; push_cast; ring
              rw [heZ, hd_12, add_mul, one_mul]
              exact (Int.ModEq.refl _).add (pack12Z_mul_p2_modEq p _ _ _ _ _ _ _ _ _ _ _ _)
            by_cases hbh : 2 * b ≤ p - 1
            · apply violates_digits12 (e := e)
                (a0 := p - 2) (a1 := p + 1 - b) (a2 := p - 1) (a3 := b) (a4 := 1) (a5 := 2 * b - 1)
                (a6 := 2) (a7 := b - 2) (a8 := 2) (a9 := p - 1 - b) (a10 := p - 1) (a11 := p - 2 * b)
                hp5 he_pos he_le hd_pos
                (by omega) (by omega) (by omega) hbp (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by simp only [pack12]; omega)
              · refine hraw1P.trans (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
                simp only [pack12Z]
                zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : b ≤ p + 1), (by omega : 1 ≤ 2 * b),
                      (by omega : 2 ≤ b), (by omega : b ≤ p - 1), (by omega : 2 * b ≤ p)]
                ring
              · rw [hdig_e]; omega
            · apply violates_digits12 (e := e)
                (a0 := p - 3) (a1 := p + 1 - b) (a2 := p - 1) (a3 := b) (a4 := 1) (a5 := 2 * b - 1 - p)
                (a6 := 3) (a7 := b - 2) (a8 := 2) (a9 := p - 1 - b) (a10 := p - 1) (a11 := 2 * p - 2 * b)
                hp5 he_pos he_le hd_pos
                (by omega) (by omega) (by omega) hbp (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by simp only [pack12]; omega)
              · refine hraw1P.trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
                simp only [pack12Z]
                zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : 3 ≤ p), (by omega : b ≤ p + 1),
                      (by omega : p ≤ 2 * b - 1), (by omega : 1 ≤ 2 * b), (by omega : 2 ≤ b),
                      (by omega : b ≤ p - 1), (by omega : 2 * b ≤ 2 * p)]
                ring
              · rw [hdig_e]; omega
        · -- **Line 3**: d0 = p - 1, d1 = b * p, d2 = (b - 1) * p - 1 (ε = 2, so 2 ≤ b ≤ p - 1)
          have hb2 : 2 ≤ b := by
            by_contra hlt; have hb1' : b = 1 := by omega
            rw [hb1', mul_one] at hb_eq; omega
          have hd_12 : (d : ℤ) = pack12Z p ((p : ℤ) - 1) 0 0 b ((p : ℤ) - 1) ((b : ℤ) - 2)
              1 ((p : ℤ) - 1) 0 ((p : ℤ) - b) 0 ((p : ℤ) + 1 - b) := by
            rw [hdZ]
            have hd2z : (d2 : ℤ) = ((b : ℤ) - 1) * (p : ℤ) - 1 := by
              have hrel : (d2 : ℤ) + (d0 : ℤ) + 2 = (d1 : ℤ) := by exact_mod_cast heps2
              linarith
            simp only [pack6Z, pack12Z]; rw [hd0z, hd1z_b, hd2z, hP_sq]; ring
          by_cases hblt : b ≤ p - 2
          · -- Line 3 (2 ≤ b ≤ p - 2): e = 1 + p^3
            set e := 1 + p ^ 3
            have he_pos : 1 ≤ e := by omega
            have he_le : e ≤ p ^ 12 - 1 := one_add_pow_le_pow12_sub_one hp5 (by omega)
            apply violates_digits12 (e := e)
              (a0 := p - 1 - b) (a1 := 1) (a2 := p + 1 - b) (a3 := b - 1) (a4 := 0) (a5 := b - 1)
              (a6 := b + 1) (a7 := p - 2) (a8 := b - 1) (a9 := p + 1 - b) (a10 := p - 1) (a11 := p + 1 - b)
              hp5 he_pos he_le hd_pos
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by simp only [pack12]; omega)
            · have heZ : (e : ℤ) = 1 + (p : ℤ) ^ 3 := by simp only [e]; push_cast; ring
              rw [heZ, hd_12, add_mul, one_mul]
              refine ((Int.ModEq.refl _).add (pack12Z_mul_p3_modEq p _ _ _ _ _ _ _ _ _ _ _ _)).trans
                (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
              simp only [pack12Z]
              zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : b ≤ p - 1), (by omega : b ≤ p + 1),
                    (by omega : 1 ≤ b), (by omega : 2 ≤ b), (by omega : b ≤ p)]
              ring
            · rw [digitSum_one_add_pow hp5 (by omega)]; omega
          · -- Line 3 (b = p - 1): e = 1 + p^5
            have hb_top : b = p - 1 := by omega
            set e := 1 + p ^ 5
            have he_pos : 1 ≤ e := by omega
            have he_le : e ≤ p ^ 12 - 1 := one_add_pow_le_pow12_sub_one hp5 (by omega)
            apply violates_digits12 (e := e)
              (a0 := p - 2) (a1 := 1) (a2 := 1) (a3 := p - 1) (a4 := 1) (a5 := p - 3)
              (a6 := 2) (a7 := p - 1) (a8 := p - 1) (a9 := 0) (a10 := p - 2) (a11 := 3)
              hp5 he_pos he_le hd_pos
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by simp only [pack12]; omega)
            · have heZ : (e : ℤ) = 1 + (p : ℤ) ^ 5 := by simp only [e]; push_cast; ring
              rw [heZ, hd_12, hb_top, add_mul, one_mul]
              refine ((Int.ModEq.refl _).add (pack12Z_mul_p5_modEq p _ _ _ _ _ _ _ _ _ _ _ _)).trans
                (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
              simp only [pack12Z]
              zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : 3 ≤ p)]
              ring
            · rw [digitSum_one_add_pow hp5 (by omega)]; omega
      · -- Mode 0 outside Lines 1, 2, 3 -> killed by `1 + P^2`!
        have hd0_le_p2 : d0 ≤ p - 2 := by omega
        have hdiff_mod : (d1 - d0) % p = p - d0 := by
          have h1 : d1 - d0 = (p - d0) + p * (b - 1) := by
            zify [(by omega : d0 ≤ d1), (by omega : d0 ≤ p), (by omega : 1 ≤ b)]
            rw [hd1z_b]; ring
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rcases heps with heps0 | heps2
        · have hd0_ge2 : 2 ≤ d0 := by
            by_contra hlt; have : d0 = 1 := by omega
            exact hL1 ⟨this, heps0⟩
          exact h1P2_killer 0 (Or.inl rfl) (by omega)
            (by omega) (by omega)
            (by omega) (by omega)
            (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
            (by omega) (by omega)
            (by rw [hb_eq, show p * b + 1 - 0 = 1 + p * b by omega, Nat.add_mul_mod_self_left,
                    Nat.mod_eq_of_lt (by omega)]; omega)
        · exact h1P2_killer 2 (Or.inr rfl) heps2
            (by omega) (by omega)
            (by omega) (by omega)
            (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
            (by omega) (by omega)
            (by
              have h1 : d1 + 1 - 2 = (p - 1) + p * (b - 1) := by
                zify [(by omega : 2 ≤ d1 + 1), (by omega : 1 ≤ p), (by omega : 1 ≤ b)]
                rw [hd1z_b]; ring
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega)
  · -- Mode 1: p ∣ d0 and ¬ p ∣ d1!
    have hdvd0 : p ∣ d0 := by tauto
    have hndvd1 : ¬ p ∣ d1 := hMode0
    by_cases hint : 1 ≤ (d1 / p) % p ∧ (d1 / p) % p ≤ p - 2
    · have hndvd0_2 : ¬ p ^ 2 ∣ d0 := Nat.not_dvd_of_pos_of_lt hd0_1 hd0_P
      exact family4_op1_interior_digit (p := p) (r := 2) (v := 1) hp5 (by omega) le_rfl (by omega)
        hd0_1 hd0_P hd1_1 hd1_P hd2_P
        (Or.inl ⟨⟨by simpa using hdvd0, hndvd0_2⟩, hndvd1, by simpa using hint.1, by simpa using hint.2⟩)
    · rcases hdvd0 with ⟨a, ha_eq⟩
      have ha1 : 1 ≤ a := Nat.pos_of_mul_pos_left (by omega : 0 < p * a)
      have hap : a < p := by rw [ha_eq, hP_sq_nat] at hd0_P; exact Nat.lt_of_mul_lt_mul_left hd0_P
      have hd0_ge_p : p ≤ d0 := by rw [ha_eq]; exact Nat.le_mul_of_pos_right p ha1
      have hd0_le_P_sub_p : d0 ≤ P - p := by
        have hm := Nat.mul_le_mul_left p (by omega : a + 1 ≤ p)
        have : p * (a + 1) = d0 + p := by rw [ha_eq]; ring
        rw [← hP_sq_nat] at hm; omega
      have hd0z_a : (d0 : ℤ) = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha_eq
      have hd1_div_pos : 1 ≤ d1 / p := Nat.div_pos (by omega) hp.pos
      have hd1_div_lt : d1 / p < p := by
        rw [Nat.div_lt_iff_lt_mul hp.pos]; simpa [hP_sq_nat] using hd1_P
      have hd1_div_top : d1 / p = p - 1 := by
        have hmod : (d1 / p) % p = d1 / p := Nat.mod_eq_of_lt hd1_div_lt
        rw [hmod] at hint; omega
      set b0 := d1 % p
      have hb0_1 : 1 ≤ b0 := by
        have : b0 ≠ 0 := fun h => hndvd1 (Nat.dvd_of_mod_eq_zero h); omega
      have hb0_p : b0 < p := Nat.mod_lt d1 hp.pos
      have hd1_eq : d1 = P - p + b0 := by
        have hdiv := (Nat.mod_add_div d1 p).symm
        rw [hd1_div_top] at hdiv
        have hdivz : (d1 : ℤ) = (b0 : ℤ) + (p : ℤ) * ((p : ℤ) - 1) := by
          zify [(by omega : 1 ≤ p)] at hdiv; exact hdiv
        zify [(by omega : p ≤ P)]
        rw [hP_sq, hdivz]; ring
      have hd1z_gen : (d1 : ℤ) = (p : ℤ) ^ 2 - (p : ℤ) + (b0 : ℤ) := by
        rw [hd1_eq]; zify [(by omega : p ≤ P)]; rw [hP_sq]
      -- Check Lines 4, 5, 6 vs interior (killed by 1 + P^2)!
      by_cases hL45 : b0 = 1
      · have hd1z_1 : (d1 : ℤ) = (p : ℤ) ^ 2 - (p : ℤ) + 1 := by rw [hd1z_gen, hL45]; norm_num
        rcases heps with heps0 | heps2
        · -- **Line 4**: d0 = a * p, d1 = P - p + 1, d2 = (p - 1 - a) * p + 1 (ε = 0)
          have hd_12 : (d : ℤ) = pack12Z p 0 a 1 ((p : ℤ) - 1) 1 ((p : ℤ) - 1 - a)
              0 ((p : ℤ) - a) ((p : ℤ) - 1) 0 ((p : ℤ) - 2) a := by
            rw [hdZ]
            have hd2z : (d2 : ℤ) = ((p : ℤ) - 1 - a) * (p : ℤ) + 1 := by
              have h1 : (d2 : ℤ) + (d0 : ℤ) = (d1 : ℤ) := by exact_mod_cast heps0
              linarith
            simp only [pack6Z, pack12Z]; rw [hd0z_a, hd1z_1, hd2z, hP_sq]; ring
          by_cases ha_eq1 : a = 1
          · -- Line 4 (a = 1): e = 1 + p^3
            set e := 1 + p ^ 3
            have he_pos : 1 ≤ e := by omega
            have he_le : e ≤ p ^ 12 - 1 := one_add_pow_le_pow12_sub_one hp5 (by omega)
            apply violates_digits12 (e := e)
              (a0 := 1) (a1 := p - 1) (a2 := 2) (a3 := p - 1) (a4 := 2) (a5 := p - 1)
              (a6 := p - 1) (a7 := 0) (a8 := p - 2) (a9 := 1) (a10 := p - 3) (a11 := 1)
              hp5 he_pos he_le hd_pos
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by simp only [pack12]; omega)
            · have heZ : (e : ℤ) = 1 + (p : ℤ) ^ 3 := by simp only [e]; push_cast; ring
              rw [heZ, hd_12, ha_eq1, add_mul, one_mul]
              refine ((Int.ModEq.refl _).add (pack12Z_mul_p3_modEq p _ _ _ _ _ _ _ _ _ _ _ _)).trans
                (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
              simp only [pack12Z]
              zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : 3 ≤ p)]
              ring
            · rw [digitSum_one_add_pow hp5 (by omega)]; omega
          · -- Line 4 (2 ≤ a ≤ p - 1): e = 1 + p^5 (3 digit regimes: a ≤ p - 3, a = p - 2, a = p - 1)
            set e := 1 + p ^ 5
            have he_pos : 1 ≤ e := by omega
            have he_le : e ≤ p ^ 12 - 1 := one_add_pow_le_pow12_sub_one hp5 (by omega)
            have hraw5 : (e : ℤ) * (d : ℤ) ≡
                pack12Z p 0 a 1 ((p : ℤ) - 1) 1 ((p : ℤ) - 1 - a) 0 ((p : ℤ) - a) ((p : ℤ) - 1) 0 ((p : ℤ) - 2) a +
                pack12Z p ((p : ℤ) - a) ((p : ℤ) - 1) 0 ((p : ℤ) - 2) a 0 a 1 ((p : ℤ) - 1) 1 ((p : ℤ) - 1 - a) 0
                [ZMOD (p : ℤ) ^ 12 - 1] := by
              have heZ : (e : ℤ) = 1 + (p : ℤ) ^ 5 := by simp only [e]; push_cast; ring
              rw [heZ, hd_12, add_mul, one_mul]
              exact (Int.ModEq.refl _).add (pack12Z_mul_p5_modEq p _ _ _ _ _ _ _ _ _ _ _ _)
            by_cases ha_le3 : a ≤ p - 3
            · apply violates_digits12 (e := e)
                (a0 := p - a) (a1 := a - 1) (a2 := 2) (a3 := p - 3) (a4 := a + 2) (a5 := p - 1 - a)
                (a6 := a) (a7 := p + 1 - a) (a8 := p - 2) (a9 := 2) (a10 := p - 3 - a) (a11 := a + 1)
                hp5 he_pos he_le hd_pos
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                hap (by omega) (by omega) (by omega) (by omega) (by omega)
                (by simp only [pack12]; omega)
              · refine hraw5.trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
                simp only [pack12Z]
                zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : 3 ≤ p), (by omega : 1 ≤ a),
                      (by omega : a ≤ p), (by omega : a ≤ p - 1), (by omega : a ≤ p + 1), (by omega : a ≤ p - 3)]
                ring
              · rw [digitSum_one_add_pow hp5 (by omega)]; omega
            · by_cases ha_eq2 : a = p - 2
              · apply violates_digits12 (e := e)
                  (a0 := 2) (a1 := p - 3) (a2 := 2) (a3 := p - 3) (a4 := 0) (a5 := 2)
                  (a6 := p - 2) (a7 := 3) (a8 := p - 2) (a9 := 2) (a10 := p - 1) (a11 := p - 2)
                  hp5 he_pos he_le hd_pos
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by simp only [pack12]; omega)
                · refine hraw5.trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
                  rw [ha_eq2]; simp only [pack12Z]; zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : 3 ≤ p)]
                  ring
                · rw [digitSum_one_add_pow hp5 (by omega)]; omega
              · have ha_top : a = p - 1 := by omega
                apply violates_digits12 (e := e)
                  (a0 := 1) (a1 := p - 2) (a2 := 2) (a3 := p - 3) (a4 := 1) (a5 := 1)
                  (a6 := p - 1) (a7 := 2) (a8 := p - 2) (a9 := 2) (a10 := p - 2) (a11 := p - 1)
                  hp5 he_pos he_le hd_pos
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by simp only [pack12]; omega)
                · refine hraw5.trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
                  rw [ha_top]; simp only [pack12Z]; zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : 3 ≤ p)]
                  ring
                · rw [digitSum_one_add_pow hp5 (by omega)]; omega
        · -- **Line 5**: d0 = a * p, d1 = P - p + 1, d2 = (p - 1 - a) * p - 1 (ε = 2, so 1 ≤ a ≤ p - 2)
          have ha_le2 : a ≤ p - 2 := by
            have hlt : p * a < p * (p - 1) := by
              have h1 : p * (p - 1) = P - p := by zify [(by omega : 1 ≤ p), (by omega : p ≤ P)]; rw [hP_sq]; ring
              omega
            have := Nat.lt_of_mul_lt_mul_left hlt; omega
          have hd_12 : (d : ℤ) = pack12Z p 0 a 1 ((p : ℤ) - 1) ((p : ℤ) - 1) ((p : ℤ) - 2 - a)
              0 ((p : ℤ) - a) ((p : ℤ) - 1) 0 0 ((a : ℤ) + 1) := by
            rw [hdZ]
            have hd2z : (d2 : ℤ) = ((p : ℤ) - 1 - a) * (p : ℤ) - 1 := by
              have h1 : (d2 : ℤ) + (d0 : ℤ) + 2 = (d1 : ℤ) := by exact_mod_cast heps2
              linarith
            simp only [pack6Z, pack12Z]; rw [hd0z_a, hd1z_1, hd2z, hP_sq]; ring
          by_cases ha_le3 : a ≤ p - 3
          · -- Line 5 (1 ≤ a ≤ p - 3): e = 1 + p^3
            set e := 1 + p ^ 3
            have he_pos : 1 ≤ e := by omega
            have he_le : e ≤ p ^ 12 - 1 := one_add_pow_le_pow12_sub_one hp5 (by omega)
            apply violates_digits12 (e := e)
              (a0 := 1) (a1 := a) (a2 := a + 2) (a3 := p - 1) (a4 := a - 1) (a5 := p - a)
              (a6 := p - 1) (a7 := p - 1 - a) (a8 := p - 2 - a) (a9 := 1) (a10 := p - a) (a11 := a)
              hp5 he_pos he_le hd_pos
              (by omega) hap (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) hap
              (by simp only [pack12]; omega)
            · have heZ : (e : ℤ) = 1 + (p : ℤ) ^ 3 := by simp only [e]; push_cast; ring
              rw [heZ, hd_12, add_mul, one_mul]
              refine ((Int.ModEq.refl _).add (pack12Z_mul_p3_modEq p _ _ _ _ _ _ _ _ _ _ _ _)).trans
                (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
              simp only [pack12Z]
              zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : 1 ≤ a),
                    (by omega : a ≤ p), (by omega : a ≤ p - 1), (by omega : a ≤ p - 2)]
              ring
            · rw [digitSum_one_add_pow hp5 (by omega)]; omega
          · -- Line 5 (a = p - 2): e = 1 + p^5
            have ha_eq2 : a = p - 2 := by omega
            set e := 1 + p ^ 5
            have he_pos : 1 ≤ e := by omega
            have he_le : e ≤ p ^ 12 - 1 := one_add_pow_le_pow12_sub_one hp5 (by omega)
            apply violates_digits12 (e := e)
              (a0 := 2) (a1 := p - 3) (a2 := 2) (a3 := p - 1) (a4 := p - 2) (a5 := 1)
              (a6 := p - 2) (a7 := 3) (a8 := p - 2) (a9 := 0) (a10 := 1) (a11 := p - 1)
              hp5 he_pos he_le hd_pos
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by simp only [pack12]; omega)
            · have heZ : (e : ℤ) = 1 + (p : ℤ) ^ 5 := by simp only [e]; push_cast; ring
              rw [heZ, hd_12, ha_eq2, add_mul, one_mul]
              refine ((Int.ModEq.refl _).add (pack12Z_mul_p5_modEq p _ _ _ _ _ _ _ _ _ _ _ _)).trans
                (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
              simp only [pack12Z]
              zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : 3 ≤ p)]
              ring
            · rw [digitSum_one_add_pow hp5 (by omega)]; omega
      by_cases hL6 : b0 = p - 1 ∧ d2 + d0 = d1
      · -- **Line 6**: d0 = a * p, d1 = P - 1, d2 = (p - 1 - a) * p + (p - 1) (ε = 0)
        -- e = Op1_{P^2}(1) = (p - 1) * P^2 * (P^3 + 1) + 1
        rcases hL6 with ⟨hb0_top, heps0⟩
        set e := pack6 P 1 0 (p - 1) 0 0 (p - 1)
        have he_pos : 1 ≤ e := by simp only [e, pack6]; omega
        have he_le : e ≤ p ^ 12 - 1 := by
          rw [show p ^ 12 = P ^ 6 by simp only [P]; ring]
          exact pack6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hdig_e : digitSum p e = 2 * p - 1 := by
          simp only [e, pack6]
          rw [digitSum_blocks6 hp.two_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              digitSum_one hp.two_le, digitSum_lt hp.two_le (by omega : p - 1 < p), digitSum_zero]
          omega
        apply violates_digits12 (e := e)
          (a0 := p - 1) (a1 := a) (a2 := p - 1) (a3 := p - 1) (a4 := p - 2) (a5 := p - a)
          (a6 := p - 1) (a7 := p - a) (a8 := 1) (a9 := 0) (a10 := p - 1) (a11 := a)
          hp5 he_pos he_le hd_pos
          (by omega) hap (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) hap
          (by simp only [pack12]; omega)
        · have heZ : (e : ℤ) = ((p : ℤ) - 1) * ((P : ℤ) ^ 2 * ((P : ℤ) ^ 3 + 1)) + 1 := by
            simp only [e, pack6]; zify [(by omega : 1 ≤ p)]; ring
          have hP2_P3d : (P : ℤ) ^ 2 * (((P : ℤ) ^ 3 + 1) * (d : ℤ)) ≡ pack6Z P 1 0 1 1 0 1 [ZMOD (P : ℤ) ^ 6 - 1] :=
            (hP3d.mul_left ((P : ℤ) ^ 2)).trans (pack6Z_mul_P2_modEq P 1 1 0 1 1 0)
          rw [← hP6_eq, heZ, add_mul, one_mul, mul_assoc]
          have hd_mod : (d : ℤ) ≡ pack6Z P d0 d1 d2 ((P : ℤ) - d0) ((P : ℤ) - d1) ((P : ℤ) - 1 - d2)
              [ZMOD (P : ℤ) ^ 6 - 1] := by rw [hdZ]
          refine ((hP2_P3d.mul_left ((p : ℤ) - 1)).add hd_mod).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
          have hd1z : (d1 : ℤ) = (p : ℤ) ^ 2 - 1 := by
            rw [hd1z_gen, hb0_top]; zify [(by omega : 1 ≤ p)]; ring
          have hd2z : (d2 : ℤ) = (p : ℤ) ^ 2 - 1 - (p : ℤ) * (a : ℤ) := by
            have h1 : (d2 : ℤ) + (d0 : ℤ) = (d1 : ℤ) := by exact_mod_cast heps0
            linarith
          simp only [pack6Z, pack12Z]
          zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : a ≤ p)]
          rw [hd0z_a, hd1z, hd2z, hP_sq]; ring
        · rw [hdig_e]; omega
      · -- Mode 1 outside Lines 4, 5, 6 -> killed by `1 + P^2`!
        have hb0_ge2 : 2 ≤ b0 := by omega
        have hdiff_mod : (d1 - d0) % p = b0 := by
          have h1 : d1 - d0 = b0 + p * (p - 1 - a) := by
            zify [(by omega : d0 ≤ d1), (by omega : a ≤ p - 1), (by omega : 1 ≤ p)]
            rw [hd0z_a, hd1z_gen]; ring
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0_p]
        rcases heps with heps0 | heps2
        · have hb0_le2 : b0 ≤ p - 2 := by
            by_contra hgt; have : b0 = p - 1 := by omega
            exact hL6 ⟨this, heps0⟩
          exact h1P2_killer 0 (Or.inl rfl) (by omega)
            (by omega) (by omega)
            (by omega) (by omega)
            (by omega) (by omega)
            (by
              have h1 : d0 + 0 - 1 = (p - 1) + p * (a - 1) := by
                simp only [add_zero]
                zify [(by omega : 1 ≤ d0), (by omega : 1 ≤ p), (by omega : 1 ≤ a)]
                rw [hd0z_a]; ring
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega)
            (by omega) (by omega)
            (by
              have h1 : d1 + 1 - 0 = (b0 + 1) + p * (p - 1) := by
                simp only [Nat.sub_zero]
                zify [(by omega : 1 ≤ p)]; rw [hd1z_gen]; ring
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega)
        · exact h1P2_killer 2 (Or.inr rfl) heps2
            (by omega) (by omega)
            (by omega) (by omega)
            (by omega) (by omega)
            (by
              have h1 : d0 + 2 - 1 = 1 + p * a := by rw [ha_eq]; omega
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega)
            (by omega) (by omega)
            (by
              have h1 : d1 + 1 - 2 = (b0 - 1) + p * (p - 1) := by
                zify [(by omega : 2 ≤ d1 + 1), (by omega : 1 ≤ b0), (by omega : 1 ≤ p)]
                rw [hd1z_gen]; ring
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega)

/-! ## Section 4: Pure Arithmetic Classification Theorems for `n = 6` and `n = 12` -/

/-- Helper: given `BasePCase (p^r) d` with `r = 1` or `r = 2`, either `d ∈ {1 + P^4, P + P^3}`
(the two planar DO monomials) or `ViolatesStickelberger p (6 * r) d`. -/
lemma basePCase_n6_or_n12_violates {p r d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : r = 1 ∨ r = 2) (hcase : BasePCase (p ^ r) d) :
    d = 1 + (p ^ r) ^ 4 ∨ d = p ^ r + (p ^ r) ^ 3 ∨ ViolatesStickelberger p (6 * r) d := by
  have hr1 : 1 ≤ r := by omega
  cases hcase with
  | planarDO_14 => exact Or.inl rfl
  | planarDO_13 => exact Or.inr (Or.inl rfl)
  | family1 => exact Or.inr (Or.inr (family1_violates hp5 hr1))
  | family2 t ht2 htP => exact Or.inr (Or.inr (family2_violates hp hp5 hr1 ht2 htP))
  | family3 t ht1 htP => exact Or.inr (Or.inr (family3_violates hp hp5 hr1 ht1 htP))
  | family4 d0 d1 d2 hd0_1 hd0_P hd1_1 hd1_P hd2_P heps =>
      right; right
      rcases hr with rfl | rfl
      · simpa only [pow_one] using family4_n6_violates hp5 hd0_1 (by simpa using hd0_P)
          hd1_1 (by simpa using hd1_P) (by simpa using hd2_P)
      · exact family4_n12_violates hp hp5 hd0_1 hd0_P hd1_1 hd1_P hd2_P heps

/-- **Arithmetic Classification Engine for `n = 6r` (`r ∈ {1, 2}`, ALL Primes `p ≥ 7`):**
Let `P = p^r`. If `1 ≤ d ≤ P^6 - 1` restricts to a planar DO monomial on BOTH
`F_{P^3}` (`d ≡ 2 * p^j` or `d ≡ p^j * (1 + P) [MOD P^3 - 1]`) and `F_{P^2}`
(`d ≡ 2 * p^u [MOD P^2 - 1]`), then either:
- `d` is a Case-1 exponent `2 * p^i` (`i < 6r`) or `p^i + p^(i + 3r)` (`i < 3r`), OR
- `d ≡ p^j * (1 + P^4)` or `p^j * (P + P^3) [MOD P^6 - 1]` (equivalently `d = p^a + p^b` with `b - a ≡ 2r, 4r [MOD 6r]`), OR
- `ViolatesStickelberger p (6 * r) d`! -/
theorem classification_n6_n12_arithmetic {p r d : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hr : r = 1 ∨ r = 2) (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ (6 * r) - 1)
    (hsub3 : (∃ j, d ≡ 2 * p ^ j [MOD p ^ (3 * r) - 1]) ∨
             (∃ j, d ≡ p ^ j * (1 + p ^ r) [MOD p ^ (3 * r) - 1]))
    (hsub2 : ∃ u, d ≡ 2 * p ^ u [MOD p ^ (2 * r) - 1]) :
    (∃ i < 6 * r, d = 2 * p ^ i) ∨
    (∃ i < 3 * r, d = p ^ i + p ^ (i + 3 * r)) ∨
    (∃ i < 6 * r, d ≡ p ^ i + p ^ (i + 2 * r) [MOD p ^ (6 * r) - 1]) ∨
    ViolatesStickelberger p (6 * r) d := by
  have hr1 : 1 ≤ r := by omega
  set P := p ^ r
  have hP : 7 ≤ P := le_trans hp7 (by simpa using Nat.pow_le_pow_right hp.pos hr1)
  have h6r : p ^ (6 * r) = P ^ 6 := by simp only [P]; rw [mul_comm, pow_mul]
  have h3r : p ^ (3 * r) = P ^ 3 := by simp only [P]; rw [mul_comm, pow_mul]
  have h2r : p ^ (2 * r) = P ^ 2 := by simp only [P]; rw [mul_comm, pow_mul]
  rcases hsub3 with ⟨j, hj⟩ | ⟨j, hj⟩
  · -- Case A: d ≡ 2 * p^j [MOD p^(3r) - 1]! Eliminated by beierle_beyne_caseA_even!
    have hcaseA := beierle_beyne_caseA_even (m := 3 * r) hp hp7 (by omega)
      hd1 (by simpa [show 2 * (3 * r) = 6 * r by ring] using hd2) hj
    rcases hcaseA with ⟨i, hi, hdi⟩ | ⟨i, hi, hdi⟩ | hviol
    · exact Or.inl ⟨i, by omega, hdi⟩
    · exact Or.inr (Or.inl ⟨i, hi, hdi⟩)
    · exact Or.inr (Or.inr (Or.inr (by simpa [show 2 * (3 * r) = 6 * r by ring] using hviol)))
  · -- Case B: d ≡ p^j * (1 + P) [MOD P^3 - 1]!
    -- Shift d by p^k where k = (6 * r - j % (6 * r)) % (6 * r) so d0 ≡ 1 + P [MOD P^3 - 1]!
    set j0 := j % (6 * r)
    have hj0_lt : j0 < 6 * r := Nat.mod_lt j (by omega)
    set k := 6 * r - j0
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    set d0 := starOp p (6 * r) (p ^ k) d
    have hd0 := starOp_pos_and_le (n := 6 * r) hp.two_le (by omega) hpk hd1
    have hshift : d0 ≡ p ^ k * d [MOD p ^ (6 * r) - 1] := starOp_modEq (n := 6 * r) hp.two_le (by omega) hpk hd1
    have hdvd3 : p ^ (3 * r) - 1 ∣ p ^ (6 * r) - 1 := by
      rw [h6r, h3r, show P ^ 6 = (P ^ 3) ^ 2 by ring]; simpa using Nat.sub_dvd_pow_sub_pow (P ^ 3) 1 2
    have hdvd2 : p ^ (2 * r) - 1 ∣ p ^ (6 * r) - 1 := by
      rw [h6r, h2r, show P ^ 6 = (P ^ 2) ^ 3 by ring]; simpa using Nat.sub_dvd_pow_sub_pow (P ^ 2) 1 3
    have hdvd1 : P - 1 ∣ P ^ 3 - 1 := by simpa using Nat.sub_dvd_pow_sub_pow P 1 3
    have hdvd12 : P - 1 ∣ P ^ 2 - 1 := by simpa using Nat.sub_dvd_pow_sub_pow P 1 2
    have hpow_mod_6r : ∀ a : ℕ, p ^ (6 * r * a) ≡ 1 [MOD p ^ (6 * r) - 1] := fun a => by
      conv_lhs => rw [pow_mul]
      have h1 : p ^ (6 * r) ≡ 1 [MOD p ^ (6 * r) - 1] := by
        have hp6 : 1 ≤ p ^ (6 * r) := Nat.one_le_pow (6 * r) p hp.pos
        conv_lhs => rw [show p ^ (6 * r) = 1 + (p ^ (6 * r) - 1) by omega]
        simpa using (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_left 1
      simpa only [one_pow] using h1.pow a
    have hpkj : p ^ k * p ^ j ≡ 1 [MOD p ^ (6 * r) - 1] := by
      have hj_eq : j = j0 + 6 * r * (j / (6 * r)) := (Nat.mod_add_div j (6 * r)).symm
      rw [hj_eq, pow_add, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt hj0_lt)]
      have h1 := hpow_mod_6r (1 + j / (6 * r))
      rwa [mul_add, mul_one, pow_add] at h1
    -- Show d0 ≡ 1 + P [MOD P^3 - 1]!
    have hd0_mod3 : d0 ≡ 1 + P [MOD P ^ 3 - 1] := by
      rw [← h3r]
      have h1 : d0 ≡ p ^ k * d [MOD p ^ (3 * r) - 1] := Nat.ModEq.of_dvd hdvd3 hshift
      have h2 : p ^ k * d ≡ p ^ k * (p ^ j * (1 + P)) [MOD p ^ (3 * r) - 1] := hj.mul_left (p ^ k)
      have h3 : p ^ k * p ^ j ≡ 1 [MOD p ^ (3 * r) - 1] := Nat.ModEq.of_dvd hdvd3 hpkj
      have h4 : p ^ k * (p ^ j * (1 + P)) ≡ 1 + P [MOD p ^ (3 * r) - 1] := by
        rw [← mul_assoc]; simpa using h3.mul_right (1 + P)
      exact h1.trans (h2.trans h4)
    -- Show d0 ≡ 2 ∨ d0 ≡ 2 * P [MOD P^2 - 1]!
    have hd0_mod2 : d0 ≡ 2 [MOD P ^ 2 - 1] ∨ d0 ≡ 2 * P [MOD P ^ 2 - 1] := by
      rcases hsub2 with ⟨u, hu⟩
      have h1 : d0 ≡ p ^ k * d [MOD p ^ (2 * r) - 1] := Nat.ModEq.of_dvd hdvd2 hshift
      have h2 : p ^ k * d ≡ 2 * p ^ (k + u) [MOD p ^ (2 * r) - 1] := by
        rw [pow_add, mul_left_comm]; exact hu.mul_left (p ^ k)
      have hku_mod : d0 ≡ 2 * p ^ (k + u) [MOD P ^ 2 - 1] := by rw [← h2r]; exact h1.trans h2
      -- Reduce mod (P - 1): 1 + P ≡ 2 [MOD P - 1], so 2 * p^((k + u) % r) ≡ 2 [MOD P - 1]!
      set w := (k + u) % (2 * r)
      have hw_lt : w < 2 * r := Nat.mod_lt _ (by omega)
      have hpow_w : p ^ (k + u) ≡ p ^ w [MOD P ^ 2 - 1] := by
        have hdiv : k + u = w + 2 * r * ((k + u) / (2 * r)) := (Nat.mod_add_div (k + u) (2 * r)).symm
        rw [hdiv, pow_add, pow_mul, h2r]
        have h1' : P ^ 2 ≡ 1 [MOD P ^ 2 - 1] := by
          have hP2_1 : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P (by omega)
          conv_lhs => rw [show P ^ 2 = 1 + (P ^ 2 - 1) by omega]
          simpa using (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_left 1
        simpa using (h1'.pow _).mul_left (p ^ w)
      have hd0_w : d0 ≡ 2 * p ^ w [MOD P ^ 2 - 1] := hku_mod.trans (hpow_w.mul_left 2)
      -- Reduce mod (P - 1) to force w = 0 or w = r!
      have hmod_P1 : 2 * p ^ (w % r) ≡ 2 [MOD P - 1] := by
        have ha : d0 ≡ 2 [MOD P - 1] := by
          have ha1 := Nat.ModEq.of_dvd hdvd1 hd0_mod3
          have ha2 : 1 + P ≡ 2 [MOD P - 1] := by
            conv_lhs => rw [show 1 + P = 2 + (P - 1) by omega]
            simpa using (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_left 2
          exact ha1.trans ha2
        have hb : d0 ≡ 2 * p ^ w [MOD P - 1] := Nat.ModEq.of_dvd hdvd12 hd0_w
        have hc : p ^ w ≡ p ^ (w % r) [MOD P - 1] := by
          have hdiv : w = w % r + r * (w / r) := (Nat.mod_add_div w r).symm
          rw [hdiv, pow_add, pow_mul]
          have h1' : P ≡ 1 [MOD P - 1] := by
            conv_lhs => rw [show P = 1 + (P - 1) by omega]
            simpa using (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_left 1
          simpa [P] using (h1'.pow _).mul_left (p ^ (w % r))
        exact (hc.symm.mul_left 2).trans (hb.symm.trans ha)
      have hw_mod0 : w % r = 0 := by
        have hlt : w % r < r := Nat.mod_lt w (by omega)
        have hle : 2 * p ^ (w % r) < P - 1 := by
          have h1 : p ^ (w % r) ≤ p ^ (r - 1) := Nat.pow_le_pow_right hp.pos (by omega)
          have h2 : P = p * p ^ (r - 1) := by simp only [P]; conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
          have h3 : 7 * p ^ (r - 1) ≤ P := by rw [h2]; exact Nat.mul_le_mul_right _ hp7
          have h4 : 1 ≤ p ^ (r - 1) := Nat.one_le_pow (r - 1) p hp.pos
          omega
        rw [Nat.ModEq, Nat.mod_eq_of_lt hle, Nat.mod_eq_of_lt (by omega : 2 < P - 1)] at hmod_P1
        have hpow1 : p ^ (w % r) = 1 := by omega
        by_contra hne
        have : p ≤ p ^ (w % r) := by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ w % r)
        omega
      have hw_0r : w = 0 ∨ w = r := by
        have hdiv := (Nat.mod_add_div w r).symm
        rw [hw_mod0, zero_add] at hdiv
        have hlt2 : w / r < 2 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
        have : w / r = 0 ∨ w / r = 1 := by generalize hq : w / r = q at hlt2 ⊢; omega
        rcases this with h0 | h1
        · left; rw [h0] at hdiv; simpa using hdiv
        · right; rw [h1] at hdiv; simpa using hdiv
      rcases hw_0r with hw0 | hwr
      · left; simpa [hw0] using hd0_w
      · right; simpa [hwr, P] using hd0_w
    -- Apply Base-P CRT Reduction!
    have hcrt := crt_reduction_3_mul_pow2 (P := P) (by omega) hd0.1 (by rw [← h6r]; exact hd0.2) hd0_mod3 hd0_mod2
    -- Helper: lift planar DO from d0 back to d!
    have hlift_DO : ∀ x : ℕ, (x = 1 + P ^ 4 ∨ x = P + P ^ 3) →
        (x = d0 ∨ x ≡ P ^ 3 * d0 [MOD P ^ 6 - 1]) →
        ∃ i < 6 * r, d ≡ p ^ i + p ^ (i + 2 * r) [MOD p ^ (6 * r) - 1] := by
      intro x hx hxd0
      -- Note d ≡ p^j0 * d0 [MOD p^(6r) - 1]!
      have hd_from_d0 : d ≡ p ^ j0 * d0 [MOD p ^ (6 * r) - 1] := by
        have h1 : p ^ j0 * d0 ≡ p ^ j0 * (p ^ k * d) [MOD p ^ (6 * r) - 1] := hshift.mul_left _
        have h2 : p ^ j0 * (p ^ k * d) = p ^ (6 * r) * d := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hj0_lt)]
        have h3 : p ^ (6 * r) * d ≡ d [MOD p ^ (6 * r) - 1] := by
          simpa using (hpow_mod_6r 1).mul_right d
        exact (h1.trans (h2 ▸ h3)).symm
      -- Also note:
      --   1 + P^4 ≡ P^4 * (1 + P^2) = p^(4r) + p^(6r) ≡ p^(4r) * (1 + p^(2r))!
      --   P + P^3 = p^r * (1 + p^(2r))!
      --   P^3 * (1 + P^4) ≡ P + P^3 = p^r * (1 + p^(2r))!
      --   P^3 * (P + P^3) = 1 + P^4! (since P^6 ≡ 1)
      -- So in ALL 4 cases, d0 ≡ p^a * (1 + p^(2r)) [MOD p^(6r) - 1] for a ∈ {r, 4r}!
      have hd0_form : ∃ a : ℕ, d0 ≡ p ^ a * (1 + p ^ (2 * r)) [MOD p ^ (6 * r) - 1] := by
        have hpow1 : p ^ (6 * r) ≡ 1 [MOD p ^ (6 * r) - 1] := by simpa using hpow_mod_6r 1
        have h14 : 1 + P ^ 4 ≡ p ^ (4 * r) * (1 + p ^ (2 * r)) [MOD p ^ (6 * r) - 1] := by
          have h1 : p ^ (4 * r) * (1 + p ^ (2 * r)) = p ^ (6 * r) + P ^ 4 := by
            simp only [P]; rw [mul_add, mul_one, ← pow_add, ← pow_mul]
            have : 4 * r + 2 * r = 6 * r := by ring
            have : r * 4 = 4 * r := by ring
            rw [‹4 * r + 2 * r = 6 * r›, ‹r * 4 = 4 * r›]; ring
          rw [h1]; exact hpow1.symm.add_right (P ^ 4)
        have h13 : P + P ^ 3 = p ^ r * (1 + p ^ (2 * r)) := by
          simp only [P]; rw [mul_add, mul_one, ← pow_add, ← pow_mul]
          congr 2; ring
        have hP3_sq : ∀ y : ℕ, P ^ 3 * (P ^ 3 * y) ≡ y [MOD p ^ (6 * r) - 1] := fun y => by
          rw [← mul_assoc, ← pow_add, show (3 : ℕ) + 3 = 6 by norm_num, ← h6r]
          simpa using hpow1.mul_right y
        rcases hxd0 with rfl | hsh
        · rcases hx with hx1 | hx2
          · rw [hx1]; exact ⟨4 * r, h14⟩
          · rw [hx2, h13]; exact ⟨r, Nat.ModEq.refl _⟩
        · have hd0_sh : d0 ≡ P ^ 3 * x [MOD p ^ (6 * r) - 1] := by
            rw [← h6r] at hsh
            exact (hP3_sq d0).symm.trans (hsh.symm.mul_left (P ^ 3))
          rcases hx with rfl | rfl
          · refine ⟨r, hd0_sh.trans ?_⟩
            have hmul : P ^ 3 * (1 + P ^ 4) = P ^ 3 + P * p ^ (6 * r) := by rw [h6r]; ring
            rw [hmul, mul_add, mul_one, ← pow_add]
            have hP_eq : p ^ r = P := rfl
            have hP3_eq : p ^ (r + 2 * r) = P ^ 3 := by simp only [P]; rw [← pow_mul]; congr 1; ring
            rw [hP_eq, hP3_eq, add_comm P (P ^ 3)]
            exact (by simpa using hpow1.mul_left P).add_left (P ^ 3)
          · refine ⟨4 * r, hd0_sh.trans ?_⟩
            have hmul : P ^ 3 * (P + P ^ 3) = P ^ 4 + p ^ (6 * r) := by rw [h6r]; ring
            rw [hmul]
            have h1 : P ^ 4 + p ^ (6 * r) ≡ 1 + P ^ 4 [MOD p ^ (6 * r) - 1] := by
              rw [add_comm 1 (P ^ 4)]; exact hpow1.add_left (P ^ 4)
            exact h1.trans h14
      rcases hd0_form with ⟨a, ha⟩
      set i := (j0 + a) % (6 * r)
      refine ⟨i, Nat.mod_lt _ (by omega), ?_⟩
      have h1 : d ≡ p ^ (j0 + a) * (1 + p ^ (2 * r)) [MOD p ^ (6 * r) - 1] := by
        rw [pow_add, mul_assoc]; exact hd_from_d0.trans (ha.mul_left _)
      have hpow_red : p ^ (j0 + a) ≡ p ^ i [MOD p ^ (6 * r) - 1] := by
        have hdiv : j0 + a = i + 6 * r * ((j0 + a) / (6 * r)) := (Nat.mod_add_div (j0 + a) (6 * r)).symm
        rw [hdiv, pow_add]; simpa using (hpow_mod_6r ((j0 + a) / (6 * r))).mul_left (p ^ i)
      have h2 : p ^ i * (1 + p ^ (2 * r)) = p ^ i + p ^ (i + 2 * r) := by
        rw [mul_add, mul_one, ← pow_add]
      rw [← h2]; exact h1.trans (hpow_red.mul_right _)
    rcases hcrt with hcase | ⟨d', hd'1, hd'2, hd'shift, hcase'⟩
    · rcases basePCase_n6_or_n12_violates hp (by omega) hr hcase with h14 | h13 | hviol
      · exact Or.inr (Or.inr (Or.inl (hlift_DO d0 (Or.inl h14) (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inl (hlift_DO d0 (Or.inr h13) (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (violatesStickelberger_of_p_shift hp.two_le (by omega) hd1 hd2 hd0.1 hd0.2 hshift hviol)))
    · rcases basePCase_n6_or_n12_violates hp (by omega) hr hcase' with h14 | h13 | hviol
      · exact Or.inr (Or.inr (Or.inl (hlift_DO d' (Or.inl h14) (Or.inr hd'shift))))
      · exact Or.inr (Or.inr (Or.inl (hlift_DO d' (Or.inr h13) (Or.inr hd'shift))))
      · have hviol0 : ViolatesStickelberger p (6 * r) d0 := by
          apply violatesStickelberger_of_p_shift (k := 3 * r) hp.two_le (by omega) hd0.1 hd0.2 hd'1 (by rwa [h6r])
          · rw [h6r, h3r]; exact hd'shift
          · exact hviol
        exact Or.inr (Or.inr (Or.inr (violatesStickelberger_of_p_shift hp.two_le (by omega) hd1 hd2 hd0.1 hd0.2 hshift hviol0)))

end DembowskiOstromPlanar

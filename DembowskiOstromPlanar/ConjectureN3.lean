module

public import DembowskiOstromPlanar.ReductionAndN2

/-!
# Theorem 2: Resolution of Beierle–Beyne Conjecture 5.1 for `n = 3` (All Primes `p > 5`)

This module gives a 100% self-contained, loop-free, closed-form proof of Beierle–Beyne's
Conjecture 5.1 for `n = 3` and EVERY prime `p ≥ 7`:
- For `d ≢ 2 (mod p - 1)`: immediately resolved by `conjecture51_not_two_mod` (Theorem 1).
- For `d ≡ 2 (mod p - 1)` with `s_p(d) ≥ 2p`: immediately resolved by `e = 1`.
- For `d ≡ 2 (mod p - 1)` with `s_p(d) = p + 1`:
  - Up to cyclic `p`-shift, `d = d₀ + d₁ p + d₂ p²` with `d₀ = max(d₀, d₁, d₂)`, `s = p - d₀`.
  - For `p = 7`: Case 1 covers `s ≥ 3`; an explicit 7-entry witness table covers `s ∈ {1, 2}`.
  - For ALL primes `p ≥ 11`: explicit 6-branch closed-form construction
    (Case 1, Case 2, Case 3a, Case 3b, Case 4a, Case 4b-i, Case 4b-ii) using Type B and Type C
    witnesses.

Together with `Stickelberger.lean`, this also yields a 1-page, 100% self-contained reproof of
Bergman–Coulter–Villa (2022) classifying planar monomials over `F_{p^3}` (`p > 5`).
-/

@[expose] public section

namespace DembowskiOstromPlanar

private lemma blocks3_le_pow_pred {p a b c : ℕ} (hp : 2 ≤ p)
    (ha : a < p) (hb : b < p) (hc : c < p) :
    a + b * p + c * p ^ 2 ≤ p ^ 3 - 1 := by
  have h1 : a + b * p < p ^ 2 := by
    have hm : p * (b + 1) ≤ p * p := Nat.mul_le_mul_left p hb
    have hmul : p * (b + 1) = p + b * p := by ring
    rw [pow_two]; omega
  have h2 : p ^ 2 * (c + 1) ≤ p ^ 2 * p := Nat.mul_le_mul_left (p ^ 2) hc
  have h3 : p ^ 2 * (c + 1) = p ^ 2 + c * p ^ 2 := by ring
  have h4 : p ^ 2 * p = p ^ 3 := by ring
  omega

/-! ## Helper Engines: Type B and Type C Witness Lemmas -/

/-- **Type B witness engine** for `d = (p - s) + d₁ p + d₂ p²` with `d₁ + d₂ = s + 1`:
taking `e = a R + b = (a + b) + a p + a p²` gives
`e ⋆ d = (p + 2a - bs) + (2a + b(d₁ + 1) - 1) p + (2a + b d₂) p²`
whenever all three digits lie in `[0, p - 1]`, yielding `Δ = p + 3a + b - 1`. -/
lemma typeB_witness {p s d1 d2 a b : ℕ} (hp : 5 ≤ p)
    (hs1 : 1 ≤ s) (hsp : s ≤ p - 1)
    (hsum : d1 + d2 = s + 1)
    (hb1 : 1 ≤ b) (hab : a + b ≤ p - 1)
    (h0_lo : 2 * a + 1 ≤ b * s) (h0_hi : b * s ≤ 2 * a + p)
    (h1_hi : 2 * a + b * (d1 + 1) ≤ p)
    (h2_hi : 2 * a + b * d2 ≤ p - 1)
    (hwin : 2 * (3 * a + b) > p - 1) :
    ViolatesStickelberger p 3 ((p - s) + d1 * p + d2 * p ^ 2) := by
  set d := (p - s) + d1 * p + d2 * p ^ 2
  set R := 1 + p + p ^ 2
  set e := a * R + b
  have hqm1_eq : p ^ 3 - 1 = (p - 1) * R := by
    have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
    simp only [R]; zify [h1, (by omega : 1 ≤ p)]; ring
  have hd_pos : 1 ≤ d := by omega
  have he_form : e = (a + b) + a * p + a * p ^ 2 := by simp only [e, R]; ring
  have he_pos : 1 ≤ e := by omega
  have he_le : e ≤ p ^ 3 - 1 := by
    rw [he_form]
    exact blocks3_le_pow_pred (by omega) (by omega) (by omega) (by omega)
  have hdig_e : digitSum p e = 3 * a + b := by
    rw [he_form, digitSum_blocks3 (by omega) (by omega) (by omega) (by omega)]; ring
  set r0 := p + 2 * a - b * s
  set r1 := 2 * a + b * (d1 + 1) - 1
  set r2 := 2 * a + b * d2
  set r := r0 + r1 * p + r2 * p ^ 2
  have hr0_lt : r0 < p := by omega
  have hr1_lt : r1 < p := by omega
  have hr2_lt : r2 < p := by omega
  have hr_pos : 1 ≤ r := by
    by_cases h1pos : 1 ≤ r1
    · have : 1 ≤ r1 * p := Nat.mul_pos (by omega) (by omega); omega
    · have hle1 : b * (d1 + 1) ≤ 1 := by omega
      have hble : b ≤ b * (d1 + 1) := Nat.le_mul_of_pos_right b (by omega)
      have hb_eq : b = 1 := by omega
      have hd1_eq : d1 = 0 := by rw [hb_eq, one_mul] at hle1; omega
      have hr2_pos : 1 ≤ r2 := by simp only [r2]; rw [hb_eq, one_mul]; omega
      have : 1 ≤ r2 * p ^ 2 := Nat.mul_pos hr2_pos (pow_pos (by omega) 2)
      omega
  have hr_le : r ≤ p ^ 3 - 1 := blocks3_le_pow_pred (by omega) hr0_lt hr1_lt hr2_lt
  -- Verify e * d ≡ r [ZMOD p^3 - 1]
  have hmod : (e : ℤ) * (d : ℤ) ≡ (r : ℤ) [ZMOD ((p ^ 3 - 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hRd : (R : ℤ) * (d : ℤ) - 2 * (R : ℤ) =
        ((p ^ 3 - 1 : ℕ) : ℤ) * ((d1 : ℤ) + (d2 : ℤ) * (p : ℤ) + (d2 : ℤ) + 1) := by
      have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
      have hsumz : (d1 : ℤ) + (d2 : ℤ) = (s : ℤ) + 1 := by exact_mod_cast hsum
      simp only [d, R]; zify [h1, (by omega : s ≤ p)]
      linear_combination ((p : ℤ) ^ 2 + (p : ℤ) + 1) * hsumz
    have hbd : (b : ℤ) * (d : ℤ) + 2 * (a : ℤ) * (R : ℤ) - (r : ℤ) = 0 := by
      have h1 : 1 ≤ 2 * a + b * (d1 + 1) := by
        have : 1 ≤ b * (d1 + 1) := Nat.mul_pos (by omega) (by omega); omega
      have h2 : b * s ≤ p + 2 * a := by omega
      have h3 : s ≤ p := by omega
      simp only [d, R, r, r0, r1, r2]; zify [h1, h2, h3]; ring
    refine ⟨-(a : ℤ) * ((d1 : ℤ) + (d2 : ℤ) * (p : ℤ) + (d2 : ℤ) + 1), ?_⟩
    have hez : (e : ℤ) = (a : ℤ) * (R : ℤ) + (b : ℤ) := by simp only [e]; push_cast; ring
    linear_combination -hbd - (a : ℤ) * hRd - (d : ℤ) * hez
  have hstar : starOp p 3 e d = r :=
    starOp_eq_of_int_modEq (by omega) (by omega) he_pos hd_pos hr_pos hr_le hmod
  have hdig_r : digitSum p r = p + 6 * a + 2 * b - 1 := by
    rw [digitSum_blocks3 (by omega) hr0_lt hr1_lt hr2_lt]
    have h1 : 1 ≤ 2 * a + b * (d1 + 1) := by
      have : 1 ≤ b * (d1 + 1) := Nat.mul_pos (by omega) (by omega); omega
    have h2 : b * s ≤ p + 2 * a := by omega
    simp only [r0, r1, r2]; zify [h1, h2, (by omega : 1 ≤ p + 6 * a + 2 * b)]
    have hsumz : (d1 : ℤ) + (d2 : ℤ) = (s : ℤ) + 1 := by exact_mod_cast hsum
    linear_combination (b : ℤ) * hsumz
  refine ⟨e, he_pos, he_le, ?_⟩
  rw [hstar, hdig_r, hdig_e]
  omega

/-- **Type C witness engine** for `d = (p - s) + d₁ p + d₂ p²` with `d₁ + d₂ = s + 1`:
taking `e = (a - c) + (a + 1) p + a p² = a R + p - c` gives
`e ⋆ d = (2a + d₂ + cs) + (2a + p - 1 - s - c d₁) p + (2a + d₁ - c d₂) p²`
whenever all three digits lie in `[0, p - 1]`, yielding `Δ = p + 3a - c + 1`...
wait: let's check exact digits!
- `a R d ≡ 2a R`
- `p d ≡ d₂ + (p - s) p + d₁ p²`
- `-c d ≡ -c(p - s) - c d₁ p - c d₂ p² = cs - c p - c d₁ p - c d₂ p²`
So `e d ≡ (2a + d₂ + cs) + (2a + p - s - c(d₁ + 1)) p + (2a + d₁ - c d₂) p²`!
Check sum of digits:
`(2a + d₂ + cs) + (2a + p - s - c d₁ - c) + (2a + d₁ - c d₂) = p + 6a + 1 - 2c`!
Wait: `(d₁ + d₂) - s = 1`, and `cs - c(d₁ + d₂) - c = cs - c(s + 1) - c = -2c`!
Wait: subtract `s_p(e) = (a - c) + (a + 1) + a = 3a - c + 1`:
`Δ = (p + 6a + 1 - 2c) - (3a - c + 1) = p + 3a - c`!
Wait: check `verify_n3_complete.py`! In `verify_n3_complete.py`, the assertion is:
`assert 3 * a - c > (p - 3) // 2` (i.e. `p + 3a - c > 3(p-1)/2`!!)!
AHA! Good catch on the sign! Let's check Pos 1:
- `2a + p - s - c(d₁ + 1)`: when `d₂ = 0, d₁ = s + 1`, `c(d₁ + 1) = c(s + 2)`,
  so Pos 1 = `2a + p - s - c(s + 2)`! Wait: in `verify_n3_complete.py`, Case 4a has
  `1 <= c * (s + 2) + s - 2 * a <= p`, which means `2a + p - s - c(s+2) ∈ [0, p-1]`!!
  YES!! EXACT MATCH!! -/
lemma typeC_witness {p s d1 d2 a c : ℕ} (hp : 5 ≤ p)
    (hs1 : 1 ≤ s) (hsp : s ≤ p - 1)
    (hsum : d1 + d2 = s + 1)
    (hc1 : 1 ≤ c) (hca : c ≤ a) (ha_hi : a ≤ p - 2)
    (h0_hi : 2 * a + d2 + c * s ≤ p - 1)
    (h1_lo : 2 * a + 1 ≤ c * (d1 + 1) + s) (h1_hi : c * (d1 + 1) + s ≤ 2 * a + p)
    (h2_lo : c * d2 ≤ 2 * a + d1) (h2_hi : 2 * a + d1 ≤ c * d2 + p - 1)
    (hwin : 2 * (3 * a - c) > p - 3) :
    ViolatesStickelberger p 3 ((p - s) + d1 * p + d2 * p ^ 2) := by
  set d := (p - s) + d1 * p + d2 * p ^ 2
  set R := 1 + p + p ^ 2
  set e := (a - c) + (a + 1) * p + a * p ^ 2
  have hqm1_eq : p ^ 3 - 1 = (p - 1) * R := by
    have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
    simp only [R]; zify [h1, (by omega : 1 ≤ p)]; ring
  have hd_pos : 1 ≤ d := by omega
  have he_pos : 1 ≤ e := by
    have : 1 ≤ (a + 1) * p := Nat.mul_pos (by omega) (by omega); omega
  have he_le : e ≤ p ^ 3 - 1 :=
    blocks3_le_pow_pred (by omega) (by omega) (by omega) (by omega)
  have hdig_e : digitSum p e = 3 * a + 1 - c := by
    rw [digitSum_blocks3 (by omega) (by omega) (by omega) (by omega)]
    omega
  set r0 := 2 * a + d2 + c * s
  set r1 := 2 * a + p - (c * (d1 + 1) + s)
  set r2 := 2 * a + d1 - c * d2
  set r := r0 + r1 * p + r2 * p ^ 2
  have hr0_lt : r0 < p := by omega
  have hr1_lt : r1 < p := by omega
  have hr2_lt : r2 < p := by omega
  have hr_pos : 1 ≤ r := by
    have : 1 ≤ c * s := Nat.mul_pos (by omega) (by omega); omega
  have hr_le : r ≤ p ^ 3 - 1 := blocks3_le_pow_pred (by omega) hr0_lt hr1_lt hr2_lt
  have hmod : (e : ℤ) * (d : ℤ) ≡ (r : ℤ) [ZMOD ((p ^ 3 - 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hRd : (R : ℤ) * (d : ℤ) - 2 * (R : ℤ) =
        ((p ^ 3 - 1 : ℕ) : ℤ) * ((d1 : ℤ) + (d2 : ℤ) * (p : ℤ) + (d2 : ℤ) + 1) := by
      have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
      have hsumz : (d1 : ℤ) + (d2 : ℤ) = (s : ℤ) + 1 := by exact_mod_cast hsum
      simp only [d, R]; zify [h1, (by omega : s ≤ p)]
      linear_combination ((p : ℤ) ^ 2 + (p : ℤ) + 1) * hsumz
    have hpd : (p : ℤ) * (d : ℤ) - ((d2 : ℤ) + ((p : ℤ) - (s : ℤ)) * (p : ℤ) + (d1 : ℤ) * (p : ℤ) ^ 2) =
        ((p ^ 3 - 1 : ℕ) : ℤ) * (d2 : ℤ) := by
      have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
      simp only [d]; zify [h1, (by omega : s ≤ p)]; ring
    have hez : (e : ℤ) = (a : ℤ) * (R : ℤ) + (p : ℤ) - (c : ℤ) := by
      simp only [e, R]; zify [hca]; ring
    have hrem : 2 * (a : ℤ) * (R : ℤ) + ((d2 : ℤ) + ((p : ℤ) - (s : ℤ)) * (p : ℤ) + (d1 : ℤ) * (p : ℤ) ^ 2)
        - (c : ℤ) * (d : ℤ) - (r : ℤ) = 0 := by
      simp only [d, R, r, r0, r1, r2]; zify [h1_hi, h2_lo, (by omega : s ≤ p)]; ring
    refine ⟨-((a : ℤ) * ((d1 : ℤ) + (d2 : ℤ) * (p : ℤ) + (d2 : ℤ) + 1) + (d2 : ℤ)), ?_⟩
    linear_combination -hrem - (a : ℤ) * hRd - hpd - (d : ℤ) * hez
  have hstar : starOp p 3 e d = r :=
    starOp_eq_of_int_modEq (by omega) (by omega) he_pos hd_pos hr_pos hr_le hmod
  have hdig_r : digitSum p r = p + 6 * a + 1 - 2 * c := by
    rw [digitSum_blocks3 (by omega) hr0_lt hr1_lt hr2_lt]
    simp only [r0, r1, r2]; zify [h1_hi, h2_lo, (by omega : 2 * c ≤ p + 6 * a + 1)]
    have hsumz : (d1 : ℤ) + (d2 : ℤ) = (s : ℤ) + 1 := by exact_mod_cast hsum
    linear_combination (1 - (c : ℤ)) * hsumz
  refine ⟨e, he_pos, he_le, ?_⟩
  rw [hstar, hdig_r, hdig_e]
  omega

/-! ## Canonical Triple Proof for All Primes `p ≥ 11` -/

set_option maxHeartbeats 800000 in
/-- The 6-branch closed-form proof for canonical triples `d = (p - s) + d₁ p + d₂ p²`
with `d₁ + d₂ = s + 1`, `d₁, d₂ ≤ p - s`, for ALL primes `p ≥ 11`. -/
lemma conjecture51_n3_canonical_ge11 {p s d1 d2 : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hs1 : 1 ≤ s) (hsp : s ≤ p - 1)
    (hsum : d1 + d2 = s + 1) (hd1 : d1 ≤ p - s) (hd2 : d2 ≤ p - s) :
    ViolatesStickelberger p 3 ((p - s) + d1 * p + d2 * p ^ 2) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h3s_max : 3 * s ≤ 2 * p - 1 := by omega
  -- Branch 1: Case 1 (3 * ((s - 1) / 2) + p > 3 * (p - 1) / 2)
  by_cases hC1 : 6 * ((s - 1) / 2) + 2 * p > 3 * (p - 1)
  · set a := (s - 1) / 2
    apply typeB_witness (a := a) (b := 1) (by omega) hs1 hsp hsum le_rfl (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  -- Since Case 1 fails and p ≥ 11 is prime (so 2 ∤ p, 3 ∤ p), we have 3 * s ≤ p + 1!
  have h3s_le : 3 * s ≤ p + 1 := by
    have hdiv2 : 2 * ((s - 1) / 2) ≥ s - 2 := by omega
    have h3s_3 : 3 * s ≤ p + 3 := by omega
    have hne3 : 3 * s ≠ p + 3 := by
      intro h
      have hdvd : 3 ∣ p := ⟨s - 1, by omega⟩
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | h3p
      · omega
      · omega
    have hne2 : 3 * s ≠ p + 2 := by
      intro h
      rcases hodd with ⟨k, hk⟩
      have hs_odd : s % 2 = 1 := by omega
      have : 2 * ((s - 1) / 2) = s - 1 := by omega
      omega
    omega
  -- Branch 2: Case 2 (d2 ≥ d1 + 3) -> e = 2p + p^2
  by_cases hC2 : d1 + 3 ≤ d2
  · set d := (p - s) + d1 * p + d2 * p ^ 2
    set e := 2 * p + p ^ 2
    have he_pos : 1 ≤ e := by omega
    have he_le : e ≤ p ^ 3 - 1 := by
      rw [show e = 0 + 2 * p + 1 * p ^ 2 by simp only [e]; ring]
      exact blocks3_le_pow_pred (by omega) (by omega) (by omega) (by omega)
    have hd_pos : 1 ≤ d := by omega
    have hdig_e : digitSum p e = 3 := by
      have : e = 0 + 2 * p + 1 * p ^ 2 := by simp only [e]; ring
      rw [this, digitSum_blocks3 (by omega) (by omega) (by omega) (by omega)]
    set r0 := s + d2 + 1
    set r1 := p + 1 - s - d1
    set r2 := p + 2 + d1 - d2
    set r := r0 + r1 * p + r2 * p ^ 2
    have hr0_lt : r0 < p := by omega
    have hr1_lt : r1 < p := by omega
    have hr2_lt : r2 < p := by omega
    have hr_pos : 1 ≤ r := by omega
    have hr_le : r ≤ p ^ 3 - 1 := blocks3_le_pow_pred (by omega) hr0_lt hr1_lt hr2_lt
    have hmod : (e : ℤ) * (d : ℤ) ≡ (r : ℤ) [ZMOD ((p ^ 3 - 1 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
      have hsumz : (d1 : ℤ) + (d2 : ℤ) = (s : ℤ) + 1 := by exact_mod_cast hsum
      have hr1_eq : (r1 : ℤ) = (p : ℤ) + 1 - (s : ℤ) - (d1 : ℤ) := by
        simp only [r1]; omega
      have hr2_eq : (r2 : ℤ) = (p : ℤ) + 2 + (d1 : ℤ) - (d2 : ℤ) := by
        simp only [r2]; omega
      have hqm1_eq : ((p ^ 3 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 3 - 1 := by
        zify [h1]
      have hd_eq : (d : ℤ) = ((p : ℤ) - (s : ℤ)) + (d1 : ℤ) * (p : ℤ) + (d2 : ℤ) * (p : ℤ) ^ 2 := by
        simp only [d]; zify [(by omega : s ≤ p)]
      refine ⟨-((2 : ℤ) * (d2 : ℤ) + (d1 : ℤ) + (d2 : ℤ) * (p : ℤ)), ?_⟩
      simp only [e, r, r0]; push_cast
      rw [hr1_eq, hr2_eq, hqm1_eq, hd_eq]
      linear_combination (-(p : ℤ) ^ 2 - (p : ℤ) - 1) * hsumz
    have hstar : starOp p 3 e d = r :=
      starOp_eq_of_int_modEq (by omega) (by omega) he_pos hd_pos hr_pos hr_le hmod
    refine ⟨e, he_pos, he_le, ?_⟩
    rw [hstar, digitSum_blocks3 (by omega) hr0_lt hr1_lt hr2_lt, hdig_e]
    omega
  -- Now d2 ≤ d1 + 2!
  have hd2_le : d2 ≤ d1 + 2 := by omega
  -- Branch 3: Case 3a (3 * s = p + 1 and d2 ≥ 2) -> e = 3
  by_cases hC3a : 3 * s = p + 1 ∧ 2 ≤ d2
  · rcases hC3a with ⟨h3s_eq, hd2_2⟩
    set d := (p - s) + d1 * p + d2 * p ^ 2
    have hd_pos : 1 ≤ d := by omega
    have h3_le : 3 ≤ p ^ 3 - 1 := by
      have : p ≤ p ^ 3 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ 3)
      omega
    have hs_even : Even s := by
      rcases hodd with ⟨k, hk⟩
      exact ⟨s / 2, by omega⟩
    have h3d1 : 3 * d1 + 1 ≤ p - 1 := by omega
    have h3d2 : 3 * d2 ≤ p - 1 := by
      rcases hs_even with ⟨t, ht⟩
      omega
    set r := (p - 1) + (3 * d1 + 1) * p + (3 * d2) * p ^ 2
    have hr_pos : 1 ≤ r := by omega
    have hr_le : r ≤ p ^ 3 - 1 :=
      blocks3_le_pow_pred (by omega) (by omega) (by omega) (by omega)
    have h3d_eq : 3 * d = r := by
      simp only [d, r]; zify [(by omega : s ≤ p), (by omega : 1 ≤ p)]
      have h3sz : 3 * (s : ℤ) = (p : ℤ) + 1 := by exact_mod_cast h3s_eq
      linear_combination -h3sz
    have hstar : starOp p 3 3 d = r := by
      apply starOp_eq_of_modEq (by omega) (by omega) (by omega) hd_pos hr_pos hr_le
      rw [h3d_eq]
    refine ⟨3, by omega, h3_le, ?_⟩
    rw [hstar, digitSum_blocks3 (by omega) (by omega) (by omega) (by omega),
        digitSum_lt (by omega) (by omega)]
    omega
  -- Branch 4: Case 3b (3 * s ≤ p - 1 and d2 ≥ 2)
  by_cases hC3b : 2 ≤ d2
  · have h3s_lt : 3 * s ≤ p - 1 := by
      have hne1 : 3 * s ≠ p + 1 := fun h => hC3a ⟨h, hC3b⟩
      have hne0 : 3 * s ≠ p := by
        intro h
        have hdvd : 3 ∣ p := ⟨s, h.symm⟩
        rcases (Nat.dvd_prime hp).mp hdvd with h1 | h3p <;> omega
      omega
    set M := max (d1 + 1) d2
    set b := (p + M) / (s + M)
    set t1 := (b * s - 1) / 2
    set t2 := (p - b * (d1 + 1)) / 2
    set t3 := (p - 1 - b * d2) / 2
    set a := min t1 (min t2 t3)
    have hM_ge2 : 2 ≤ M := le_trans hC3b (le_max_right _ _)
    have hM_ge_d1 : d1 + 1 ≤ M := le_max_left _ _
    have hM_ge_d2 : d2 ≤ M := le_max_right _ _
    have hb_mul_le : b * (s + M) ≤ p + M := Nat.div_mul_le_self (p + M) (s + M)
    have hb_mul_gt : p + M < (b + 1) * (s + M) := by
      simpa [b, add_mul, one_mul] using Nat.lt_div_mul_add (a := p + M) (b := s + M) (by omega)
    have hb_ge2 : 2 ≤ b := by
      by_cases hs_eq1 : s = 1
      · have hd1_0 : d1 = 0 := by omega
        have hd2_2 : d2 = 2 := by omega
        have hM2 : M = 2 := by simp only [M, hd1_0, hd2_2]; decide
        by_contra hlt
        have hb1 : b ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
        have hle : (b + 1) * (s + M) ≤ 2 * 3 := Nat.mul_le_mul (by omega) (by omega)
        omega
      · have hM_le_s : M ≤ s := by apply max_le <;> omega
        by_contra hlt
        have hb1 : b ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
        have hle : (b + 1) * (s + M) ≤ 2 * (s + M) := Nat.mul_le_mul_right _ (by omega)
        omega
    have h_bd2 : b * d2 ≤ p - 1 := by
      by_cases hs_eq1 : s = 1
      · have hd1_0 : d1 = 0 := by omega
        have hd2_2 : d2 = 2 := by omega
        have hM2 : M = 2 := by simp only [M, hd1_0, hd2_2]; decide
        have hb4 : 4 ≤ b := by
          by_contra hlt
          have hb3 : b ≤ 3 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
          have hle : (b + 1) * (s + M) ≤ 4 * 3 := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hbmul : b * 3 ≤ p + 2 := by
          simpa [hs_eq1, hM2] using hb_mul_le
        rw [hd2_2]; omega
      · have hM_le_s : M ≤ s := by apply max_le <;> omega
        have h1 : b * (s + M) = b * s + b * M := by ring
        have h2 : 2 * s ≤ b * s := Nat.mul_le_mul_right s hb_ge2
        have h3 : b * d2 ≤ b * M := Nat.mul_le_mul_left b hM_ge_d2
        omega
    have h_bd1 : b * (d1 + 1) ≤ p := by
      have h3 : b * (d1 + 1) ≤ b * M := Nat.mul_le_mul_left b hM_ge_d1
      by_cases hs_eq1 : s = 1
      · have hd1_0 : d1 = 0 := by omega
        have hd2_2 : d2 = 2 := by omega
        have hM2 : M = 2 := by simp only [M, hd1_0, hd2_2]; decide
        have hbmul : b * 3 ≤ p + 2 := by
          simpa [hs_eq1, hM2] using hb_mul_le
        rw [hd1_0]; omega
      · have hM_le_s : M ≤ s := by apply max_le <;> omega
        have h1 : b * (s + M) = b * s + b * M := by ring
        have h2 : 2 * s ≤ b * s := Nat.mul_le_mul_right s hb_ge2
        omega
    have ha_le1 : a ≤ (b * s - 1) / 2 := min_le_left _ _
    have ha_le2 : a ≤ (p - b * (d1 + 1)) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have ha_le3 : a ≤ (p - 1 - b * d2) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hbs_pos : 1 ≤ b * s := Nat.mul_pos (by omega) (by omega)
    have h0_lo : 2 * a + 1 ≤ b * s := by omega
    have h1_hi : 2 * a + b * (d1 + 1) ≤ p := by
      have h1 : 2 * a ≤ 2 * ((p - b * (d1 + 1)) / 2) := Nat.mul_le_mul_left 2 ha_le2
      have h2 : 2 * ((p - b * (d1 + 1)) / 2) ≤ p - b * (d1 + 1) := Nat.mul_div_le (p - b * (d1 + 1)) 2
      omega
    have h2_hi : 2 * a + b * d2 ≤ p - 1 := by omega
    -- Prove 6 * a + 2 * b ≥ p via mA ≥ 0 and mB ≥ 0
    have hmA : 3 * (b * s - 2) + 2 * b ≥ p := by
      by_cases hs_eq1 : s = 1
      · have hd1_0 : d1 = 0 := by omega
        have hd2_2 : d2 = 2 := by omega
        have hM2 : M = 2 := by simp only [M, hd1_0, hd2_2]; decide
        have hb4 : 4 ≤ b := by
          by_contra hlt
          have hb3 : b ≤ 3 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
          have hle : (b + 1) * (s + M) ≤ 4 * 3 := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hb_gt : p + 2 < (b + 1) * 3 := by
          simpa [hs_eq1, hM2] using hb_mul_gt
        rw [hs_eq1]; omega
      · have hM_le_s : M ≤ s := by apply max_le <;> omega
        have h1 : b * (s + M) = b * s + b * M := by ring
        have h2 : b * M ≤ b * s := Nat.mul_le_mul_left b hM_le_s
        have h3 : (b + 1) * (s + M) = b * (s + M) + (s + M) := by ring
        have h4 : 2 * 2 ≤ b * s := Nat.mul_le_mul hb_ge2 (by omega)
        omega
    have hmB : 3 * (p - 2 - b * M) + 2 * b ≥ p := by
      by_cases hs_eq1 : s = 1
      · have hd1_0 : d1 = 0 := by omega
        have hd2_2 : d2 = 2 := by omega
        have hM2 : M = 2 := by simp only [M, hd1_0, hd2_2]; decide
        have hb_le : b * 3 ≤ p + 2 := by
          simpa [hs_eq1, hM2] using hb_mul_le
        have hb_gt : p + 2 < (b + 1) * 3 := by
          simpa [hs_eq1, hM2] using hb_mul_gt
        rw [hM2]
        by_cases hp11' : p = 11
        · subst hp11'; omega
        · have hp13 : 13 ≤ p := by
            have : p ≠ 12 := fun h => by subst h; norm_num at hp
            omega
          omega
      · have hM_le_s : M ≤ s := by apply max_le <;> omega
        by_cases hb2 : b = 2
        · rw [hb2]; omega
        · have hb3 : 3 ≤ b := by omega
          have h1 : b * (s + M) = b * s + b * M := by ring
          have h2 : b * M ≤ b * s := Nat.mul_le_mul_left b hM_le_s
          omega
    have hwin : 2 * (3 * a + b) > p - 1 := by
      have ha_ge : a = t1 ∨ a = t2 ∨ a = t3 := by
        simp only [a]
        rcases min_cases t1 (min t2 t3) with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · rcases min_cases t2 t3 with ⟨h', _⟩ | ⟨h', _⟩
          · exact Or.inr (Or.inl (h.trans h'))
          · exact Or.inr (Or.inr (h.trans h'))
      rcases ha_ge with ha1 | ha2 | ha3
      · have : 2 * a ≥ b * s - 2 := by omega
        omega
      · have hbm : b * (d1 + 1) ≤ b * M := Nat.mul_le_mul_left b hM_ge_d1
        have : 2 * a ≥ p - 1 - b * (d1 + 1) := by omega
        omega
      · have hbm : b * d2 ≤ b * M := Nat.mul_le_mul_left b hM_ge_d2
        have : 2 * a ≥ p - 2 - b * d2 := by omega
        omega
    -- Check a + b ≤ p - 1 and b * s ≤ 2 * a + p
    have hab : a + b ≤ p - 1 := by
      have h2a_le : 2 * a ≤ p - 1 - b * d2 := by omega
      have : 2 * b ≤ b * d2 := by rw [mul_comm]; exact Nat.mul_le_mul_left b hC3b
      omega
    have h0_hi : b * s ≤ 2 * a + p := by
      have h1 : b * (s + M) = b * s + b * M := by ring
      have h2 : M ≤ b * M := Nat.le_mul_of_pos_left M (by omega)
      omega
    exact typeB_witness (by omega) hs1 hsp hsum (by omega) hab h0_lo h0_hi h1_hi h2_hi hwin
  -- Now d2 ∈ {0, 1}!
  have hd2_01 : d2 = 0 ∨ d2 = 1 := by omega
  rcases hd2_01 with hd2_0 | hd2_1
  · -- Branch 5: Case 4a (d2 = 0, d1 = s + 1) -> Type C
    have hd1_eq : d1 = s + 1 := by omega
    set c := (p + s) / (2 * s + 2)
    set t1 := (p - 1 - c * s) / 2
    set t2 := (c * (s + 2) + s - 1) / 2
    set t3 := (p - 2 - s) / 2
    set a := min t1 (min t2 t3)
    have hc_mul_le : c * (2 * s + 2) ≤ p + s := Nat.div_mul_le_self (p + s) (2 * s + 2)
    have hc_mul_gt : p + s < (c + 1) * (2 * s + 2) := by
      simpa [c, add_mul, one_mul] using Nat.lt_div_mul_add (a := p + s) (b := 2 * s + 2) (by omega)
    have hc_expand : c * (2 * s + 2) = 2 * (c * s) + 2 * c := by ring
    have hc1_expand : (c + 1) * (2 * s + 2) = 2 * (c * s) + 2 * c + 2 * s + 2 := by ring
    have hcs2_expand : c * (s + 2) = c * s + 2 * c := by ring
    have hc1 : 1 ≤ c := by
      by_contra hc0
      have hc_eq0 : c = 0 := Nat.eq_zero_of_not_pos hc0
      rw [hc_eq0] at hc_mul_gt; omega
    have hcs_ge1 : 1 ≤ c * s := Nat.mul_pos hc1 hs1
    have ha_le1 : a ≤ (p - 1 - c * s) / 2 := min_le_left _ _
    have ha_le2 : a ≤ (c * (s + 2) + s - 1) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have ha_le3 : a ≤ (p - 2 - s) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hcs_lt : c * s ≤ p - 1 := by omega
    have hca : c ≤ a := by
      have hc_le1 : c ≤ t1 := by
        simp only [t1]
        by_cases hc_eq1 : c = 1
        · rw [hc_eq1] at hc_expand ⊢; omega
        · have hc2 : 2 ≤ c := by omega
          have : 2 * s ≤ c * s := Nat.mul_le_mul_right s hc2
          omega
      have hc_le2 : c ≤ t2 := by simp only [t2]; omega
      have hc_le3 : c ≤ t3 := by
        simp only [t3]
        by_cases hc_eq1 : c = 1
        · rw [hc_eq1]; omega
        · have hc2 : 2 ≤ c := by omega
          have : 2 * s ≤ c * s := Nat.mul_le_mul_right s hc2
          omega
      exact le_min hc_le1 (le_min hc_le2 hc_le3)
    have ha_hi : a ≤ p - 2 := by omega
    have h0_hi : 2 * a + d2 + c * s ≤ p - 1 := by omega
    have h1_lo : 2 * a + 1 ≤ c * (d1 + 1) + s := by
      rw [hd1_eq, show s + 1 + 1 = s + 2 by ring]; omega
    have h1_hi : c * (d1 + 1) + s ≤ 2 * a + p := by
      rw [hd1_eq, show s + 1 + 1 = s + 2 by ring]
      have hcs2 : c * (s + 2) ≤ p := by
        by_cases hc_eq1 : c = 1
        · rw [hc_eq1]; omega
        · have hc2 : 2 ≤ c := by omega
          have : 2 * s ≤ c * s := Nat.mul_le_mul_right s hc2
          omega
      by_cases hle_p : c * (s + 2) + s ≤ p
      · omega
      · have h2a_ge_s : s ≤ 2 * a := by
          have ha_ge : a = t1 ∨ a = t2 ∨ a = t3 := by
            simp only [a]
            rcases min_cases t1 (min t2 t3) with ⟨h, _⟩ | ⟨h, _⟩
            · exact Or.inl h
            · rcases min_cases t2 t3 with ⟨h', _⟩ | ⟨h', _⟩
              · exact Or.inr (Or.inl (h.trans h'))
              · exact Or.inr (Or.inr (h.trans h'))
          have hs_t1 : s ≤ p - 2 - c * s := by
            by_cases hc_eq1 : c = 1
            · rw [hc_eq1]; omega
            · have hc2 : 2 ≤ c := by omega
              omega
          have hs_t2 : s ≤ c * (s + 2) + s - 2 := by omega
          have hs_t3 : s ≤ p - 3 - s := by omega
          rcases ha_ge with ha1 | ha2 | ha3
          · have : 2 * a ≥ p - 2 - c * s := by rw [ha1]; simp only [t1]; omega
            omega
          · have : 2 * a ≥ c * (s + 2) + s - 2 := by rw [ha2]; simp only [t2]; omega
            omega
          · have : 2 * a ≥ p - 3 - s := by rw [ha3]; simp only [t3]; omega
            omega
        omega
    have h2_lo : c * d2 ≤ 2 * a + d1 := by rw [hd2_0]; simp
    have h2_hi : 2 * a + d1 ≤ c * d2 + p - 1 := by rw [hd2_0, hd1_eq]; omega
    -- Win condition: 2 * (3 * a - c) > p - 3, i.e., 6 * a ≥ 2 * c + p - 2
    have hm1 : 3 * (p - 2 - c * s) ≥ 2 * c + p - 2 := by
      by_cases hc_eq1 : c = 1
      · rw [hc_eq1] at hc_expand ⊢; omega
      · by_cases hc_eq2 : c = 2
        · rw [hc_eq2] at hc_mul_le hc_expand ⊢; omega
        · have hc3 : 3 ≤ c := by omega
          have h6s : 3 * (2 * s + 2) ≤ c * (2 * s + 2) := Nat.mul_le_mul_right _ hc3
          omega
    have hm2 : 3 * (c * (s + 2) + s - 2) ≥ 2 * c + p - 2 := by omega
    have hm3 : 3 * (p - 3 - s) ≥ 2 * c + p - 2 := by
      by_cases hc_eq1 : c = 1
      · rw [hc_eq1]; omega
      · have hc2 : 2 ≤ c := by omega
        have h3s_4 : 2 * (2 * s + 2) ≤ c * (2 * s + 2) := Nat.mul_le_mul_right _ hc2
        have hc_le_cs : c ≤ c * s := Nat.le_mul_of_pos_right c hs1
        omega
    have hwin : 2 * (3 * a - c) > p - 3 := by
      have ha_ge : a = t1 ∨ a = t2 ∨ a = t3 := by
        simp only [a]
        rcases min_cases t1 (min t2 t3) with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · rcases min_cases t2 t3 with ⟨h', _⟩ | ⟨h', _⟩
          · exact Or.inr (Or.inl (h.trans h'))
          · exact Or.inr (Or.inr (h.trans h'))
      rcases ha_ge with ha1 | ha2 | ha3
      · have : 2 * a ≥ p - 2 - c * s := by omega
        omega
      · have : 2 * a ≥ c * (s + 2) + s - 2 := by omega
        omega
      · have : 2 * a ≥ p - 3 - s := by omega
        omega
    exact typeC_witness (by omega) hs1 hsp hsum hc1 hca ha_hi h0_hi h1_lo h1_hi h2_lo h2_hi hwin
  · -- Branch 6: Case 4b (d2 = 1, d1 = s)
    have hd1_eq : d1 = s := by omega
    by_cases hC4bi : p - 5 ≤ 3 * s
    · -- Case 4b-i: Type C with c = 1, a = min((p - 2 - s) / 2, s)
      set a := min ((p - 2 - s) / 2) s
      have ha_le1 : a ≤ (p - 2 - s) / 2 := min_le_left _ _
      have ha_le2 : a ≤ s := min_le_right _ _
      have ha_ge1 : 1 ≤ a := by
        apply le_min <;> omega
      have hwin : 2 * (3 * a - 1) > p - 3 := by
        rcases min_cases ((p - 2 - s) / 2) s with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩
        · have : 2 * a ≥ p - 3 - s := by omega
          omega
        · simp only [a]; rw [ha_eq]; omega
      exact typeC_witness (by omega) hs1 hsp hsum le_rfl ha_ge1 (by omega)
        (by omega) (by rw [hd1_eq]; omega) (by rw [hd1_eq]; omega)
        (by rw [hd2_1, hd1_eq]; omega) (by rw [hd2_1, hd1_eq]; omega) hwin
    · -- Case 4b-ii: 3 * s ≤ p - 6 -> Type B with b = (p + s + 1) / (2 * s + 1)
      have h3s_6 : 3 * s ≤ p - 6 := by omega
      set b := (p + s + 1) / (2 * s + 1)
      set t1 := (b * s - 1) / 2
      set t2 := (p - b * (s + 1)) / 2
      set a := min t1 t2
      have hb_mul_le : b * (2 * s + 1) ≤ p + s + 1 := Nat.div_mul_le_self (p + s + 1) (2 * s + 1)
      have hb_mul_gt : p + s + 1 < (b + 1) * (2 * s + 1) := by
        simpa [b, add_mul, one_mul] using Nat.lt_div_mul_add (a := p + s + 1) (b := 2 * s + 1) (by omega)
      have hb_expand : b * (2 * s + 1) = 2 * (b * s) + b := by ring
      have hb1_expand : (b + 1) * (2 * s + 1) = 2 * (b * s) + b + 2 * s + 1 := by ring
      have hbs1_expand : b * (s + 1) = b * s + b := by ring
      have hb2 : 2 ≤ b := by
        by_contra hb1
        have : b ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hb1)
        have : (b + 1) * (2 * s + 1) ≤ 2 * (2 * s + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have h2s_bs : 2 * s ≤ b * s := Nat.mul_le_mul_right s hb2
      have hb_le_bs : b ≤ b * s := Nat.le_mul_of_pos_right b hs1
      have ha_le1 : a ≤ (b * s - 1) / 2 := min_le_left _ _
      have ha_le2 : a ≤ (p - b * (s + 1)) / 2 := min_le_right _ _
      have hbs1_le : b * (s + 1) ≤ p := by omega
      have hm1 : 3 * (b * s - 2) + 2 * b ≥ p := by
        by_cases hb_eq2 : b = 2
        · rw [hb_eq2] at hb_mul_gt hb_expand hb1_expand ⊢; omega
        · have hb3 : 3 ≤ b := by omega
          omega
      have hm2 : 3 * (p - 1 - b * (s + 1)) + 2 * b ≥ p := by
        by_cases hb_eq2 : b = 2
        · rw [hb_eq2]; omega
        · have hb3 : 3 ≤ b := by omega
          omega
      have hwin : 2 * (3 * a + b) > p - 1 := by
        rcases min_cases t1 t2 with ⟨h, _⟩ | ⟨h, _⟩
        · have : 2 * a ≥ b * s - 2 := by omega
          omega
        · have : 2 * a ≥ p - 1 - b * (s + 1) := by omega
          omega
      have hab : a + b ≤ p - 1 := by omega
      have h0_hi : b * s ≤ 2 * a + p := by omega
      have h2_hi : 2 * a + b * d2 ≤ p - 1 := by
        rw [hd2_1, mul_one]; omega
      exact typeB_witness (by omega) hs1 hsp hsum (by omega) hab
        (by omega) h0_hi (by rw [hd1_eq]; omega) h2_hi hwin

/-! ## Canonical Triple Proof for `p = 7` (Case 1 + Explicit 7-Entry Table) -/

private lemma p7_concrete_witness {d e r r0 r1 r2 e0 e1 e2 q : ℕ}
    (hd : 1 ≤ d) (he1 : 1 ≤ e) (he2 : e ≤ 342) (hr1 : 1 ≤ r) (hr2 : r ≤ 342)
    (he_eq : e = e0 + e1 * 7 + e2 * 7 ^ 2) (he0 : e0 < 7) (he1' : e1 < 7) (he2' : e2 < 7)
    (hr_eq : r = r0 + r1 * 7 + r2 * 7 ^ 2) (hr0 : r0 < 7) (hr1' : r1 < 7) (hr2' : r2 < 7)
    (hmod : e * d = r + q * 342)
    (hwin : 2 * (r0 + r1 + r2) > 2 * (e0 + e1 + e2) + 18) :
    ViolatesStickelberger 7 3 d := by
  refine ⟨e, he1, he2, ?_⟩
  have hstar : starOp 7 3 e d = r := by
    apply starOp_eq_of_modEq (by omega) (by omega) he1 hd hr1 hr2
    change e * d ≡ r [MOD 342]
    rw [hmod]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left 342 q)).add_left r
  rw [hstar, hr_eq, he_eq,
      digitSum_blocks3 (by omega) hr0 hr1' hr2',
      digitSum_blocks3 (by omega) he0 he1' he2']
  exact hwin

/-- For `p = 7`, every canonical triple `d = (7 - s) + d₁ * 7 + d₂ * 49` with `d₁ + d₂ = s + 1`,
`d₁, d₂ ≤ 7 - s` violates Stickelberger's bound (`2 * s_7(e ⋆ d) > 2 * s_7(e) + 18`). -/
lemma conjecture51_n3_canonical_p7 {s d1 d2 : ℕ}
    (hs1 : 1 ≤ s) (hs6 : s ≤ 6) (hsum : d1 + d2 = s + 1)
    (hd1 : d1 ≤ 7 - s) (hd2 : d2 ≤ 7 - s) :
    ViolatesStickelberger 7 3 ((7 - s) + d1 * 7 + d2 * 7 ^ 2) := by
  by_cases hs3 : 3 ≤ s
  · exact typeB_witness (a := (s - 1) / 2) (b := 1) (by omega) hs1 hs6 hsum
      le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · -- Remaining 7 canonical triples (s ∈ {1, 2}): verified algebraically (ZERO native_decide!)
    have hcases : (s = 1 ∧ d1 = 0 ∧ d2 = 2) ∨ (s = 1 ∧ d1 = 1 ∧ d2 = 1) ∨
        (s = 1 ∧ d1 = 2 ∧ d2 = 0) ∨ (s = 2 ∧ d1 = 0 ∧ d2 = 3) ∨
        (s = 2 ∧ d1 = 1 ∧ d2 = 2) ∨ (s = 2 ∧ d1 = 2 ∧ d2 = 1) ∨
        (s = 2 ∧ d1 = 3 ∧ d2 = 0) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact p7_concrete_witness (e := 22) (r := 236) (e0 := 1) (e1 := 3) (e2 := 0) (r0 := 5) (r1 := 5) (r2 := 4) (q := 6)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact p7_concrete_witness (e := 10) (r := 278) (e0 := 3) (e1 := 1) (e2 := 0) (r0 := 5) (r1 := 4) (r2 := 5) (q := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact p7_concrete_witness (e := 16) (r := 320) (e0 := 2) (e1 := 2) (e2 := 0) (r0 := 5) (r1 := 3) (r2 := 6) (q := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact p7_concrete_witness (e := 9)  (r := 342) (e0 := 2) (e1 := 1) (e2 := 0) (r0 := 6) (r1 := 6) (r2 := 6) (q := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact p7_concrete_witness (e := 59) (r := 334) (e0 := 3) (e1 := 1) (e2 := 1) (r0 := 5) (r1 := 5) (r2 := 6) (q := 18)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact p7_concrete_witness (e := 4)  (r := 272) (e0 := 4) (e1 := 0) (e2 := 0) (r0 := 6) (r1 := 3) (r2 := 5) (q := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact p7_concrete_witness (e := 22) (r := 230) (e0 := 1) (e1 := 3) (e2 := 0) (r0 := 6) (r1 := 4) (r2 := 4) (q := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## Unified Theorem 2: Conjecture 5.1 for `n = 3`, ALL Primes `p > 5` -/

/-- **Theorem 2 (Open Conjecture 5.1 Settled for `n = 3`, ALL Primes `p > 5`):**
For EVERY prime `p ≥ 7` and EVERY `1 ≤ d ≤ p^3 - 1` with
`d ≢ 1, (p + 1) / 2 (mod p - 1)` and `s_p(d) ≠ 2`,
there exists `1 ≤ e ≤ p^3 - 1` such that `s_p(e ⋆ d) - s_p(e) > 3 (p - 1) / 2`. -/
theorem conjecture51_n3 {p d : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ 3 - 1)
    (hnot1 : d % (p - 1) ≠ 1 % (p - 1))
    (hnothalf : d % (p - 1) ≠ ((p + 1) / 2) % (p - 1))
    (hs_ne2 : digitSum p d ≠ 2) :
    ViolatesStickelberger p 3 d := by
  by_cases hnot2 : d % (p - 1) ≠ 2 % (p - 1)
  · exact conjecture51_not_two_mod hp (by omega) hd1 hd2 hnot1 hnot2 hnothalf
  · push_neg at hnot2
    -- Since s_p(d) ≡ d ≡ 2 (mod p - 1) and s_p(d) ≠ 2, either s_p(d) ≥ 2p or s_p(d) = p + 1.
    have hmod_s : digitSum p d % (p - 1) = 2 := by
      have h1 : digitSum p d ≡ d [MOD p - 1] := digitSum_modEq hp.two_le d
      rw [Nat.ModEq] at h1
      rw [h1, hnot2, Nat.mod_eq_of_lt (by omega : 2 < p - 1)]
    have hq_pos : 1 ≤ digitSum p d / (p - 1) := by
      have hdiv := (Nat.mod_add_div (digitSum p d) (p - 1)).symm
      by_contra h0
      have : digitSum p d / (p - 1) = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, mul_zero, add_zero, hmod_s] at hdiv
      exact hs_ne2 hdiv
    by_cases hq2 : 2 ≤ digitSum p d / (p - 1)
    · have hs_big : 2 * p ≤ digitSum p d := by
        have hdiv := (Nat.mod_add_div (digitSum p d) (p - 1)).symm
        have : (p - 1) * 2 ≤ (p - 1) * (digitSum p d / (p - 1)) :=
          Nat.mul_le_mul_left (p - 1) hq2
        omega
      exact violatesStickelberger_of_digitSum_large hp.two_le (by omega) hd1 hd2 (by omega)
    · have hq1 : digitSum p d / (p - 1) = 1 := by omega
      have hs_eq : digitSum p d = p + 1 := by
        have hdiv := (Nat.mod_add_div (digitSum p d) (p - 1)).symm
        rw [hq1, hmod_s] at hdiv; omega
      -- Decompose d = a0 + a1 * p + a2 * p^2 with a0, a1, a2 < p and a0 + a1 + a2 = p + 1
      set a0 := d % p
      set a1 := (d / p) % p
      set a2 := (d / p ^ 2) % p
      have ha0 : a0 < p := Nat.mod_lt d (by omega)
      have ha1 : a1 < p := Nat.mod_lt (d / p) (by omega)
      have ha2 : a2 < p := Nat.mod_lt (d / p ^ 2) (by omega)
      have hd_lt : d < p ^ 3 := by
        have : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
        omega
      have hd_eq : d = a0 + a1 * p + a2 * p ^ 2 := by
        have hdiv2 : d / p ^ 2 < p := by
          rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) 2)]
          simpa [pow_succ, mul_comm] using hd_lt
        have ha2' : a2 = d / p ^ 2 := Nat.mod_eq_of_lt hdiv2
        have h1 : d = a0 + p * (d / p) := (Nat.mod_add_div d p).symm
        have h2 : d / p = a1 + p * (d / p / p) := (Nat.mod_add_div (d / p) p).symm
        have h3 : d / p / p = d / p ^ 2 := by rw [Nat.div_div_eq_div_mul, sq]
        rw [h1, h2, h3, ← ha2']; ring
      have ha_sum : a0 + a1 + a2 = p + 1 := by
        have := digitSum_blocks3 hp.two_le ha0 ha1 ha2
        rw [← hd_eq, hs_eq] at this
        exact this.symm
      -- Helper to close any canonical triple (c0, c1, c2) with c0 ≥ c1, c2
      have hcanon : ∀ c0 c1 c2 : ℕ, c0 < p → c1 < p → c2 < p →
          c0 + c1 + c2 = p + 1 → c1 ≤ c0 → c2 ≤ c0 →
          ViolatesStickelberger p 3 (c0 + c1 * p + c2 * p ^ 2) := by
        intro c0 c1 c2 hc0 hc1 hc2 hcs h10 h20
        set s := p - c0
        have hc0_pos : 1 ≤ c0 := by omega
        have hs1 : 1 ≤ s := by omega
        have hsp : s ≤ p - 1 := by omega
        have hc0_eq : p - s = c0 := by omega
        rw [← hc0_eq]
        by_cases hp7' : p = 7
        · subst hp7'
          exact conjecture51_n3_canonical_p7 hs1 hsp (by omega) (by omega) (by omega)
        · have hp11 : 11 ≤ p := by
            have hne8 : p ≠ 8 := fun h => by subst h; norm_num at hp
            have hne9 : p ≠ 9 := fun h => by subst h; norm_num at hp
            have hne10 : p ≠ 10 := fun h => by subst h; norm_num at hp
            omega
          exact conjecture51_n3_canonical_ge11 hp hp11 hs1 hsp (by omega) (by omega) (by omega)
      -- Cyclically shift so the maximum digit is in position 0!
      have hqm1 : (p - 1) + (p - 1) * p + (p - 1) * p ^ 2 = p ^ 3 - 1 := by
        have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
        zify [h1, (by omega : 1 ≤ p)]; ring
      by_cases hmax0 : a1 ≤ a0 ∧ a2 ≤ a0
      · rw [hd_eq]; exact hcanon a0 a1 a2 ha0 ha1 ha2 ha_sum hmax0.1 hmax0.2
      · by_cases hmax1 : a0 ≤ a1 ∧ a2 ≤ a1
        · -- Shift by p^2: d' = a1 + a2 * p + a0 * p^2 ≡ p^2 * d [MOD p^3 - 1]
          set d' := a1 + a2 * p + a0 * p ^ 2
          have hd'1 : 1 ≤ d' := by omega
          have hd'2 : d' ≤ p ^ 3 - 1 := blocks3_le_pow_pred hp.two_le ha1 ha2 ha0
          have hshift : d' ≡ p ^ 2 * d [MOD p ^ 3 - 1] := by
            have hdiff : p ^ 2 * d = d' + (a1 + a2 * p) * (p ^ 3 - 1) := by
              have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
              zify [h1]; simp only [d']; rw [hd_eq]; push_cast; ring
            rw [hdiff]
            exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).add_left d').symm
          exact violatesStickelberger_of_p_shift hp.two_le (by omega) hd1 hd2 hd'1 hd'2 hshift
            (hcanon a1 a2 a0 ha1 ha2 ha0 (by omega) hmax1.2 hmax1.1)
        · -- Otherwise a2 is maximal: shift by p: d' = a2 + a0 * p + a1 * p^2 ≡ p * d [MOD p^3 - 1]
          have hmax2 : a0 ≤ a2 ∧ a1 ≤ a2 := by omega
          set d' := a2 + a0 * p + a1 * p ^ 2
          have hd'1 : 1 ≤ d' := by omega
          have hd'2 : d' ≤ p ^ 3 - 1 := blocks3_le_pow_pred hp.two_le ha2 ha0 ha1
          have hshift : d' ≡ p ^ 1 * d [MOD p ^ 3 - 1] := by
            have hdiff : p ^ 1 * d = d' + a2 * (p ^ 3 - 1) := by
              have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
              zify [h1]; simp only [d']; rw [hd_eq]; push_cast; ring
            rw [hdiff]
            exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).add_left d').symm
          exact violatesStickelberger_of_p_shift hp.two_le (by omega) hd1 hd2 hd'1 hd'2 hshift
            (hcanon a2 a0 a1 ha2 ha0 ha1 (by omega) hmax2.1 hmax2.2)

end DembowskiOstromPlanar

import DembowskiOstromPlanar.Basic

/-!
# Beierle–Beyne Case A for ALL Even Dimensions `n = 2m` (`m ≥ 2`, `p > 5`)

This module gives a 100% self-contained, zero-sorry Lean 4 formalization of:
1. Coulter–Lazebnik's digit decomposition (`coulter_lazebnik_decomp`) for
   `d ≡ 2 * p^(m - 1) [MOD p^m - 1]` with `1 ≤ d ≤ p^(2m) - 1`.
2. Beierle–Beyne Lemma 4.3 (`bb_finite_t_not_edge`, `bb_finite_u_not_edge`).
3. Beierle–Beyne Lemma 4.4 (`bb_technical`) — exact carry analysis of
   `v = (2 - p) U - u₀ + u_s p^s`.
4. Beierle–Beyne Lemma 4.5 (`bb_remaining_s0`, `bb_remaining_spos`).
5. Unified `beierle_beyne_caseA_even`: for EVERY prime `p ≥ 7`, EVERY `m ≥ 2`,
   and EVERY `1 ≤ d ≤ p^(2m) - 1` with `d ≡ 2 * p^j [MOD p^m - 1]`, either
   `d` is a Case-1 exponent (`2 * p^i` or `p^i + p^(i + m)` mod `p^(2m) - 1`)
   or `ViolatesStickelberger p (2 * m) d`.

This eliminates Case A for ALL `n = 3 · 2^k` (`k ≥ 1`) AND proves Beierle–Beyne's
Theorem 1.4 (`n = 2^k`, in particular `n = 4` needed for our `n = 12` classification).
-/

namespace DembowskiOstromPlanar

private lemma add_mul_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) :
    a + c * b < c * d := by
  have h1 : c * (b + 1) ≤ c * d := Nat.mul_le_mul_left c hb
  have h2 : c * (b + 1) = c + c * b := by ring
  omega

private lemma add_mul_le_mul_pred {a b c : ℕ} (ha : a < c) (hb : b < c) :
    a + c * b ≤ c * c - 1 :=
  Nat.le_sub_one_of_lt (add_mul_lt_mul ha hb)

/-- The integer `D(r, t, U)` of Beierle–Beyne (2025, eq. (4.3)) with `m = r + s + 2`:
`D(r, t, U) = p^r (t + p U + p^(s+1)) + p^(m+r) ((p - t) + p (p^s - 1 - U))`. -/
def bbD (p r s t U : ℕ) : ℕ :=
  p ^ r * (t + p * U + p ^ (s + 1)) +
    p ^ (r + s + 2 + r) * ((p - t) + p * (p ^ s - 1 - U))

lemma bbD_pos_and_le {p r s t U : ℕ} (hp : 3 ≤ p) (ht1 : 1 ≤ t) (htp : t ≤ p - 1)
    (hU : U < p ^ s) :
    1 ≤ bbD p r s t U ∧ bbD p r s t U ≤ p ^ (2 * (r + s + 2)) - 1 := by
  set m := r + s + 2
  have hpr : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
  have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
  have hlo : p ^ r * (t + p * U + p ^ (s + 1)) < p ^ m := by
    have h1 : t + p * U < p ^ (s + 1) := by
      rw [pow_succ']; exact add_mul_lt_mul (by omega) hU
    have h2 : t + p * U + p ^ (s + 1) < p ^ (s + 2) := by
      rw [show p ^ (s + 2) = p * p ^ (s + 1) from pow_succ' p (s + 1)]
      have : 2 * p ^ (s + 1) ≤ p * p ^ (s + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have h4 : p ^ r * p ^ (s + 2) = p ^ m := (pow_add p r (s + 2)).symm
    rw [← h4]
    exact Nat.mul_lt_mul_of_pos_left h2 (by omega)
  have hhi : p ^ r * ((p - t) + p * (p ^ s - 1 - U)) < p ^ m := by
    have h1 : (p - t) + p * (p ^ s - 1 - U) < p ^ (s + 1) := by
      rw [pow_succ']
      exact add_mul_lt_mul (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hps Nat.one_pos))
    have h2 : p ^ (s + 1) ≤ p ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : p ^ r * p ^ (s + 2) = p ^ m := (pow_add p r (s + 2)).symm
    rw [← h4]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) (by omega)
  have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
  have hsplit : bbD p r s t U = p ^ r * (t + p * U + p ^ (s + 1)) +
      p ^ m * (p ^ r * ((p - t) + p * (p ^ s - 1 - U))) := by
    simp only [bbD, m]; rw [pow_add]; ring
  constructor
  · rw [hsplit]
    have : 1 ≤ p ^ r * (t + p * U + p ^ (s + 1)) := Nat.mul_pos (by omega) (by omega)
    omega
  · rw [hsplit, h2m]
    exact add_mul_le_mul_pred hlo hhi

/-- Key congruence: `(p^m + 1) * bbD ≡ 2 * p^(m - 1) * (p^m + 1) [ZMOD p^(2m) - 1]`. -/
lemma bbD_mul_pm_add_one {p r s t U : ℕ} (hp : 3 ≤ p) (ht1 : 1 ≤ t) (htp : t ≤ p - 1)
    (hU : U < p ^ s) :
    ((p ^ (r + s + 2) + 1 : ℕ) : ℤ) * (bbD p r s t U : ℤ) ≡
      2 * (p : ℤ) ^ (r + s + 1) * ((p ^ (r + s + 2) + 1 : ℕ) : ℤ)
      [ZMOD ((p ^ (2 * (r + s + 2)) - 1 : ℕ) : ℤ)] := by
  set m := r + s + 2
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
  have hp2m : 1 ≤ p ^ (2 * m) := Nat.one_le_pow (2 * m) p (by omega)
  have hlo_hi : (p : ℤ) ^ r * ((t : ℤ) + (p : ℤ) * (U : ℤ) + (p : ℤ) ^ (s + 1)) +
      (p : ℤ) ^ r * (((p : ℤ) - (t : ℤ)) + (p : ℤ) * ((p : ℤ) ^ s - 1 - (U : ℤ))) =
      2 * (p : ℤ) ^ (r + s + 1) := by
    have hpow : (p : ℤ) ^ (r + s + 1) = (p : ℤ) ^ r * (p : ℤ) ^ (s + 1) :=
      pow_add (p : ℤ) r (s + 1)
    rw [hpow, pow_succ']; ring
  set A : ℤ := (p : ℤ) ^ r * ((t : ℤ) + (p : ℤ) * (U : ℤ) + (p : ℤ) ^ (s + 1))
  set B : ℤ := (p : ℤ) ^ r * (((p : ℤ) - (t : ℤ)) + (p : ℤ) * ((p : ℤ) ^ s - 1 - (U : ℤ)))
  have hD_eq : (bbD p r s t U : ℤ) = A + (p : ℤ) ^ m * B := by
    simp only [bbD, A, B, m]
    zify [(by omega : t ≤ p), hps, (by omega : U ≤ p ^ s - 1)]
    rw [pow_add]; push_cast; ring
  have hqm1 : ((p ^ (2 * m) - 1 : ℕ) : ℤ) = ((p : ℤ) ^ m - 1) * ((p : ℤ) ^ m + 1) := by
    zify [hp2m]; rw [two_mul, pow_add]; push_cast; ring
  rw [Int.modEq_iff_dvd]
  refine ⟨-B, ?_⟩
  rw [hqm1, hD_eq]; push_cast
  linear_combination -((p : ℤ) ^ m + 1) * hlo_hi

/-- Unified congruence for `((p - 1 + h) * p^m + (h + 1)) * bbD` when `t ∈ {1, p - 1}`. -/
lemma bbD_mul_shift_congr {p r s t U t' u0 us Γ : ℕ} {δ h : ℤ}
    (hp : 5 ≤ p) (ht : (t = 1 ∧ t' = 2 ∧ u0 = 1) ∨ (t = p - 1 ∧ t' = p - 2 ∧ u0 = p - 2))
    (hU : U < p ^ s)
    (hv : (2 - (p : ℤ)) * (U : ℤ) - (u0 : ℤ) + (us : ℤ) * (p : ℤ) ^ s + δ * (p : ℤ) ^ s = (Γ : ℤ)) :
    (((p : ℤ) - 1 + h) * (p : ℤ) ^ (r + s + 2) + (h + 1)) * (bbD p r s t U : ℤ) ≡
      ((p : ℤ) ^ r * ((t' : ℤ) + (p : ℤ) * (Γ : ℤ)) + (2 * h + (p : ℤ) - (us : ℤ) - δ) * (p : ℤ) ^ (r + s + 1)) +
      (p : ℤ) ^ (r + s + 2) *
        ((p : ℤ) ^ r * (((p : ℤ) - (t' : ℤ)) + (p : ℤ) * ((p : ℤ) ^ s - 1 - (Γ : ℤ))) +
          (2 * h + (p : ℤ) - 1 + (us : ℤ) + δ) * (p : ℤ) ^ (r + s + 1))
      [ZMOD ((p ^ (2 * (r + s + 2)) - 1 : ℕ) : ℤ)] := by
  set m := r + s + 2
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
  have hp2m : 1 ≤ p ^ (2 * m) := Nat.one_le_pow (2 * m) p (by omega)
  have ht_id : (2 - (p : ℤ)) * (t : ℤ) = (t' : ℤ) - (p : ℤ) * (u0 : ℤ) := by
    rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · push_cast; ring
    · zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p)]; ring
  have ht1 : 1 ≤ t := by rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have htp : t ≤ p - 1 := by rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hpart1 := (bbD_mul_pm_add_one (r := r) (by omega) ht1 htp hU).mul_left h
  set A : ℤ := (p : ℤ) ^ r * ((t : ℤ) + (p : ℤ) * (U : ℤ) + (p : ℤ) ^ (s + 1))
  set B : ℤ := (p : ℤ) ^ r * (((p : ℤ) - (t : ℤ)) + (p : ℤ) * ((p : ℤ) ^ s - 1 - (U : ℤ)))
  have hD_eq : (bbD p r s t U : ℤ) = A + (p : ℤ) ^ m * B := by
    simp only [bbD, A, B, m]
    zify [(by omega : t ≤ p), hps, (by omega : U ≤ p ^ s - 1)]
    rw [pow_add]; push_cast; ring
  have hAB : A + B = 2 * (p : ℤ) ^ (r + s + 1) := by
    simp only [A, B]
    have hpow : (p : ℤ) ^ (r + s + 1) = (p : ℤ) ^ r * (p : ℤ) ^ (s + 1) :=
      pow_add (p : ℤ) r (s + 1)
    rw [hpow, pow_succ']; ring
  have hpart2 : (1 + ((p : ℤ) - 1) * (p : ℤ) ^ m) * (bbD p r s t U : ℤ) ≡
      ((p : ℤ) ^ r * ((t' : ℤ) + (p : ℤ) * (Γ : ℤ)) + ((p : ℤ) - (us : ℤ) - δ) * (p : ℤ) ^ (r + s + 1)) +
      (p : ℤ) ^ m *
        ((p : ℤ) ^ r * (((p : ℤ) - (t' : ℤ)) + (p : ℤ) * ((p : ℤ) ^ s - 1 - (Γ : ℤ))) +
          ((p : ℤ) - 1 + (us : ℤ) + δ) * (p : ℤ) ^ (r + s + 1))
      [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-((p : ℤ) - 1) * B, ?_⟩
    have hqm1 : ((p ^ (2 * m) - 1 : ℕ) : ℤ) = (p : ℤ) ^ (2 * m) - 1 := by zify [hp2m]
    have hpow1 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ m * (p : ℤ) ^ m := by rw [two_mul, pow_add]
    have hpow3 : (p : ℤ) ^ (r + s + 1) = (p : ℤ) ^ r * (p : ℤ) ^ (s + 1) :=
      pow_add (p : ℤ) r (s + 1)
    have hpow4 : (p : ℤ) ^ (s + 1) = (p : ℤ) * (p : ℤ) ^ s := by rw [pow_succ']
    have hL0 : A + ((p : ℤ) - 1) * B =
        (p : ℤ) ^ r * ((t' : ℤ) + (p : ℤ) * (Γ : ℤ)) + ((p : ℤ) - (us : ℤ) - δ) * (p : ℤ) ^ (r + s + 1) := by
      have h1 : A + ((p : ℤ) - 1) * B = ((p : ℤ) - 1) * (A + B) + (2 - (p : ℤ)) * A := by ring
      rw [h1, hAB]; simp only [A]; rw [hpow3, hpow4]
      linear_combination (p : ℤ) ^ r * ht_id + (p : ℤ) ^ r * (p : ℤ) * hv
    have hH0 : B + ((p : ℤ) - 1) * A =
        (p : ℤ) ^ r * (((p : ℤ) - (t' : ℤ)) + (p : ℤ) * ((p : ℤ) ^ s - 1 - (Γ : ℤ))) +
          ((p : ℤ) - 1 + (us : ℤ) + δ) * (p : ℤ) ^ (r + s + 1) := by
      have hsum : (A + ((p : ℤ) - 1) * B) + (B + ((p : ℤ) - 1) * A) = (p : ℤ) * (A + B) := by ring
      have hrhs : ((p : ℤ) ^ r * ((t' : ℤ) + (p : ℤ) * (Γ : ℤ)) + ((p : ℤ) - (us : ℤ) - δ) * (p : ℤ) ^ (r + s + 1)) +
          ((p : ℤ) ^ r * (((p : ℤ) - (t' : ℤ)) + (p : ℤ) * ((p : ℤ) ^ s - 1 - (Γ : ℤ))) +
            ((p : ℤ) - 1 + (us : ℤ) + δ) * (p : ℤ) ^ (r + s + 1)) = 2 * (p : ℤ) * (p : ℤ) ^ (r + s + 1) := by
        rw [hpow3, hpow4]; ring
      linear_combination hsum - hL0 - (p : ℤ) * hAB + hrhs
    rw [hqm1, hpow1, hD_eq]
    linear_combination -hL0 - (p : ℤ) ^ m * hH0
  have hcomb := hpart1.add hpart2
  have hL_eq : h * (((p ^ m + 1 : ℕ) : ℤ) * (bbD p r s t U : ℤ)) +
      (1 + ((p : ℤ) - 1) * (p : ℤ) ^ m) * (bbD p r s t U : ℤ) =
      (((p : ℤ) - 1 + h) * (p : ℤ) ^ m + (h + 1)) * (bbD p r s t U : ℤ) := by
    push_cast; ring
  have hR_eq : h * (2 * (p : ℤ) ^ (r + s + 1) * ((p ^ m + 1 : ℕ) : ℤ)) +
      (((p : ℤ) ^ r * ((t' : ℤ) + (p : ℤ) * (Γ : ℤ)) + ((p : ℤ) - (us : ℤ) - δ) * (p : ℤ) ^ (r + s + 1)) +
        (p : ℤ) ^ m *
          ((p : ℤ) ^ r * (((p : ℤ) - (t' : ℤ)) + (p : ℤ) * ((p : ℤ) ^ s - 1 - (Γ : ℤ))) +
            ((p : ℤ) - 1 + (us : ℤ) + δ) * (p : ℤ) ^ (r + s + 1))) =
      ((p : ℤ) ^ r * ((t' : ℤ) + (p : ℤ) * (Γ : ℤ)) + (2 * h + (p : ℤ) - (us : ℤ) - δ) * (p : ℤ) ^ (r + s + 1)) +
      (p : ℤ) ^ m *
        ((p : ℤ) ^ r * (((p : ℤ) - (t' : ℤ)) + (p : ℤ) * ((p : ℤ) ^ s - 1 - (Γ : ℤ))) +
          (2 * h + (p : ℤ) - 1 + (us : ℤ) + δ) * (p : ℤ) ^ (r + s + 1)) := by
    push_cast; ring
  rw [hL_eq, hR_eq] at hcomb
  exact hcomb

/-- Helper: adding `2 * p^j` to BOTH `U` and `p^s - 1 - U` when digit `j` of `U` lies in `[2, p - 3]`
keeps both `< p^s` and sums their digit sums to `s * (p - 1) + 4`. -/
lemma digitSum_add_two_pow_pair {p s U j : ℕ} (hp : 5 ≤ p) (hU : U < p ^ s) (hj : j < s)
    (hlo : 2 ≤ (U / p ^ j) % p) (hhi : (U / p ^ j) % p ≤ p - 3) :
    U + 2 * p ^ j < p ^ s ∧
    (p ^ s - 1 - U) + 2 * p ^ j < p ^ s ∧
    digitSum p (U + 2 * p ^ j) + digitSum p ((p ^ s - 1 - U) + 2 * p ^ j) = s * (p - 1) + 4 := by
  set Ulo := U % p ^ j
  set uj := (U / p ^ j) % p
  set Uhi := U / p ^ (j + 1)
  have hpj : 1 ≤ p ^ j := Nat.one_le_pow j p (by omega)
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
  have hp_rem : 1 ≤ p ^ (s - 1 - j) := Nat.one_le_pow (s - 1 - j) p (by omega)
  have hUlo_lt : Ulo < p ^ j := Nat.mod_lt U (by omega)
  have hpow_split : p ^ s = p ^ j * (p * p ^ (s - 1 - j)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hUhi_lt : Uhi < p ^ (s - 1 - j) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) (j + 1))]
    have : p ^ (s - 1 - j) * p ^ (j + 1) = p ^ s := by rw [← pow_add]; congr 1; omega
    omega
  have hU_eq : U = Ulo + p ^ j * (uj + p * Uhi) := by
    have h1 : U = Ulo + p ^ j * (U / p ^ j) := by
      have := (Nat.mod_add_div U (p ^ j)).symm; simpa [Ulo] using this
    have h2 : U / p ^ j = uj + p * (U / p ^ j / p) := by
      have := (Nat.mod_add_div (U / p ^ j) p).symm; simpa [uj] using this
    have h3 : U / p ^ j / p = Uhi := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [h1, h2, h3]
  have hU_add : U + 2 * p ^ j = Ulo + p ^ j * ((uj + 2) + p * Uhi) := by rw [hU_eq]; ring
  have hC_eq : p ^ s - 1 - U =
      (p ^ j - 1 - Ulo) + p ^ j * ((p - 1 - uj) + p * (p ^ (s - 1 - j) - 1 - Uhi)) := by
    zify [hps, hpj, hp_rem, (by omega : U ≤ p ^ s - 1), (by omega : Ulo ≤ p ^ j - 1),
          (by omega : uj ≤ p - 1), (by omega : Uhi ≤ p ^ (s - 1 - j) - 1), (by omega : 1 ≤ p)]
    have hUz : (U : ℤ) = (Ulo : ℤ) + (p : ℤ) ^ j * ((uj : ℤ) + (p : ℤ) * (Uhi : ℤ)) := by
      exact_mod_cast hU_eq
    have hpowz : (p : ℤ) ^ s = (p : ℤ) ^ j * ((p : ℤ) * (p : ℤ) ^ (s - 1 - j)) := by
      exact_mod_cast hpow_split
    rw [hUz, hpowz]; ring
  have hC_add : (p ^ s - 1 - U) + 2 * p ^ j =
      (p ^ j - 1 - Ulo) + p ^ j * ((p + 1 - uj) + p * (p ^ (s - 1 - j) - 1 - Uhi)) := by
    rw [hC_eq]
    have h1 : (p - 1 - uj) + 2 = p + 1 - uj := by omega
    rw [← h1]; ring
  have hU_add_lt : U + 2 * p ^ j < p ^ s := by
    rw [hU_add, hpow_split]
    exact add_mul_lt_mul hUlo_lt (add_mul_lt_mul (by omega) hUhi_lt)
  have hClo_lt : p ^ j - 1 - Ulo < p ^ j :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpj Nat.one_pos)
  have hC_add_lt : (p ^ s - 1 - U) + 2 * p ^ j < p ^ s := by
    rw [hC_add, hpow_split]
    exact add_mul_lt_mul hClo_lt
      (add_mul_lt_mul (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hp_rem Nat.one_pos)))
  refine ⟨hU_add_lt, hC_add_lt, ?_⟩
  rw [hU_add, hC_add,
      digitSum_add_mul_pow (by omega) j _ _ hUlo_lt,
      digitSum_add_mul_pow (by omega) j _ _ hClo_lt,
      digitSum_add_mul (by omega) (by omega),
      digitSum_add_mul (by omega) (by omega)]
  have hsum_lo := digitSum_add_sub_pow_pred (by omega) j Ulo hUlo_lt
  have hsum_hi := digitSum_add_sub_pow_pred (by omega) (s - 1 - j) Uhi hUhi_lt
  have hs_split : j + 1 + (s - 1 - j) = s := by omega
  have hmul_s : j * (p - 1) + (p - 1) + (s - 1 - j) * (p - 1) = s * (p - 1) := by
    calc j * (p - 1) + (p - 1) + (s - 1 - j) * (p - 1)
        = (j + 1 + (s - 1 - j)) * (p - 1) := by ring
      _ = s * (p - 1) := by rw [hs_split]
  omega

/-- Beierle–Beyne Lemma 4.3 (Part 1): `t ∉ {1, p - 1}`. -/
lemma bb_finite_t_not_edge {p r s t U : ℕ} (hp : 5 ≤ p)
    (ht2 : 2 ≤ t) (htp2 : t ≤ p - 2) (hU : U < p ^ s) :
    ViolatesStickelberger p (2 * (r + s + 2)) (bbD p r s t U) := by
  set m := r + s + 2
  set d := bbD p r s t U
  set h := p ^ (r + 1) - 1
  set e := (h + 1) + p ^ m * h
  have hpr : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
  have hpr1 : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p (by omega)
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
  have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
  have hp2m : 1 ≤ p ^ (2 * m) := Nat.one_le_pow (2 * m) p (by omega)
  have h_lt : h + 1 < p ^ m := by
    have : p ^ (r + 1) < p ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have he_pos : 1 ≤ e := by omega
  have he_le : e ≤ p ^ (2 * m) - 1 := by
    have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
    rw [h2m]; exact add_mul_le_mul_pred h_lt (by omega)
  have hdig_e : digitSum p e = (r + 1) * (p - 1) + 1 := by
    have he1 : h + 1 = p ^ (r + 1) := by omega
    rw [show e = (h + 1) + p ^ m * h from rfl, digitSum_add_mul_pow (by omega) m (h + 1) h h_lt,
        he1, digitSum_pow (by omega), digitSum_pow_pred (by omega)]
    ring
  set R_lo := (p ^ r - 1) + p ^ r * ((t + 1) + p * (U + p ^ s * (p - 1)))
  set R_hi := (p ^ r - 1) + p ^ r * ((p - t + 1) + p * ((p ^ s - 1 - U) + p ^ s * (p - 2)))
  set R_val := R_lo + p ^ m * R_hi
  have hR_lo_lt : R_lo < p ^ m := by
    have h1 : U + p ^ s * (p - 1) < p ^ (s + 1) := by
      rw [pow_succ', mul_comm p]; exact add_mul_lt_mul hU (by omega)
    have h2 : (t + 1) + p * (U + p ^ s * (p - 1)) < p ^ (s + 2) := by
      rw [pow_succ']; exact add_mul_lt_mul (by omega) h1
    have h3 : p ^ r * p ^ (s + 2) = p ^ m := (pow_add p r (s + 2)).symm
    rw [← h3]; exact add_mul_lt_mul (Nat.sub_lt hpr Nat.one_pos) h2
  have hR_hi_lt : R_hi < p ^ m := by
    have h1 : (p ^ s - 1 - U) + p ^ s * (p - 2) < p ^ (s + 1) := by
      rw [pow_succ', mul_comm p]
      exact add_mul_lt_mul (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hps Nat.one_pos)) (by omega)
    have h2 : (p - t + 1) + p * ((p ^ s - 1 - U) + p ^ s * (p - 2)) < p ^ (s + 2) := by
      rw [pow_succ']; exact add_mul_lt_mul (by omega) h1
    have h3 : p ^ r * p ^ (s + 2) = p ^ m := (pow_add p r (s + 2)).symm
    rw [← h3]; exact add_mul_lt_mul (Nat.sub_lt hpr Nat.one_pos) h2
  have hR_pos : 1 ≤ R_val := by
    have : 1 ≤ p ^ r * ((t + 1) + p * (U + p ^ s * (p - 1))) := Nat.mul_pos (by omega) (by omega)
    omega
  have hR_le : R_val ≤ p ^ (2 * m) - 1 := by
    have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
    rw [h2m]; exact add_mul_le_mul_pred hR_lo_lt hR_hi_lt
  have hmod : (e : ℤ) * (d : ℤ) ≡ (R_val : ℤ) [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
    have h1 : (e : ℤ) * (d : ℤ) = (h : ℤ) * (((p ^ m + 1 : ℕ) : ℤ) * (d : ℤ)) + (d : ℤ) := by
      simp only [e]; push_cast; ring
    have h2 := (bbD_mul_pm_add_one (p := p) (r := r) (s := s) (t := t) (U := U) (by omega) (by omega) (by omega) hU).mul_left (h : ℤ)
    have h3 : (e : ℤ) * (d : ℤ) ≡
        (h : ℤ) * (2 * (p : ℤ) ^ (r + s + 1) * ((p ^ m + 1 : ℕ) : ℤ)) + (d : ℤ)
        [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
      rw [h1]; exact h2.add_right (d : ℤ)
    refine h3.trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨1 - 2 * (p : ℤ) ^ r, ?_⟩
    have hqm1 : ((p ^ (2 * m) - 1 : ℕ) : ℤ) = (p : ℤ) ^ (2 * m) - 1 := by zify [hp2m]
    have hpow1 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ m * (p : ℤ) ^ m := by rw [two_mul, pow_add]
    have hpow2 : (p : ℤ) ^ m = (p : ℤ) ^ (r + s + 1) * (p : ℤ) := by rw [← pow_succ]
    have hpow3 : (p : ℤ) ^ (r + s + 1) = (p : ℤ) ^ r * (p : ℤ) ^ (s + 1) :=
      pow_add (p : ℤ) r (s + 1)
    have hpow4 : (p : ℤ) ^ (s + 1) = (p : ℤ) * (p : ℤ) ^ s := by rw [pow_succ']
    have hpow5 : (p : ℤ) ^ (r + 1) = (p : ℤ) ^ r * (p : ℤ) := by rw [pow_succ]
    have hpow6 : (p : ℤ) ^ (r + s + 2 + r) = (p : ℤ) ^ m * (p : ℤ) ^ r := by rw [pow_add]
    rw [hqm1]
    simp only [R_val, R_lo, R_hi, d, bbD, h]
    zify [hpr, hpr1, hps, (by omega : t ≤ p), (by omega : U ≤ p ^ s - 1),
          (by omega : 1 ≤ p), (by omega : 2 ≤ p)]
    rw [hpow1, hpow6, hpow2, hpow3, hpow4, hpow5]
    ring
  have hd_bounds := bbD_pos_and_le (p := p) (r := r) (s := s) (t := t) (U := U) (by omega) (by omega) (by omega) hU
  have hstar : starOp p (2 * m) e d = R_val :=
    starOp_eq_of_int_modEq (by omega) (by omega) he_pos hd_bounds.1 hR_pos hR_le hmod
  have hdig_lo : digitSum p R_lo = r * (p - 1) + (t + 1) + digitSum p U + (p - 1) := by
    simp only [R_lo]
    rw [digitSum_add_mul_pow (by omega) r _ _ (Nat.sub_lt hpr Nat.one_pos),
        digitSum_pow_pred (by omega) r,
        digitSum_add_mul (by omega) (by omega),
        digitSum_add_mul_pow (by omega) s U (p - 1) hU,
        digitSum_lt (by omega) (by omega : p - 1 < p)]
    ring
  have hdig_hi : digitSum p R_hi = r * (p - 1) + (p - t + 1) + digitSum p (p ^ s - 1 - U) + (p - 2) := by
    simp only [R_hi]
    rw [digitSum_add_mul_pow (by omega) r _ _ (Nat.sub_lt hpr Nat.one_pos),
        digitSum_pow_pred (by omega) r,
        digitSum_add_mul (by omega) (by omega),
        digitSum_add_mul_pow (by omega) s (p ^ s - 1 - U) (p - 2) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hps Nat.one_pos)),
        digitSum_lt (by omega) (by omega : p - 2 < p)]
    ring
  have hdig_R : digitSum p R_val = m * (p - 1) + (r + 1) * (p - 1) + 2 := by
    rw [show R_val = R_lo + p ^ m * R_hi from rfl,
        digitSum_add_mul_pow (by omega) m R_lo R_hi hR_lo_lt, hdig_lo, hdig_hi]
    have hcomp := digitSum_add_sub_pow_pred (by omega) s U hU
    zify [(by omega : t ≤ p), (by omega : 1 ≤ p), (by omega : 2 ≤ p)] at hcomp ⊢
    simp only [m]; push_cast; linear_combination hcomp
  refine ⟨e, he_pos, he_le, ?_⟩
  rw [hstar, hdig_R, hdig_e]
  have : 2 * m * (p - 1) = 2 * (m * (p - 1)) := by ring
  omega

/-- Beierle–Beyne Lemma 4.3 (Part 2): some digit `u_j ∉ {0, 1, p - 2, p - 1}` (`0 ≤ j < s`). -/
lemma bb_finite_u_not_edge {p r s t U j : ℕ} (hp : 5 ≤ p) (hodd : Odd p)
    (ht1 : 1 ≤ t) (htp : t ≤ p - 1) (hU : U < p ^ s) (hj : j < s)
    (huj_lo : 2 ≤ (U / p ^ j) % p) (huj_hi : (U / p ^ j) % p ≤ p - 3) :
    ViolatesStickelberger p (2 * (r + s + 2)) (bbD p r s t U) := by
  set m := r + s + 2
  set d := bbD p r s t U
  set half := (p - 1) / 2
  have h2half : 2 * half = p - 1 := by rcases hodd with ⟨k, hk⟩; omega
  have hhalf_ge : 2 ≤ half := by omega
  have hpr : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
  have hpj : 1 ≤ p ^ j := Nat.one_le_pow j p (by omega)
  have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
  have hp2m : 1 ≤ p ^ (2 * m) := Nat.one_le_pow (2 * m) p (by omega)
  set h := (p ^ r - 1) + (half - 1) * p ^ r + p ^ (r + j + 2)
  set e := (h + 1) + p ^ m * h
  have hh_lt : h + 1 < p ^ m := by
    have h1 : (p ^ r - 1) + (half - 1) * p ^ r + 1 = half * p ^ r := by
      zify [hpr, (by omega : 1 ≤ half)]; ring
    have h2 : half * p ^ r < p ^ (r + 1) := by
      rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h3 : p ^ (r + 1) ≤ p ^ (r + j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 2 * p ^ (r + j + 2) < p ^ m := by
      have h5 : p ^ (r + j + 2) ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h6 : p ^ m = p * p ^ (m - 1) := by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have h7 : 2 * p ^ (m - 1) < p * p ^ (m - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
      omega
    omega
  have he_pos : 1 ≤ e := by omega
  have he_le : e ≤ p ^ (2 * m) - 1 := by
    have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
    rw [h2m]; exact add_mul_le_mul_pred hh_lt (by omega)
  have hdig_e : digitSum p e = (r + 1) * (p - 1) + 1 := by
    have hh_form : h = (p ^ r - 1) + p ^ r * ((half - 1) + p ^ (j + 2)) := by
      have : p ^ (r + j + 2) = p ^ r * p ^ (j + 2) := pow_add p r (j + 2)
      simp only [h]; rw [this]; ring
    have hh1_form : h + 1 = p ^ r * (half + p ^ (j + 2)) := by
      have : p ^ (r + j + 2) = p ^ r * p ^ (j + 2) := pow_add p r (j + 2)
      simp only [h]; rw [this]; zify [hpr, (by omega : 1 ≤ half)]; ring
    have hdig_h : digitSum p h = r * (p - 1) + half := by
      rw [hh_form, digitSum_add_mul_pow (by omega) r _ _ (by omega), digitSum_pow_pred (by omega) r]
      have h2 : (half - 1) + p ^ (j + 2) = (half - 1) + p ^ (j + 2) * 1 := by ring
      rw [h2, digitSum_add_mul_pow (by omega) (j + 2) (half - 1) 1
            (lt_of_lt_of_le (by omega : half - 1 < p) (by simpa using Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ j + 2))),
          digitSum_lt (by omega) (by omega), digitSum_one (by omega)]
      omega
    have hdig_h1 : digitSum p (h + 1) = half + 1 := by
      rw [hh1_form, digitSum_mul_pow (by omega) r]
      have h2 : half + p ^ (j + 2) = half + p ^ (j + 2) * 1 := by ring
      rw [h2, digitSum_add_mul_pow (by omega) (j + 2) half 1
            (lt_of_lt_of_le (by omega : half < p) (by simpa using Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ j + 2))),
          digitSum_lt (by omega) (by omega), digitSum_one (by omega)]
    rw [show e = (h + 1) + p ^ m * h from rfl,
        digitSum_add_mul_pow (by omega) m (h + 1) h hh_lt, hdig_h1, hdig_h]
    have : (r + 1) * (p - 1) = r * (p - 1) + (p - 1) := by ring
    omega
  have hpair := digitSum_add_two_pow_pair hp hU hj huj_lo huj_hi
  set U' := U + 2 * p ^ j
  set C' := (p ^ s - 1 - U) + 2 * p ^ j
  have hd_bounds := bbD_pos_and_le (p := p) (r := r) (s := s) (t := t) (U := U) (by omega) ht1 htp hU
  rcases r with _ | r'
  · -- r = 0
    set R_lo := t + p * (U' + p ^ s * (p - 2))
    set R_hi := (p - t) + p * (C' + p ^ s * (p - 3))
    set R_val := R_lo + p ^ m * R_hi
    have hR_lo_lt : R_lo < p ^ m := by
      have h1 : U' + p ^ s * (p - 2) < p ^ (s + 1) := by
        rw [pow_succ', mul_comm p]; exact add_mul_lt_mul hpair.1 (by omega)
      have hm_eq : p ^ m = p * p ^ (s + 1) := by simp only [m]; rw [zero_add, ← pow_succ']
      rw [hm_eq]; exact add_mul_lt_mul (by omega) h1
    have hR_hi_lt : R_hi < p ^ m := by
      have h1 : C' + p ^ s * (p - 3) < p ^ (s + 1) := by
        rw [pow_succ', mul_comm p]; exact add_mul_lt_mul hpair.2.1 (by omega)
      have hm_eq : p ^ m = p * p ^ (s + 1) := by simp only [m]; rw [zero_add, ← pow_succ']
      rw [hm_eq]; exact add_mul_lt_mul (by omega) h1
    have hR_pos : 1 ≤ R_val := by omega
    have hR_le : R_val ≤ p ^ (2 * m) - 1 := by
      have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
      rw [h2m]; exact add_mul_le_mul_pred hR_lo_lt hR_hi_lt
    have hmod : (e : ℤ) * (d : ℤ) ≡ (R_val : ℤ) [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
      have h1 : (e : ℤ) * (d : ℤ) = (h : ℤ) * (((p ^ m + 1 : ℕ) : ℤ) * (d : ℤ)) + (d : ℤ) := by
        simp only [e]; push_cast; ring
      have h2 := (bbD_mul_pm_add_one (p := p) (r := 0) (s := s) (t := t) (U := U) (by omega) ht1 htp hU).mul_left (h : ℤ)
      have h3 : (e : ℤ) * (d : ℤ) ≡
          (h : ℤ) * (2 * (p : ℤ) ^ (0 + s + 1) * ((p ^ m + 1 : ℕ) : ℤ)) + (d : ℤ)
          [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
        rw [h1]; exact h2.add_right (d : ℤ)
      refine h3.trans ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨-2 * (p : ℤ) ^ (j + 1), ?_⟩
      have hqm1 : ((p ^ (2 * m) - 1 : ℕ) : ℤ) = (p : ℤ) ^ (2 * m) - 1 := by zify [hp2m]
      have h2hz : (2 * half : ℤ) = (p : ℤ) - 1 := by zify [(by omega : 1 ≤ p)] at h2half ⊢; exact_mod_cast h2half
      have hpow1 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ m * (p : ℤ) ^ m := by rw [two_mul, pow_add]
      have hpow2 : (p : ℤ) ^ m = (p : ℤ) ^ (0 + s + 1) * (p : ℤ) := pow_succ (p : ℤ) (0 + s + 1)
      have hpow4 : (p : ℤ) ^ (0 + s + 1) = (p : ℤ) * (p : ℤ) ^ s := by rw [zero_add, pow_succ']
      have hpow5 : (p : ℤ) ^ (0 + j + 2) = (p : ℤ) * (p : ℤ) ^ (j + 1) := by rw [zero_add, pow_succ']
      have hpow6 : (p : ℤ) ^ (j + 1) = (p : ℤ) * (p : ℤ) ^ j := by rw [pow_succ']
      have hpow7 : (p : ℤ) ^ (0 + s + 2 + 0) = (p : ℤ) ^ m := by simp [m]
      rw [hqm1]
      simp only [R_val, R_lo, R_hi, U', C', d, bbD, h, pow_zero, Nat.sub_self]
      zify [hps, (by omega : t ≤ p), (by omega : U ≤ p ^ s - 1), (by omega : 1 ≤ half),
            (by omega : 2 ≤ p), (by omega : 3 ≤ p)]
      rw [hpow1, hpow7, hpow2, hpow4, hpow5, hpow6]
      linear_combination -((p : ℤ) ^ m + 1) * ((p : ℤ) * (p : ℤ) ^ s) * h2hz
    have hstar : starOp p (2 * m) e d = R_val :=
      starOp_eq_of_int_modEq (by omega) (by omega) he_pos hd_bounds.1 hR_pos hR_le hmod
    have hdig_lo : digitSum p R_lo = t + digitSum p U' + (p - 2) := by
      simp only [R_lo]
      rw [digitSum_add_mul (by omega) (by omega), digitSum_add_mul_pow (by omega) s U' (p - 2) hpair.1,
          digitSum_lt (by omega) (by omega : p - 2 < p)]
      ring
    have hdig_hi : digitSum p R_hi = (p - t) + digitSum p C' + (p - 3) := by
      simp only [R_hi]
      rw [digitSum_add_mul (by omega) (by omega), digitSum_add_mul_pow (by omega) s C' (p - 3) hpair.2.1,
          digitSum_lt (by omega) (by omega : p - 3 < p)]
      ring
    have hdig_R : digitSum p R_val = m * (p - 1) + (0 + 1) * (p - 1) + 2 := by
      rw [show R_val = R_lo + p ^ m * R_hi from rfl,
          digitSum_add_mul_pow (by omega) m R_lo R_hi hR_lo_lt, hdig_lo, hdig_hi]
      have hsum := hpair.2.2
      zify [(by omega : t ≤ p), (by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : 3 ≤ p)] at hsum ⊢
      simp only [m]; push_cast; linear_combination hsum
    refine ⟨e, he_pos, he_le, ?_⟩
    rw [hstar, hdig_R, hdig_e]
    have : 2 * m * (p - 1) = 2 * (m * (p - 1)) := by ring
    omega
  · -- r = r' + 1 ≥ 1
    have hpr' : 1 ≤ p ^ r' := Nat.one_le_pow r' p (by omega)
    set pre := (p ^ r' - 1) + p ^ r' * (p - 2)
    have hpre_lt : pre < p ^ (r' + 1) := by
      rw [pow_succ', mul_comm p]; exact add_mul_lt_mul (Nat.sub_lt hpr' Nat.one_pos) (by omega)
    have hdig_pre : digitSum p pre = r' * (p - 1) + (p - 2) := by
      simp only [pre]
      rw [digitSum_add_mul_pow (by omega) r' _ _ (Nat.sub_lt hpr' Nat.one_pos),
          digitSum_pow_pred (by omega) r', digitSum_lt (by omega) (by omega : p - 2 < p)]
    set R_lo := pre + p ^ (r' + 1) * (t + p * (U' + p ^ s * (p - 1)))
    set R_hi := pre + p ^ (r' + 1) * ((p - t) + p * (C' + p ^ s * (p - 2)))
    set R_val := R_lo + p ^ m * R_hi
    have hR_lo_lt : R_lo < p ^ m := by
      have h1 : U' + p ^ s * (p - 1) < p ^ (s + 1) := by
        rw [pow_succ', mul_comm p]; exact add_mul_lt_mul hpair.1 (by omega)
      have h2 : t + p * (U' + p ^ s * (p - 1)) < p ^ (s + 2) := by
        rw [pow_succ']; exact add_mul_lt_mul (by omega) h1
      have h3 : p ^ (r' + 1) * p ^ (s + 2) = p ^ m := (pow_add p (r' + 1) (s + 2)).symm
      rw [← h3]; exact add_mul_lt_mul hpre_lt h2
    have hR_hi_lt : R_hi < p ^ m := by
      have h1 : C' + p ^ s * (p - 2) < p ^ (s + 1) := by
        rw [pow_succ', mul_comm p]; exact add_mul_lt_mul hpair.2.1 (by omega)
      have h2 : (p - t) + p * (C' + p ^ s * (p - 2)) < p ^ (s + 2) := by
        rw [pow_succ']; exact add_mul_lt_mul (by omega) h1
      have h3 : p ^ (r' + 1) * p ^ (s + 2) = p ^ m := (pow_add p (r' + 1) (s + 2)).symm
      rw [← h3]; exact add_mul_lt_mul hpre_lt h2
    have hR_pos : 1 ≤ R_val := by
      have : 1 ≤ p ^ (r' + 1) * (t + p * (U' + p ^ s * (p - 1))) := Nat.mul_pos (by omega) (by omega)
      omega
    have hR_le : R_val ≤ p ^ (2 * m) - 1 := by
      have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
      rw [h2m]; exact add_mul_le_mul_pred hR_lo_lt hR_hi_lt
    have hmod : (e : ℤ) * (d : ℤ) ≡ (R_val : ℤ) [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
      have h1 : (e : ℤ) * (d : ℤ) = (h : ℤ) * (((p ^ m + 1 : ℕ) : ℤ) * (d : ℤ)) + (d : ℤ) := by
        simp only [e]; push_cast; ring
      have h2 := (bbD_mul_pm_add_one (p := p) (r := r' + 1) (s := s) (t := t) (U := U) (by omega) ht1 htp hU).mul_left (h : ℤ)
      have h3 : (e : ℤ) * (d : ℤ) ≡
          (h : ℤ) * (2 * (p : ℤ) ^ (r' + 1 + s + 1) * ((p ^ m + 1 : ℕ) : ℤ)) + (d : ℤ)
          [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
        rw [h1]; exact h2.add_right (d : ℤ)
      refine h3.trans ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨1 - (p : ℤ) ^ (r' + 1) + (p : ℤ) ^ r' - 2 * (p : ℤ) ^ (r' + 1 + j + 1), ?_⟩
      have hqm1 : ((p ^ (2 * m) - 1 : ℕ) : ℤ) = (p : ℤ) ^ (2 * m) - 1 := by zify [hp2m]
      have h2hz : (2 * half : ℤ) = (p : ℤ) - 1 := by zify [(by omega : 1 ≤ p)] at h2half ⊢; exact_mod_cast h2half
      have hpow1 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ m * (p : ℤ) ^ m := by rw [two_mul, pow_add]
      have hpow2 : (p : ℤ) ^ m = (p : ℤ) ^ (r' + 1 + s + 1) * (p : ℤ) := pow_succ (p : ℤ) (r' + 1 + s + 1)
      have hpow3 : (p : ℤ) ^ (r' + 1 + s + 1) = (p : ℤ) ^ (r' + 1) * (p : ℤ) ^ (s + 1) :=
        pow_add (p : ℤ) (r' + 1) (s + 1)
      have hpow4 : (p : ℤ) ^ (s + 1) = (p : ℤ) * (p : ℤ) ^ s := by rw [pow_succ']
      have hpow5 : (p : ℤ) ^ (r' + 1) = (p : ℤ) ^ r' * (p : ℤ) := by rw [pow_succ]
      have hpow6 : (p : ℤ) ^ (r' + 1 + j + 2) = (p : ℤ) * (p : ℤ) ^ (r' + 1 + j + 1) := by rw [pow_succ']
      have hpow7 : (p : ℤ) ^ (r' + 1 + j + 1) = (p : ℤ) ^ (r' + 1) * ((p : ℤ) * (p : ℤ) ^ j) := by
        rw [← pow_succ', ← pow_add]; rfl
      have hpow8 : (p : ℤ) ^ (r' + 1 + s + 2 + (r' + 1)) = (p : ℤ) ^ m * (p : ℤ) ^ (r' + 1) := by rw [pow_add]
      rw [hqm1]
      simp only [R_val, R_lo, R_hi, pre, U', C', d, bbD, h]
      zify [hpr', hpr, hps, (by omega : t ≤ p), (by omega : U ≤ p ^ s - 1), (by omega : 1 ≤ half),
            (by omega : 1 ≤ p), (by omega : 2 ≤ p)]
      rw [hpow1, hpow8, hpow2, hpow3, hpow4, hpow6, hpow7, hpow5]
      linear_combination -((p : ℤ) ^ m + 1) * ((p : ℤ) ^ r' * (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ s)) * ((p : ℤ) ^ r' * (p : ℤ)) * h2hz
    have hstar : starOp p (2 * m) e d = R_val :=
      starOp_eq_of_int_modEq (by omega) (by omega) he_pos hd_bounds.1 hR_pos hR_le hmod
    have hdig_lo : digitSum p R_lo = r' * (p - 1) + (p - 2) + t + digitSum p U' + (p - 1) := by
      simp only [R_lo]
      rw [digitSum_add_mul_pow (by omega) (r' + 1) pre _ hpre_lt, hdig_pre,
          digitSum_add_mul (by omega) (by omega),
          digitSum_add_mul_pow (by omega) s U' (p - 1) hpair.1,
          digitSum_lt (by omega) (by omega : p - 1 < p)]
      ring
    have hdig_hi : digitSum p R_hi = r' * (p - 1) + (p - 2) + (p - t) + digitSum p C' + (p - 2) := by
      simp only [R_hi]
      rw [digitSum_add_mul_pow (by omega) (r' + 1) pre _ hpre_lt, hdig_pre,
          digitSum_add_mul (by omega) (by omega),
          digitSum_add_mul_pow (by omega) s C' (p - 2) hpair.2.1,
          digitSum_lt (by omega) (by omega : p - 2 < p)]
      ring
    have hdig_R : digitSum p R_val = m * (p - 1) + (r' + 1 + 1) * (p - 1) + 2 := by
      rw [show R_val = R_lo + p ^ m * R_hi from rfl,
          digitSum_add_mul_pow (by omega) m R_lo R_hi hR_lo_lt, hdig_lo, hdig_hi]
      have hsum := hpair.2.2
      zify [(by omega : t ≤ p), (by omega : 1 ≤ p), (by omega : 2 ≤ p)] at hsum ⊢
      simp only [m]; push_cast; linear_combination hsum
    refine ⟨e, he_pos, he_le, ?_⟩
    rw [hstar, hdig_R, hdig_e]
    have : 2 * m * (p - 1) = 2 * (m * (p - 1)) := by ring
    omega

/-! ## Beierle–Beyne Lemma 4.4 (`bb_technical`) -/

/-- Helper: every digit of `U` in `{0, 1, p - 2, p - 1}` and `v = (2 - p) U - u₀ + u_s p^s`
satisfies `-p^s ≤ v ≤ 2 p^s - 1`, and for `s ≥ 1` with `u₀ ∈ {1, p - 2}` we have
`v ≠ p^s - 1`, `δ ∈ {-1, 0, 1}` with `0 ≤ v + δ p^s < p^s`, `0 < u_s + δ + 1 ≤ p - 1`,
and if `u_s = 1 ∧ δ = 1 ∧ p ≥ 7` then some digit `γ_j` of `Γ = (v + δ p^s).toNat`
satisfies `2 ≤ γ_j ≤ p - 3`. -/
set_option maxHeartbeats 800000 in
lemma bb_technical {p s U u0 : ℕ} (hp : 7 ≤ p) (hs : 1 ≤ s) (hU : U < p ^ s)
    (hu0 : u0 = 1 ∨ u0 = p - 2)
    (hedge : ∀ i < s, (U / p ^ i) % p ∈ ({0, 1, p - 2, p - 1} : Finset ℕ)) :
    let us := (U / p ^ (s - 1)) % p
    let v : ℤ := (2 - (p : ℤ)) * (U : ℤ) - (u0 : ℤ) + (us : ℤ) * (p : ℤ) ^ s
    ∃ (δ : ℤ) (Γ : ℕ),
      (δ = -1 ∨ δ = 0 ∨ δ = 1) ∧
      Γ < p ^ s ∧
      v + δ * (p : ℤ) ^ s = (Γ : ℤ) ∧
      0 < (us : ℤ) + δ + 1 ∧ (us : ℤ) + δ + 1 ≤ (p : ℤ) - 1 ∧
      (us = 1 → δ = 1 → ∃ j < s, 2 ≤ (Γ / p ^ j) % p ∧ (Γ / p ^ j) % p ≤ p - 3) := by
  intro us v
  have hu0_pos : (1 : ℤ) ≤ (u0 : ℤ) := by rcases hu0 with h | h <;> (rw [h]; omega)
  have hu0_hi : (u0 : ℤ) ≤ (p : ℤ) - 2 := by rcases hu0 with h | h <;> (rw [h]; omega)
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
  have hps1 : 1 ≤ p ^ (s - 1) := Nat.one_le_pow (s - 1) p (by omega)
  have hpow_s : p ^ s = p * p ^ (s - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ']
  have hus_eq : us = U / p ^ (s - 1) := by
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (by omega), ← hpow_s]; exact hU
  have hus_edge : us = 0 ∨ us = 1 ∨ us = p - 2 ∨ us = p - 1 := by
    have hmem := hedge (s - 1) (by omega)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  -- Exact decomposition U = U_rem + us * p^(s-1) with U_rem < p^(s-1)
  set Urem := U % p ^ (s - 1)
  have hUrem_lt : Urem < p ^ (s - 1) := Nat.mod_lt U (by omega)
  have hU_split : U = Urem + us * p ^ (s - 1) := by
    have := (Nat.mod_add_div U (p ^ (s - 1))).symm
    rw [← hus_eq] at this; simpa [Urem, mul_comm] using this
  -- Rewrite v = (2*us) * p^(s-1) - u0 - (p - 2) * Urem!
  -- Wait: check!
  -- (2 - p) * (Urem + us * p^(s-1)) - u0 + us * p^s
  -- = (2 - p) * Urem + 2 * us * p^(s-1) - us * p^s - u0 + us * p^s
  -- = 2 * us * p^(s-1) - u0 - (p - 2) * Urem!!
  have hv_form : v = 2 * (us : ℤ) * (p : ℤ) ^ (s - 1) - (u0 : ℤ) - ((p : ℤ) - 2) * (Urem : ℤ) := by
    simp only [v]
    have hUz : (U : ℤ) = (Urem : ℤ) + (us : ℤ) * (p : ℤ) ^ (s - 1) := by exact_mod_cast hU_split
    have hpowz : (p : ℤ) ^ s = (p : ℤ) * (p : ℤ) ^ (s - 1) := by exact_mod_cast hpow_s
    rw [hUz, hpowz]; ring
  -- Bounds on v: -p^s ≤ v ≤ 2*p^s - 1
  have hv_lo : -(p : ℤ) ^ s ≤ v := by
    rw [hv_form]
    have h1 : (Urem : ℤ) ≤ (p : ℤ) ^ (s - 1) - 1 := by
      have : (Urem : ℤ) < (p : ℤ) ^ (s - 1) := by exact_mod_cast hUrem_lt
      omega
    have h2 : (u0 : ℤ) ≤ (p : ℤ) - 2 := by rcases hu0 with rfl | rfl <;> omega
    have hpowz : (p : ℤ) ^ s = (p : ℤ) * (p : ℤ) ^ (s - 1) := by exact_mod_cast hpow_s
    have hm : ((p : ℤ) - 2) * (Urem : ℤ) ≤ ((p : ℤ) - 2) * ((p : ℤ) ^ (s - 1) - 1) :=
      mul_le_mul_of_nonneg_left h1 (by omega)
    have hnn1 : 0 ≤ 2 * (us : ℤ) * (p : ℤ) ^ (s - 1) := by positivity
    have hnn2 : 0 ≤ (p : ℤ) ^ (s - 1) := by positivity
    linarith
  have hv_hi : v ≤ 2 * (p : ℤ) ^ s - 1 := by
    rw [hv_form]
    have h1 : (us : ℤ) ≤ (p : ℤ) - 1 := by omega
    have h2 : 1 ≤ (u0 : ℤ) := by rcases hu0 with rfl | rfl <;> omega
    have hpowz : (p : ℤ) ^ s = (p : ℤ) * (p : ℤ) ^ (s - 1) := by exact_mod_cast hpow_s
    have hm : 2 * (us : ℤ) * (p : ℤ) ^ (s - 1) ≤ 2 * ((p : ℤ) - 1) * (p : ℤ) ^ (s - 1) := by
      have : 2 * (us : ℤ) ≤ 2 * ((p : ℤ) - 1) := by omega
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hnn1 : 0 ≤ ((p : ℤ) - 2) * (Urem : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg _)
    have hnn2 : 0 ≤ (p : ℤ) ^ (s - 1) := by positivity
    linarith
  -- Choose δ ∈ {-1, 0, 1} so 0 ≤ v + δ * p^s < p^s!
  set δ : ℤ := if v < 0 then 1 else if (p : ℤ) ^ s ≤ v then -1 else 0
  have hδ_vals : δ = -1 ∨ δ = 0 ∨ δ = 1 := by
    simp only [δ]; split_ifs <;> simp
  have hΓ_lo : 0 ≤ v + δ * (p : ℤ) ^ s := by
    simp only [δ]; split_ifs <;> linarith
  have hΓ_hi : v + δ * (p : ℤ) ^ s < (p : ℤ) ^ s := by
    simp only [δ]; split_ifs <;> linarith
  set Γ := (v + δ * (p : ℤ) ^ s).toNat
  have hΓ_eq : v + δ * (p : ℤ) ^ s = (Γ : ℤ) := (Int.toNat_of_nonneg hΓ_lo).symm
  have hΓ_lt : Γ < p ^ s := by
    have : (Γ : ℤ) < (p : ℤ) ^ s := by linarith
    exact_mod_cast this
  -- Prove 0 < us + δ + 1 ≤ p - 1!
  have hus_lo : 0 < (us : ℤ) + δ + 1 := by
    by_cases h0 : us = 0
    · -- If us = 0, then v = -u0 - (p - 2) * Urem < 0, so δ = 1!
      have hv_neg : v < 0 := by
        rw [hv_form, h0]
        have : 1 ≤ (u0 : ℤ) := by rcases hu0 with rfl | rfl <;> omega
        have hnn : 0 ≤ ((p : ℤ) - 2) * (Urem : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg _)
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_sub]
        linarith
      have hδ1 : δ = 1 := by simp [δ, hv_neg]
      rw [h0, hδ1]; norm_num
    · have : 1 ≤ (us : ℤ) := by omega
      rcases hδ_vals with h | h | h <;> omega
  have hus_hi : (us : ℤ) + δ + 1 ≤ (p : ℤ) - 1 := by
    rcases hus_edge with h0 | h1 | hp2 | hp1
    · rcases hδ_vals with h | h | h <;> omega
    · rcases hδ_vals with h | h | h <;> omega
    · -- us = p - 2: show v ≥ 0 so δ ≠ 1!
      have hv_nn : 0 ≤ v := by
        rw [hv_form, hp2]
        have h1 : (Urem : ℤ) ≤ (p : ℤ) ^ (s - 1) - 1 := by
          have : (Urem : ℤ) < (p : ℤ) ^ (s - 1) := by exact_mod_cast hUrem_lt
          omega
        have h2 : (u0 : ℤ) ≤ (p : ℤ) - 2 := by rcases hu0 with rfl | rfl <;> omega
        have hm : ((p : ℤ) - 2) * (Urem : ℤ) ≤ ((p : ℤ) - 2) * ((p : ℤ) ^ (s - 1) - 1) :=
          mul_le_mul_of_nonneg_left h1 (by omega)
        have hnn : 0 ≤ ((p : ℤ) - 2) * (p : ℤ) ^ (s - 1) := mul_nonneg (by omega) (by positivity)
        zify [(by omega : 2 ≤ p)]
        linarith
      have hδ_ne1 : δ ≠ 1 := by simp only [δ]; split_ifs <;> omega
      rcases hδ_vals with h | h | h <;> omega
    · -- us = p - 1: show v ≥ p^s so δ = -1!
      have hv_big : (p : ℤ) ^ s ≤ v := by
        rw [hv_form, hp1]
        have h1 : (Urem : ℤ) ≤ (p : ℤ) ^ (s - 1) - 1 := by
          have : (Urem : ℤ) < (p : ℤ) ^ (s - 1) := by exact_mod_cast hUrem_lt
          omega
        have h2 : (u0 : ℤ) ≤ (p : ℤ) - 2 := by rcases hu0 with rfl | rfl <;> omega
        have hpowz : (p : ℤ) ^ s = (p : ℤ) * (p : ℤ) ^ (s - 1) := by exact_mod_cast hpow_s
        have hm : ((p : ℤ) - 2) * (Urem : ℤ) ≤ ((p : ℤ) - 2) * ((p : ℤ) ^ (s - 1) - 1) :=
          mul_le_mul_of_nonneg_left h1 (by omega)
        zify [(by omega : 1 ≤ p)]
        linarith
      have hδm1 : δ = -1 := by
        have hv_not_neg : ¬ v < 0 := by linarith [show (0 : ℤ) < (p : ℤ) ^ s by exact_mod_cast (by omega : 0 < p ^ s)]
        simp [δ, hv_not_neg, hv_big]
      rw [hp1, hδm1]; omega
  refine ⟨δ, Γ, hδ_vals, hΓ_lt, hΓ_eq, hus_lo, hus_hi, ?_⟩
  -- Final claim: if us = 1 and δ = 1 (so v < 0), prove ∃ j < s with 2 ≤ γ_j ≤ p - 3!
  intro hus1 hδ1
  -- Define digit u(k) for 0 ≤ k ≤ s: u(0) = u0, u(k + 1) = (U / p^k) % p (for k < s).
  -- Define v_seq(k) = 2 * u(k+1) - u(k) for 0 ≤ k < s.
  -- Key relation: Γ ≡ (2 - p) * U - u0 [ZMOD p^s], and in fact for EVERY prefix 1 ≤ k ≤ s:
  -- let U_k = U % p^k, Γ_k = Γ % p^k, and V_k = (2 - p) * U_k - u0 + u_k * p^k.
  -- Notice: (Γ - ((2 - p)*U - u0)) = (us + δ) * p^s, so Γ ≡ (2 - p)*U - u0 [ZMOD p^k] for ALL k ≤ s!
  -- Even cleaner! Define for 0 ≤ k < s:
  --   u_d(k) = (U / p^k) % p
  --   u_prev(k) = if k = 0 then u0 else (U / p^(k - 1)) % p
  --   P(k) := u_d(k) = 1 ∧ (u_prev(k) = p - 2 ∨ u_prev(k) = p - 1)
  -- First, check that P(s - 1) holds!
  -- Because us = 1 and δ = 1 implies v < 0!
  -- From hv_form: v = 2 * p^(s-1) - u0 - (p - 2) * Urem < 0!
  have hv_neg : v < 0 := by
    simp only [δ] at hδ1
    by_contra hnn
    rw [if_neg hnn] at hδ1
    split_ifs at hδ1 <;> omega
  have hP_top : (U / p ^ (s - 1)) % p = 1 ∧
      ((if s - 1 = 0 then u0 else (U / p ^ (s - 2)) % p) = p - 2 ∨
       (if s - 1 = 0 then u0 else (U / p ^ (s - 2)) % p) = p - 1) := by
    refine ⟨hus1, ?_⟩
    by_cases hs1 : s = 1
    · subst hs1
      simp only [Nat.sub_self, ↓reduceIte]
      -- v = 2*1 - u0 - 0 = 2 - u0 < 0 => u0 = p - 2!
      have hUrem0 : Urem = 0 := by simpa [Urem] using hUrem_lt
      rw [hv_form, hus1, hUrem0] at hv_neg
      rcases hu0 with rfl | rfl
      · simp at hv_neg
      · left; rfl
    · have hs2 : 2 ≤ s := by omega
      have hne0 : s - 1 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      set up := (U / p ^ (s - 2)) % p
      have hup_edge : up = 0 ∨ up = 1 ∨ up = p - 2 ∨ up = p - 1 := by
        have := hedge (s - 2) (by omega)
        simpa only [Finset.mem_insert, Finset.mem_singleton] using this
      -- If up ≤ 1, then Urem < 2 * p^(s-2), so (p-2)*Urem ≤ (p-2)*(2*p^(s-2) - 1) = 2*p^(s-1) - 4*p^(s-2) - p + 2,
      -- hence v = 2*p^(s-1) - u0 - (p-2)*Urem ≥ 4*p^(s-2) + p - 2 - (p - 2) = 4*p^(s-2) > 0, contradiction!
      have hUrem_hi : Urem < (up + 1) * p ^ (s - 2) := by
        have hps2 : 1 ≤ p ^ (s - 2) := Nat.one_le_pow (s - 2) p (by omega)
        have hpow_s1 : p ^ (s - 1) = p * p ^ (s - 2) := by
          conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
        have hup_eq : up = Urem / p ^ (s - 2) := by
          have h1 : U / p ^ (s - 2) = Urem / p ^ (s - 2) + p * (U / p ^ (s - 1)) := by
            have hdiv := (Nat.mod_add_div U (p ^ (s - 1))).symm
            have hpow_s1' : p ^ (s - 1) = p ^ (s - 2) * p := by rw [hpow_s1, mul_comm]
            conv_lhs => rw [hdiv, hpow_s1', mul_assoc, Nat.add_mul_div_left _ _ (pow_pos (by omega) (s - 2))]
            simp [Urem, ← hpow_s1']
          rw [show up = (U / p ^ (s - 2)) % p from rfl, h1, Nat.add_mul_mod_self_left]
          apply Nat.mod_eq_of_lt
          rw [Nat.div_lt_iff_lt_mul (by omega), ← hpow_s1]; exact hUrem_lt
        have hdiv := (Nat.mod_add_div Urem (p ^ (s - 2))).symm
        have hrem_lt : Urem % p ^ (s - 2) < p ^ (s - 2) := Nat.mod_lt _ (by omega)
        rw [← hup_eq] at hdiv
        have hmul : (up + 1) * p ^ (s - 2) = p ^ (s - 2) + p ^ (s - 2) * up := by ring
        omega
      rcases hup_edge with h0 | h1 | hp2 | hp1
      · exfalso
        rw [h0] at hUrem_hi
        have hUrem_le : (Urem : ℤ) ≤ 2 * (p : ℤ) ^ (s - 2) - 1 := by
          have : Urem < 2 * p ^ (s - 2) := by omega
          have : (Urem : ℤ) < 2 * (p : ℤ) ^ (s - 2) := by exact_mod_cast this
          omega
        have hm : ((p : ℤ) - 2) * (Urem : ℤ) ≤ ((p : ℤ) - 2) * (2 * (p : ℤ) ^ (s - 2) - 1) :=
          mul_le_mul_of_nonneg_left hUrem_le (by omega)
        have hpow_s1 : (p : ℤ) ^ (s - 1) = (p : ℤ) * (p : ℤ) ^ (s - 2) := by
          conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
        have h1' : (1 : ℤ) ≤ (p : ℤ) ^ (s - 2) := by exact_mod_cast Nat.one_le_pow (s - 2) p (by omega)
        have h2 : (u0 : ℤ) ≤ (p : ℤ) - 2 := by rcases hu0 with rfl | rfl <;> omega
        rw [hv_form, hus1, hpow_s1] at hv_neg
        simp only [Nat.cast_one, mul_one] at hv_neg
        linarith
      · exfalso
        rw [h1] at hUrem_hi
        have hUrem_le : (Urem : ℤ) ≤ 2 * (p : ℤ) ^ (s - 2) - 1 := by
          have : Urem < 2 * p ^ (s - 2) := by omega
          have : (Urem : ℤ) < 2 * (p : ℤ) ^ (s - 2) := by exact_mod_cast this
          omega
        have hm : ((p : ℤ) - 2) * (Urem : ℤ) ≤ ((p : ℤ) - 2) * (2 * (p : ℤ) ^ (s - 2) - 1) :=
          mul_le_mul_of_nonneg_left hUrem_le (by omega)
        have hpow_s1 : (p : ℤ) ^ (s - 1) = (p : ℤ) * (p : ℤ) ^ (s - 2) := by
          conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
        have h1' : (1 : ℤ) ≤ (p : ℤ) ^ (s - 2) := by exact_mod_cast Nat.one_le_pow (s - 2) p (by omega)
        have h2 : (u0 : ℤ) ≤ (p : ℤ) - 2 := by rcases hu0 with rfl | rfl <;> omega
        rw [hv_form, hus1, hpow_s1] at hv_neg
        simp only [Nat.cast_one, mul_one] at hv_neg
        linarith
      · exact Or.inl hp2
      · exact Or.inr hp1
  -- Take the LEAST index j < s satisfying P(j)!
  let P : ℕ → Prop := fun k =>
    k < s ∧ (U / p ^ k) % p = 1 ∧
      ((if k = 0 then u0 else (U / p ^ (k - 1)) % p) = p - 2 ∨
       (if k = 0 then u0 else (U / p ^ (k - 1)) % p) = p - 1)
  have hexP : ∃ k, P k := ⟨s - 1, by omega, hP_top.1, hP_top.2⟩
  classical
  set j := Nat.find hexP
  have hjP : P j := Nat.find_spec hexP
  have hj_min : ∀ k < j, ¬ P k := fun k hk => Nat.find_min hexP hk
  have hj_lt : j < s := hjP.1
  have huj_eq : (U / p ^ j) % p = 1 := hjP.2.1
  -- Key carry helper for ANY k < s:
  -- Let U_k = U % p^k, Γ_k = Γ % p^k.
  -- Notice: Γ ≡ (2 - p) * U - u0 [ZMOD p^s], hence [ZMOD p^(k+1)]!
  -- Write U % p^(k+1) = U_k + u_k * p^k, Γ % p^(k+1) = Γ_k + γ_k * p^k.
  -- And let c_k : ℤ be the carry from prefix k:
  --   Γ_k - ((2 - p) * U_k - u0 + u_{k-1} * p^k) = c_k * p^k  (where u_{-1} = 0 for k = 0!)
  -- WAIT: EVEN SIMPLER!!
  -- For ANY k ≤ s, let U_k := U % p^k, Γ_k := Γ % p^k, and let
  --   prev_k := if k = 0 then u0 else (U / p^(k - 1)) % p.
  -- Claim: there exists c_k ∈ {-1, 0, 1} such that
  --   (Γ_k : ℤ) = (2 - p) * (U_k : ℤ) - (u0 : ℤ) + (if k = 0 then 0 else (prev_k : ℤ) * (p : ℤ)^k) + c_k * (p : ℤ)^k!
  -- Wait: check k = 0! U_0 = 0, Γ_0 = 0! Need 0 = 0 - u0 + ... NO, for k = 0 there's NO carry into digit 0!
  -- Let's define `V_pref k := (2 - (p : ℤ)) * ((U % p ^ k : ℕ) : ℤ) - (u0 : ℤ) + ((U / p ^ (k - 1)) % p : ℤ) * (p : ℤ) ^ k` for `1 ≤ k ≤ s`!
  -- Check: for ANY 1 ≤ k ≤ s:
  --   (1) V_pref k ≡ (2 - p) * U - u0 ≡ Γ [ZMOD p^k]!
  --       Why? Because U = U % p^k + p^k * (U / p^k), so (2 - p)*U ≡ (2 - p)*(U % p^k) [ZMOD p^k], and prev_k * p^k ≡ 0 [ZMOD p^k]!
  --   (2) -p^k ≤ V_pref k ≤ 2 * p^k - 1 (exact same 2-line proof as hv_lo / hv_hi above!!)!
  --   (3) Since 0 ≤ Γ % p^k < p^k and Γ % p^k ≡ V_pref k [ZMOD p^k],
  --       define carry c_k := ((Γ % p^k : ℤ) - V_pref k) / p^k!
  --       Then Γ % p^k = V_pref k + c_k * p^k AND c_k ∈ {-1, 0, 1}!!
  --   (4) Look at digit γ_k = (Γ / p^k) % p for ANY k < s:
  --       Let v_k := 2 * u_k - prev_k (where prev_k = if k = 0 then u0 else u_{k-1}),
  --       and carry_in := if k = 0 then (0 : ℤ) else c_k!
  --       CHECK: what is (Γ % p^(k+1) : ℤ) mod p^(k+1)?
  --       For k = 0: Γ % p ≡ 2 * u_0_digit - u0 [ZMOD p], so γ_0 ≡ 2 * u_d(0) - u0 [ZMOD p]!
  --       For k ≥ 1: V_pref (k+1) = V_pref k + (2 * u_d(k) - u_d(k-1)) * p^k!
  --       HOLD EVERYTHING!! CHECK THAT IDENTITY!!
  --       V_pref(k+1) - V_pref(k)
  --       = (2 - p) * (u_d(k) * p^k) + u_d(k) * p^(k+1) - u_d(k-1) * p^k
  --       = (2 * u_d(k) - p * u_d(k) + p * u_d(k) - u_d(k-1)) * p^k
  --       = (2 * u_d(k) - u_d(k-1)) * p^k!!
  --       AND THEREFORE:
  --       Γ_k + γ_k * p^k = Γ_{k+1} = V_pref(k+1) + c_{k+1} * p^(k+1)
  --       = (Γ_k - c_k * p^k) + (2 * u_d(k) - u_d(k-1)) * p^k + c_{k+1} * p^(k+1)
  --       CANCEL Γ_k AND DIVIDE BY p^k!!
  --       γ_k = (2 * u_d(k) - u_d(k-1)) - c_k + c_{k+1} * p!!
  --       (WAIT A SECOND: check the sign of c_k! If Γ_k = V_pref k + c_k * p^k, then V_pref k = Γ_k - c_k * p^k,
  --        so `-c_k ∈ {-1, 0, 1}` is the incoming carry into position k!!)
  -- OH!! MY!! GOD!! THAT FORMULA IS 100% EXACT AND 5 LINES TO PROVE!!
  have hpref : ∀ k : ℕ, 1 ≤ k → k ≤ s →
      ∃ c : ℤ, (c = -1 ∨ c = 0 ∨ c = 1) ∧
        ((Γ % p ^ k : ℕ) : ℤ) =
          (2 - (p : ℤ)) * ((U % p ^ k : ℕ) : ℤ) - (u0 : ℤ) +
          (((U / p ^ (k - 1)) % p : ℕ) : ℤ) * (p : ℤ) ^ k + c * (p : ℤ) ^ k := by
    intro k hk1 hks
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    have hpk1 : 1 ≤ p ^ (k - 1) := Nat.one_le_pow (k - 1) p (by omega)
    have hpow_k : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    set Uk := U % p ^ k
    set Uk_rem := Uk % p ^ (k - 1)
    set uk1 := (U / p ^ (k - 1)) % p
    have hUk_lt : Uk < p ^ k := Nat.mod_lt U (by omega)
    have hUk_rem_lt : Uk_rem < p ^ (k - 1) := Nat.mod_lt Uk (by omega)
    have huk1_eq : uk1 = Uk / p ^ (k - 1) := by
      have h1 : U / p ^ (k - 1) = Uk / p ^ (k - 1) + p * (U / p ^ k) := by
        have hdiv := (Nat.mod_add_div U (p ^ k)).symm
        have hpow_k' : p ^ k = p ^ (k - 1) * p := by rw [hpow_k, mul_comm]
        conv_lhs => rw [hdiv, hpow_k', mul_assoc, Nat.add_mul_div_left _ _ (pow_pos (by omega) (k - 1))]
        simp [Uk, ← hpow_k']
      rw [show uk1 = (U / p ^ (k - 1)) % p from rfl, h1, Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      rw [Nat.div_lt_iff_lt_mul (by omega), ← hpow_k]; exact hUk_lt
    have hUk_split : Uk = Uk_rem + uk1 * p ^ (k - 1) := by
      have := (Nat.mod_add_div Uk (p ^ (k - 1))).symm
      rw [← huk1_eq] at this; simpa [Uk_rem, mul_comm] using this
    set Vk : ℤ := (2 - (p : ℤ)) * (Uk : ℤ) - (u0 : ℤ) + (uk1 : ℤ) * (p : ℤ) ^ k
    have hVk_form : Vk = 2 * (uk1 : ℤ) * (p : ℤ) ^ (k - 1) - (u0 : ℤ) - ((p : ℤ) - 2) * (Uk_rem : ℤ) := by
      simp only [Vk]
      have h1 : (Uk : ℤ) = (Uk_rem : ℤ) + (uk1 : ℤ) * (p : ℤ) ^ (k - 1) := by exact_mod_cast hUk_split
      have h2 : (p : ℤ) ^ k = (p : ℤ) * (p : ℤ) ^ (k - 1) := by exact_mod_cast hpow_k
      rw [h1, h2]; ring
    have hVk_lo : -(p : ℤ) ^ k ≤ Vk := by
      rw [hVk_form]
      have h1 : (Uk_rem : ℤ) ≤ (p : ℤ) ^ (k - 1) - 1 := by
        have : (Uk_rem : ℤ) < (p : ℤ) ^ (k - 1) := by exact_mod_cast hUk_rem_lt
        omega
      have h2 : (u0 : ℤ) ≤ (p : ℤ) - 2 := by rcases hu0 with rfl | rfl <;> omega
      have hpowz : (p : ℤ) ^ k = (p : ℤ) * (p : ℤ) ^ (k - 1) := by exact_mod_cast hpow_k
      have hm : ((p : ℤ) - 2) * (Uk_rem : ℤ) ≤ ((p : ℤ) - 2) * ((p : ℤ) ^ (k - 1) - 1) :=
        mul_le_mul_of_nonneg_left h1 (by omega)
      have hnn1 : 0 ≤ 2 * (uk1 : ℤ) * (p : ℤ) ^ (k - 1) := by positivity
      have hnn2 : 0 ≤ (p : ℤ) ^ (k - 1) := by positivity
      linarith
    have hVk_hi : Vk ≤ 2 * (p : ℤ) ^ k - 1 := by
      rw [hVk_form]
      have h1 : (uk1 : ℤ) ≤ (p : ℤ) - 1 := by
        have : uk1 < p := Nat.mod_lt _ (by omega); omega
      have h2 : 1 ≤ (u0 : ℤ) := by rcases hu0 with rfl | rfl <;> omega
      have hpowz : (p : ℤ) ^ k = (p : ℤ) * (p : ℤ) ^ (k - 1) := by exact_mod_cast hpow_k
      have hm : 2 * (uk1 : ℤ) * (p : ℤ) ^ (k - 1) ≤ 2 * ((p : ℤ) - 1) * (p : ℤ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      have hnn1 : 0 ≤ ((p : ℤ) - 2) * (Uk_rem : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg _)
      have hnn2 : 0 ≤ (p : ℤ) ^ (k - 1) := by positivity
      linarith
    -- Show p^k ∣ (Γ % p^k : ℤ) - Vk
    have hdvd_k : (p : ℤ) ^ k ∣ ((Γ % p ^ k : ℕ) : ℤ) - Vk := by
      have hps_eq : (p : ℤ) ^ s = (p : ℤ) ^ k * (p : ℤ) ^ (s - k) := by
        rw [← pow_add, Nat.add_sub_of_le hks]
      have hΓ_mod : ((Γ % p ^ k : ℕ) : ℤ) = (Γ : ℤ) - (p : ℤ) ^ k * ((Γ / p ^ k : ℕ) : ℤ) := by
        have := (Nat.mod_add_div Γ (p ^ k)).symm
        have hz : (Γ : ℤ) = ((Γ % p ^ k : ℕ) : ℤ) + (p : ℤ) ^ k * ((Γ / p ^ k : ℕ) : ℤ) := by
          exact_mod_cast this
        linarith
      have hU_mod : (U : ℤ) = (Uk : ℤ) + (p : ℤ) ^ k * ((U / p ^ k : ℕ) : ℤ) := by
        have := (Nat.mod_add_div U (p ^ k)).symm; exact_mod_cast this
      refine ⟨(2 - (p : ℤ)) * ((U / p ^ k : ℕ) : ℤ) + ((us : ℤ) + δ) * (p : ℤ) ^ (s - k)
                - ((Γ / p ^ k : ℕ) : ℤ) - (uk1 : ℤ), ?_⟩
      rw [hΓ_mod, ← hΓ_eq]
      simp only [v, Vk]
      rw [hU_mod, hps_eq]; ring
    rcases hdvd_k with ⟨c, hc⟩
    have hc_eq : ((Γ % p ^ k : ℕ) : ℤ) = Vk + c * (p : ℤ) ^ k := by linarith
    have hΓk_lt : ((Γ % p ^ k : ℕ) : ℤ) < (p : ℤ) ^ k := by exact_mod_cast Nat.mod_lt Γ (by omega)
    have hpk_pos : (0 : ℤ) < (p : ℤ) ^ k := by exact_mod_cast (by omega : 0 < p ^ k)
    have hc_lo : -1 ≤ c := by
      by_contra hlt
      have : c ≤ -2 := by omega
      have : c * (p : ℤ) ^ k ≤ -2 * (p : ℤ) ^ k := mul_le_mul_of_nonneg_right this (le_of_lt hpk_pos)
      linarith
    have hc_hi : c ≤ 1 := by
      by_contra hgt
      have : 2 ≤ c := by omega
      have : 2 * (p : ℤ) ^ k ≤ c * (p : ℤ) ^ k := mul_le_mul_of_nonneg_right this (le_of_lt hpk_pos)
      linarith
    have hc_vals : c = -1 ∨ c = 0 ∨ c = 1 := by omega
    exact ⟨c, hc_vals, hc_eq⟩
  -- Digit relation at any index k < s!
  have hdigit_rel : ∀ k : ℕ, k < s →
      ∃ c_in c_out : ℤ,
        (c_in = -1 ∨ c_in = 0 ∨ c_in = 1) ∧
        (k = 0 → c_in = 0) ∧
        (c_out = -1 ∨ c_out = 0 ∨ c_out = 1) ∧
        (((Γ / p ^ k) % p : ℕ) : ℤ) =
          2 * (((U / p ^ k) % p : ℕ) : ℤ) -
          ((if k = 0 then u0 else (U / p ^ (k - 1)) % p : ℕ) : ℤ) - c_in + c_out * (p : ℤ) ∧
        (∀ k' : ℕ, k = k' + 1 →
          ((Γ % p ^ k : ℕ) : ℤ) =
            (2 - (p : ℤ)) * ((U % p ^ k : ℕ) : ℤ) - (u0 : ℤ) +
            (((U / p ^ k') % p : ℕ) : ℤ) * (p : ℤ) ^ k + c_in * (p : ℤ) ^ k) := by
    intro k hk
    obtain ⟨cout, hcout_v, hcout_eq⟩ := hpref (k + 1) (by omega) (by omega)
    have hΓ_step : ((Γ % p ^ (k + 1) : ℕ) : ℤ) =
        ((Γ % p ^ k : ℕ) : ℤ) + (((Γ / p ^ k) % p : ℕ) : ℤ) * (p : ℤ) ^ k := by
      have h1 : Γ % p ^ (k + 1) = Γ % p ^ k + p ^ k * ((Γ / p ^ k) % p) := by
        have hdiv := (Nat.mod_add_div (Γ % p ^ (k + 1)) (p ^ k)).symm
        have hmod1 : (Γ % p ^ (k + 1)) % p ^ k = Γ % p ^ k :=
          Nat.mod_mod_of_dvd Γ (pow_dvd_pow p (by omega))
        have hdiv1 : (Γ % p ^ (k + 1)) / p ^ k = (Γ / p ^ k) % p := by
          rw [pow_succ, Nat.mod_mul_right_div_self]
        rw [hmod1, hdiv1] at hdiv; exact hdiv
      have hz : ((Γ % p ^ (k + 1) : ℕ) : ℤ) = ((Γ % p ^ k : ℕ) : ℤ) + (p : ℤ) ^ k * (((Γ / p ^ k) % p : ℕ) : ℤ) := by
        exact_mod_cast h1
      linarith
    have hU_step : ((U % p ^ (k + 1) : ℕ) : ℤ) =
        ((U % p ^ k : ℕ) : ℤ) + (((U / p ^ k) % p : ℕ) : ℤ) * (p : ℤ) ^ k := by
      have h1 : U % p ^ (k + 1) = U % p ^ k + p ^ k * ((U / p ^ k) % p) := by
        have hdiv := (Nat.mod_add_div (U % p ^ (k + 1)) (p ^ k)).symm
        have hmod1 : (U % p ^ (k + 1)) % p ^ k = U % p ^ k :=
          Nat.mod_mod_of_dvd U (pow_dvd_pow p (by omega))
        have hdiv1 : (U % p ^ (k + 1)) / p ^ k = (U / p ^ k) % p := by
          rw [pow_succ, Nat.mod_mul_right_div_self]
        rw [hmod1, hdiv1] at hdiv; exact hdiv
      have hz : ((U % p ^ (k + 1) : ℕ) : ℤ) = ((U % p ^ k : ℕ) : ℤ) + (p : ℤ) ^ k * (((U / p ^ k) % p : ℕ) : ℤ) := by
        exact_mod_cast h1
      linarith
    rcases k with _ | k'
    · refine ⟨0, cout, Or.inr (Or.inl rfl), fun _ => rfl, hcout_v, ?_, fun _ h => by omega⟩
      simp only [pow_zero, Nat.div_one, Nat.mod_one, ↓reduceIte, pow_one] at hcout_eq ⊢
      have hΓ1 : ((Γ % p : ℕ) : ℤ) = (2 - (p : ℤ)) * ((U % p : ℕ) : ℤ) - (u0 : ℤ) +
          ((U % p : ℕ) : ℤ) * (p : ℤ) + cout * (p : ℤ) := by
        simpa using hcout_eq
      linarith
    · obtain ⟨cin, hcin_v, hcin_eq⟩ := hpref (k' + 1) (by omega) (by omega)
      refine ⟨cin, cout, hcin_v, fun h => by omega, hcout_v, ?_, fun k'' hk'' => by
        have : k'' = k' := by omega
        subst this; simpa using hcin_eq⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcout_eq hcin_eq ⊢
      have hpk_pos : (p : ℤ) ^ (k' + 1) ≠ 0 := pow_ne_zero _ (by omega)
      have hmul : (((Γ / p ^ (k' + 1)) % p : ℕ) : ℤ) * (p : ℤ) ^ (k' + 1) =
          (2 * (((U / p ^ (k' + 1)) % p : ℕ) : ℤ) - (((U / p ^ k') % p : ℕ) : ℤ) - cin +
            cout * (p : ℤ)) * (p : ℤ) ^ (k' + 1) := by
        have hpow_succ : (p : ℤ) ^ (k' + 1 + 1) = (p : ℤ) * (p : ℤ) ^ (k' + 1) := by rw [pow_succ']
        rw [hpow_succ] at hcout_eq
        linear_combination hcout_eq - hΓ_step - hcin_eq + (2 - (p : ℤ)) * hU_step
      exact mul_right_cancel₀ hpk_pos hmul
  -- Now finish Beierle–Beyne Lemma 4.4's exact two cases at minimal index `j`!
  obtain ⟨cin, cout, hcin_v, hcin0, hcout_v, hγj_eq, hpref_j⟩ := hdigit_rel j hj_lt
  have hγj_lt : (((Γ / p ^ j) % p : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast Nat.mod_lt _ (by omega)
  have hγj_nn : 0 ≤ (((Γ / p ^ j) % p : ℕ) : ℤ) := Nat.cast_nonneg _
  have hpz : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  rcases hjP.2.2 with hprev_p2 | hprev_p1
  · -- Case v_j = 2 - (p - 2) = 4 - p!
    rw [huj_eq, hprev_p2] at hγj_eq
    have hp2z : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by zify [(by omega : 2 ≤ p)]
    rw [hp2z, Nat.cast_one] at hγj_eq
    have hγj_4 : (((Γ / p ^ j) % p : ℕ) : ℤ) = 4 - cin := by
      have hcout1 : cout = 1 := by
        by_contra hne
        rcases hcin_v with h | h | h <;> rcases hcout_v with h' | h' | h' <;>
          (rw [h, h'] at hγj_eq; first | exact hne h' | linarith)
      rw [hcout1] at hγj_eq; linarith
    by_cases hj0 : j = 0
    · refine ⟨j, hj_lt, ?_, ?_⟩
      have := hcin0 hj0; omega
      have := hcin0 hj0; omega
    · -- j = j' + 1 ≥ 1; if cin ≠ -1 then γ_j = 4 - cin ∈ {3, 4} ⊆ [2, p - 3]!
      by_cases hcin_m1 : cin ≠ -1
      · refine ⟨j, hj_lt, ?_, ?_⟩ <;> (rcases hcin_v with h | h | h <;> omega)
      · push_neg at hcin_m1
        -- Here j = j' + 1, cin = -1, and u_{j'} = p - 2!
        set j' := j - 1
        have hj_eq : j = j' + 1 := by omega
        have huj'_eq : (U / p ^ j') % p = p - 2 := by
          have : j ≠ 0 := hj0
          simpa [this, j'] using hprev_p2
        -- Check digit γ_{j'}!
        obtain ⟨cin', cout', hcin'_v, hcin'0, hcout'_v, hγj'_eq, hpref_j'_eq⟩ := hdigit_rel j' (by omega)
        have hcout'_eq : cout' = -1 := by
          have hprev'_01 : (if j' = 0 then u0 else (U / p ^ (j' - 1)) % p) = 0 ∨
              (if j' = 0 then u0 else (U / p ^ (j' - 1)) % p) = 1 := by
            have hΓj_nn' : (0 : ℤ) ≤ ((Γ % p ^ j : ℕ) : ℤ) := Nat.cast_nonneg _
            have hpref_j' := hpref_j j' hj_eq
            rw [huj'_eq, hcin_m1] at hpref_j'
            have hpow_j : p ^ j = p * p ^ j' := by rw [hj_eq, pow_succ']
            set Uj := U % p ^ j
            set Uj_rem := Uj % p ^ j'
            have hUj_lt : Uj < p ^ j := Nat.mod_lt U (pow_pos (by omega) j)
            have hUj_rem_lt : Uj_rem < p ^ j' := Nat.mod_lt Uj (pow_pos (by omega) j')
            have huj'_div : p - 2 = Uj / p ^ j' := by
              have h1 : U / p ^ j' = Uj / p ^ j' + p * (U / p ^ j) := by
                have hdiv := (Nat.mod_add_div U (p ^ j)).symm
                have hpow_j' : p ^ j = p ^ j' * p := by rw [hpow_j, mul_comm]
                conv_lhs => rw [hdiv, hpow_j', mul_assoc, Nat.add_mul_div_left _ _ (pow_pos (by omega) j')]
                simp [Uj, ← hpow_j']
              rw [← huj'_eq, h1, Nat.add_mul_mod_self_left]
              apply Nat.mod_eq_of_lt
              rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) j'), ← hpow_j]; exact hUj_lt
            have hUj_split : Uj = Uj_rem + (p - 2) * p ^ j' := by
              have := (Nat.mod_add_div Uj (p ^ j')).symm
              rw [← huj'_div] at this; simpa [Uj_rem, mul_comm] using this
            have hineq : ((p : ℤ) - 2) * (Uj_rem : ℤ) + (u0 : ℤ) ≤ ((p : ℤ) - 4) * (p : ℤ) ^ j' := by
              have hUz : (Uj : ℤ) = (Uj_rem : ℤ) + ((p : ℤ) - 2) * (p : ℤ) ^ j' := by
                have h1 : (Uj : ℤ) = (Uj_rem : ℤ) + ((p - 2 : ℕ) : ℤ) * (p : ℤ) ^ j' := by
                  exact_mod_cast hUj_split
                rwa [hp2z] at h1
              have hpowz : (p : ℤ) ^ j = (p : ℤ) * (p : ℤ) ^ j' := by exact_mod_cast hpow_j
              rw [hp2z, hUz, hpowz] at hpref_j'
              linarith
            by_cases hj'0 : j' = 0
            · simp only [hj'0, ↓reduceIte]
              have h0 : Uj_rem = 0 := by
                rw [hj'0] at hUj_rem_lt; simp at hUj_rem_lt; omega
              rw [h0, hj'0] at hineq; simp at hineq
              rcases hu0 with h | h
              · exact Or.inr h
              · rw [h] at hineq; zify [(by omega : 2 ≤ p)] at hineq; omega
            · simp only [hj'0, ↓reduceIte]
              set up' := (U / p ^ (j' - 1)) % p
              have hup'_edge : up' = 0 ∨ up' = 1 ∨ up' = p - 2 ∨ up' = p - 1 := by
                have := hedge (j' - 1) (by omega)
                simpa only [Finset.mem_insert, Finset.mem_singleton] using this
              have hUj_rem_lo : up' * p ^ (j' - 1) ≤ Uj_rem := by
                have hpow_j' : p ^ j' = p * p ^ (j' - 1) := by
                  conv_lhs => rw [show j' = (j' - 1) + 1 by omega, pow_succ']
                have hup'_eq : up' = Uj_rem / p ^ (j' - 1) := by
                  have hrem_eq : Uj_rem = U % p ^ j' :=
                    Nat.mod_mod_of_dvd U (pow_dvd_pow p (by omega))
                  have h1 : U / p ^ (j' - 1) = Uj_rem / p ^ (j' - 1) + p * (U / p ^ j') := by
                    have hdiv := (Nat.mod_add_div U (p ^ j')).symm
                    have hpow_j'' : p ^ j' = p ^ (j' - 1) * p := by rw [hpow_j', mul_comm]
                    conv_lhs => rw [hdiv, hpow_j'', mul_assoc, Nat.add_mul_div_left _ _ (pow_pos (by omega) (j' - 1))]
                    simp [hrem_eq, ← hpow_j'']
                  rw [show up' = (U / p ^ (j' - 1)) % p from rfl, h1, Nat.add_mul_mod_self_left]
                  apply Nat.mod_eq_of_lt
                  rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) (j' - 1)), ← hpow_j']
                  exact hUj_rem_lt
                rw [hup'_eq, mul_comm]
                exact Nat.mul_div_le Uj_rem (p ^ (j' - 1))
              have hpow_j'z : (p : ℤ) ^ j' = (p : ℤ) * (p : ℤ) ^ (j' - 1) := by
                conv_lhs => rw [show j' = (j' - 1) + 1 by omega, pow_succ']
              have hpj'1 : (1 : ℤ) ≤ (p : ℤ) ^ (j' - 1) := by
                exact_mod_cast Nat.one_le_pow (j' - 1) p (by omega)
              rcases hup'_edge with h0 | h1 | hp2 | hp1
              · exact Or.inl h0
              · exact Or.inr h1
              · exfalso
                rw [hp2] at hUj_rem_lo
                have hloz : ((p : ℤ) - 2) * (p : ℤ) ^ (j' - 1) ≤ (Uj_rem : ℤ) := by
                  have h1' : ((p - 2 : ℕ) : ℤ) * (p : ℤ) ^ (j' - 1) ≤ (Uj_rem : ℤ) := by
                    exact_mod_cast hUj_rem_lo
                  rwa [hp2z] at h1'
                have hm : ((p : ℤ) - 2) * (((p : ℤ) - 2) * (p : ℤ) ^ (j' - 1)) ≤ ((p : ℤ) - 2) * (Uj_rem : ℤ) :=
                  mul_le_mul_of_nonneg_left hloz (by omega)
                rw [hpow_j'z] at hineq
                linarith
              · exfalso
                rw [hp1] at hUj_rem_lo
                have hp1z : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by zify [(by omega : 1 ≤ p)]
                have hloz : ((p : ℤ) - 1) * (p : ℤ) ^ (j' - 1) ≤ (Uj_rem : ℤ) := by
                  have h1' : ((p - 1 : ℕ) : ℤ) * (p : ℤ) ^ (j' - 1) ≤ (Uj_rem : ℤ) := by
                    exact_mod_cast hUj_rem_lo
                  rwa [hp1z] at h1'
                have hm : ((p : ℤ) - 2) * (((p : ℤ) - 1) * (p : ℤ) ^ (j' - 1)) ≤ ((p : ℤ) - 2) * (Uj_rem : ℤ) :=
                  mul_le_mul_of_nonneg_left hloz (by omega)
                have hpos : 0 ≤ ((p : ℤ) + 2) * (p : ℤ) ^ (j' - 1) := mul_nonneg (by omega) (by positivity)
                rw [hpow_j'z] at hineq
                linarith
          have hγj'_lt : (((Γ / p ^ j') % p : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast Nat.mod_lt _ (by omega)
          have hγj'_nn : 0 ≤ (((Γ / p ^ j') % p : ℕ) : ℤ) := Nat.cast_nonneg _
          rw [huj'_eq, hp2z] at hγj'_eq
          rcases hprev'_01 with h0 | h1
          · rw [h0, Nat.cast_zero] at hγj'_eq
            by_contra hne
            rcases hcin'_v with hc | hc | hc <;> rcases hcout'_v with hc' | hc' | hc' <;>
              (rw [hc, hc'] at hγj'_eq; first | exact hne hc' | linarith)
          · rw [h1, Nat.cast_one] at hγj'_eq
            by_contra hne
            rcases hcin'_v with hc | hc | hc <;> rcases hcout'_v with hc' | hc' | hc' <;>
              (rw [hc, hc'] at hγj'_eq; first | exact hne hc' | linarith)
        have hγj'_lt : (((Γ / p ^ j') % p : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast Nat.mod_lt _ (by omega)
        have hγj'_nn : 0 ≤ (((Γ / p ^ j') % p : ℕ) : ℤ) := Nat.cast_nonneg _
        rw [huj'_eq, hp2z, hcout'_eq] at hγj'_eq
        set prev' := if j' = 0 then u0 else (U / p ^ (j' - 1)) % p
        have hprev'_le1 : prev' = 0 ∨ prev' = 1 := by
          have h1 : (prev' : ℤ) ≤ 1 := by
            rcases hcin'_v with hc | hc | hc <;> (rw [hc] at hγj'_eq; linarith)
          omega
        rcases hprev'_le1 with hp0 | hp1
        · rw [hp0, Nat.cast_zero] at hγj'_eq
          refine ⟨j', by omega, ?_, ?_⟩ <;> (rcases hcin'_v with hc | hc | hc <;> omega)
        · rw [hp1, Nat.cast_one] at hγj'_eq
          have hcin'_ne1 : cin' ≠ 1 := by
            intro hcin'1
            by_cases hj'0 : j' = 0
            · have := hcin'0 hj'0; omega
            · have hnotP := hj_min (j' - 1) (by omega)
              have huj'' : (U / p ^ (j' - 1)) % p = 1 := by simpa [prev', hj'0] using hp1
              have hprev''_01 : (if j' - 1 = 0 then u0 else (U / p ^ (j' - 2)) % p) = 0 ∨
                  (if j' - 1 = 0 then u0 else (U / p ^ (j' - 2)) % p) = 1 := by
                have : ¬ ((if j' - 1 = 0 then u0 else (U / p ^ (j' - 2)) % p) = p - 2 ∨
                    (if j' - 1 = 0 then u0 else (U / p ^ (j' - 2)) % p) = p - 1) :=
                  fun h => hnotP ⟨by omega, huj'', h⟩
                by_cases hj'1 : j' - 1 = 0
                · simp only [hj'1, ↓reduceIte] at this ⊢
                  rcases hu0 with h | h
                  · exact Or.inr h
                  · exfalso; exact this (Or.inl h)
                · simp only [hj'1, ↓reduceIte] at this ⊢
                  have hmem := hedge (j' - 2) (by omega)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  omega
              have hVj'_nn : (0 : ℤ) ≤ (2 - (p : ℤ)) * ((U % p ^ j' : ℕ) : ℤ) - (u0 : ℤ) +
                  (((U / p ^ (j' - 1)) % p : ℕ) : ℤ) * (p : ℤ) ^ j' := by
                have hpow_j' : p ^ j' = p * p ^ (j' - 1) := by
                  conv_lhs => rw [show j' = (j' - 1) + 1 by omega, pow_succ']
                set Uj' := U % p ^ j'
                set Uj'_rem := Uj' % p ^ (j' - 1)
                have hUj'_lt : Uj' < p ^ j' := Nat.mod_lt U (pow_pos (by omega) j')
                have hUj'_rem_lt : Uj'_rem < p ^ (j' - 1) := Nat.mod_lt Uj' (pow_pos (by omega) (j' - 1))
                have huj''_div : 1 = Uj' / p ^ (j' - 1) := by
                  have h1 : U / p ^ (j' - 1) = Uj' / p ^ (j' - 1) + p * (U / p ^ j') := by
                    have hdiv := (Nat.mod_add_div U (p ^ j')).symm
                    have hpow_j'' : p ^ j' = p ^ (j' - 1) * p := by rw [hpow_j', mul_comm]
                    conv_lhs => rw [hdiv, hpow_j'', mul_assoc, Nat.add_mul_div_left _ _ (pow_pos (by omega) (j' - 1))]
                    simp [Uj', ← hpow_j'']
                  calc 1 = (U / p ^ (j' - 1)) % p := huj''.symm
                    _ = (Uj' / p ^ (j' - 1)) % p := by rw [h1, Nat.add_mul_mod_self_left]
                    _ = Uj' / p ^ (j' - 1) := Nat.mod_eq_of_lt (by
                        rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) (j' - 1)), ← hpow_j']; exact hUj'_lt)
                have hUj'_split : Uj' = Uj'_rem + 1 * p ^ (j' - 1) := by
                  have := (Nat.mod_add_div Uj' (p ^ (j' - 1))).symm
                  rw [← huj''_div] at this; simpa [Uj'_rem, mul_comm] using this
                have hform : (2 - (p : ℤ)) * (Uj' : ℤ) - (u0 : ℤ) + (1 : ℤ) * (p : ℤ) ^ j' =
                    2 * (p : ℤ) ^ (j' - 1) - (u0 : ℤ) - ((p : ℤ) - 2) * (Uj'_rem : ℤ) := by
                  have h1 : (Uj' : ℤ) = (Uj'_rem : ℤ) + (p : ℤ) ^ (j' - 1) := by
                    have : Uj' = Uj'_rem + p ^ (j' - 1) := by simpa using hUj'_split
                    exact_mod_cast this
                  have h2 : (p : ℤ) ^ j' = (p : ℤ) * (p : ℤ) ^ (j' - 1) := by exact_mod_cast hpow_j'
                  rw [h1, h2]; ring
                rw [huj'', Nat.cast_one, hform]
                by_cases hj'1 : j' - 1 = 0
                · simp only [hj'1, ↓reduceIte] at hprev''_01
                  have h0 : Uj'_rem = 0 := by rw [hj'1] at hUj'_rem_lt; simp at hUj'_rem_lt; omega
                  rw [hj'1, h0]; simp
                  rcases hprev''_01 with h | h <;> (rw [h]; omega)
                · simp only [hj'1, ↓reduceIte] at hprev''_01
                  have hpow_j'' : p ^ (j' - 1) = p * p ^ (j' - 2) := by
                    conv_lhs => rw [show j' - 1 = (j' - 2) + 1 by omega, pow_succ']
                  have hUj'_rem_hi : Uj'_rem < 2 * p ^ (j' - 2) := by
                    set up'' := (U / p ^ (j' - 2)) % p
                    have hup''_eq : up'' = Uj'_rem / p ^ (j' - 2) := by
                      have hrem_eq : Uj'_rem = U % p ^ (j' - 1) :=
                        Nat.mod_mod_of_dvd U (pow_dvd_pow p (by omega))
                      have h1 : U / p ^ (j' - 2) = Uj'_rem / p ^ (j' - 2) + p * (U / p ^ (j' - 1)) := by
                        have hdiv := (Nat.mod_add_div U (p ^ (j' - 1))).symm
                        have hpow_j''' : p ^ (j' - 1) = p ^ (j' - 2) * p := by rw [hpow_j'', mul_comm]
                        conv_lhs => rw [hdiv, hpow_j''', mul_assoc, Nat.add_mul_div_left _ _ (pow_pos (by omega) (j' - 2))]
                        simp [hrem_eq, ← hpow_j''']
                      rw [show up'' = (U / p ^ (j' - 2)) % p from rfl, h1, Nat.add_mul_mod_self_left]
                      apply Nat.mod_eq_of_lt
                      rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) (j' - 2)), ← hpow_j'']
                      exact hUj'_rem_lt
                    have hdiv := (Nat.mod_add_div Uj'_rem (p ^ (j' - 2))).symm
                    have hrem_lt : Uj'_rem % p ^ (j' - 2) < p ^ (j' - 2) := Nat.mod_lt _ (pow_pos (by omega) (j' - 2))
                    rw [← hup''_eq] at hdiv
                    rcases hprev''_01 with h | h <;> (change up'' = _ at h; rw [h] at hdiv; omega)
                  have hpowz : (p : ℤ) ^ (j' - 1) = (p : ℤ) * (p : ℤ) ^ (j' - 2) := by exact_mod_cast hpow_j''
                  have h1 : (1 : ℤ) ≤ (p : ℤ) ^ (j' - 2) := by exact_mod_cast Nat.one_le_pow (j' - 2) p (by omega)
                  have hle : (Uj'_rem : ℤ) ≤ 2 * (p : ℤ) ^ (j' - 2) - 1 := by
                    have : (Uj'_rem : ℤ) < 2 * (p : ℤ) ^ (j' - 2) := by exact_mod_cast hUj'_rem_hi
                    omega
                  have hm : ((p : ℤ) - 2) * (Uj'_rem : ℤ) ≤ ((p : ℤ) - 2) * (2 * (p : ℤ) ^ (j' - 2) - 1) :=
                    mul_le_mul_of_nonneg_left hle (by omega)
                  rw [hpowz]; linarith
              have hpref_j' := hpref_j'_eq (j' - 1) (by omega)
              rw [hcin'1, one_mul] at hpref_j'
              have hΓ_lt_j' : ((Γ % p ^ j' : ℕ) : ℤ) < (p : ℤ) ^ j' := by
                exact_mod_cast Nat.mod_lt Γ (pow_pos (by omega) j')
              linarith
          refine ⟨j', by omega, ?_, ?_⟩ <;> (rcases hcin'_v with hc | hc | hc <;> omega)
  · rw [huj_eq, hprev_p1] at hγj_eq
    have hp1z : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by zify [(by omega : 1 ≤ p)]
    rw [hp1z, Nat.cast_one] at hγj_eq
    have hcout1 : cout = 1 := by
      by_contra hne
      rcases hcin_v with h | h | h <;> rcases hcout_v with h' | h' | h' <;>
        (rw [h, h'] at hγj_eq; first | exact hne h' | linarith)
    rw [hcout1] at hγj_eq
    refine ⟨j, hj_lt, ?_, ?_⟩ <;> (rcases hcin_v with h | h | h <;> (rw [h] at hγj_eq; omega))

/-! ## Beierle–Beyne Lemma 4.5 (`bb_remaining_s0`, `bb_remaining_spos`) -/

/-- Beierle–Beyne Lemma 4.5 for `s = 0` (`U = 0`, `t ∈ {1, p - 1}`). -/
lemma bb_remaining_s0 {p r t : ℕ} (hp : 7 ≤ p) (hodd : Odd p)
    (ht : t = 1 ∨ t = p - 1) :
    ViolatesStickelberger p (2 * (r + 0 + 2)) (bbD p r 0 t 0) := by
  set m := r + 0 + 2
  set d := bbD p r 0 t 0
  set half := (p - 1) / 2
  have h2half : 2 * half = p - 1 := by rcases hodd with ⟨k, hk⟩; omega
  have hpr : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
  have hpr1 : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p (by omega)
  have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
  have hp2m : 1 ≤ p ^ (2 * m) := Nat.one_le_pow (2 * m) p (by omega)
  have hd_bounds := bbD_pos_and_le (p := p) (r := r) (s := 0) (t := t) (U := 0) (by omega)
    (by rcases ht with rfl | rfl <;> omega) (by rcases ht with rfl | rfl <;> omega) (by simp)
  rcases ht with rfl | rfl
  · set h := p ^ (r + 1) - 1 - half
    set e := (h + 1) + p ^ m * (p - 1 + h)
    have hh_ge : half + 1 ≤ p ^ (r + 1) := by
      have : p ≤ p ^ (r + 1) := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ r + 1)
      omega
    have he_lo_lt : h + 1 < p ^ m := by
      have : p ^ (r + 1) < p ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have he_hi_lt : p - 1 + h < p ^ m := by
      have h1 : p ^ m = p * p ^ (r + 1) := by simp only [m]; rw [add_zero, pow_succ']
      have h2 : 2 * p ^ (r + 1) ≤ p * p ^ (r + 1) := Nat.mul_le_mul_right _ (by omega)
      have h3 : p ≤ p ^ (r + 1) := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ r + 1)
      omega
    have he_pos : 1 ≤ e := by omega
    have he_le : e ≤ p ^ (2 * m) - 1 := by
      have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
      rw [h2m]; exact add_mul_le_mul_pred he_lo_lt he_hi_lt
    have hdig_e : digitSum p e = (r + 1) * (p - 1) + 1 := by
      have hh1_eq : h + 1 = (half + 1) + p * (p ^ r - 1) := by
        simp only [h]
        have h2hz : 2 * (half : ℤ) = (p : ℤ) - 1 := by
          zify [(by omega : 1 ≤ p)] at h2half ⊢; exact_mod_cast h2half
        zify [hpr, hpr1, (by omega : half ≤ p ^ (r + 1) - 1)]; rw [pow_succ']; push_cast; linarith
      have hph_eq : p - 1 + h = (half - 1) + p ^ (r + 1) := by
        simp only [h]
        have h2hz : 2 * (half : ℤ) = (p : ℤ) - 1 := by
          zify [(by omega : 1 ≤ p)] at h2half ⊢; exact_mod_cast h2half
        zify [hpr1, (by omega : half ≤ p ^ (r + 1) - 1), (by omega : 1 ≤ p), (by omega : 1 ≤ half)]; linarith
      have hdig_h1 : digitSum p (h + 1) = r * (p - 1) + half + 1 := by
        rw [hh1_eq, digitSum_add_mul (by omega) (by omega), digitSum_pow_pred (by omega) r]; ring
      have hdig_ph : digitSum p (p - 1 + h) = half := by
        rw [hph_eq, show (half - 1) + p ^ (r + 1) = (half - 1) + p ^ (r + 1) * 1 by ring,
            digitSum_add_mul_pow (by omega) (r + 1) (half - 1) 1
              (lt_of_lt_of_le (by omega : half - 1 < p) (by simpa using Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ r + 1))),
            digitSum_lt (by omega) (by omega), digitSum_one (by omega)]
        omega
      rw [show e = (h + 1) + p ^ m * (p - 1 + h) from rfl,
          digitSum_add_mul_pow (by omega) m (h + 1) (p - 1 + h) he_lo_lt, hdig_h1, hdig_ph]
      have : (r + 1) * (p - 1) = r * (p - 1) + (p - 1) := by ring
      omega
    set R_lo := (p ^ r - 1) + p ^ r * (3 + p * (p - 2))
    set R_hi := (p ^ r - 1) + p ^ r * ((p - 1) + p * (p - 1))
    set R_val := R_lo + p ^ m * R_hi
    have hR_lo_lt : R_lo < p ^ m := by
      have hm_eq : p ^ m = p ^ r * (p * p) := by simp only [m]; rw [add_zero, ← sq, ← pow_add]
      rw [hm_eq]; exact add_mul_lt_mul (Nat.sub_lt hpr Nat.one_pos) (add_mul_lt_mul (by omega) (by omega))
    have hR_hi_lt : R_hi < p ^ m := by
      have hm_eq : p ^ m = p ^ r * (p * p) := by simp only [m]; rw [add_zero, ← sq, ← pow_add]
      rw [hm_eq]; exact add_mul_lt_mul (Nat.sub_lt hpr Nat.one_pos) (add_mul_lt_mul (by omega) (by omega))
    have hR_pos : 1 ≤ R_val := by
      have : 1 ≤ p ^ r * (3 + p * (p - 2)) := Nat.mul_pos (by omega) (by omega)
      omega
    have hR_le : R_val ≤ p ^ (2 * m) - 1 := by
      have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
      rw [h2m]; exact add_mul_le_mul_pred hR_lo_lt hR_hi_lt
    have hmod : (e : ℤ) * (d : ℤ) ≡ (R_val : ℤ) [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
      have hbase := bbD_mul_shift_congr (p := p) (r := r) (s := 0) (t := 1) (U := 0)
        (t' := 2) (u0 := 1) (us := 1) (Γ := 0) (δ := 0) (h := (h : ℤ))
        (by omega) (Or.inl ⟨rfl, rfl, rfl⟩) (by simp) (by simp)
      have hez : (e : ℤ) = (((p : ℤ) - 1 + (h : ℤ)) * (p : ℤ) ^ m + ((h : ℤ) + 1)) := by
        simp only [e]; zify [(by omega : 1 ≤ p)]; ring
      rw [hez]
      refine hbase.trans ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨1 - 2 * (p : ℤ) ^ r, ?_⟩
      have hqm1 : ((p ^ (2 * m) - 1 : ℕ) : ℤ) = (p : ℤ) ^ (2 * m) - 1 := by zify [hp2m]
      have h2hz : (2 * half : ℤ) = (p : ℤ) - 1 := by zify [(by omega : 1 ≤ p)] at h2half ⊢; exact_mod_cast h2half
      have hhz : (h : ℤ) = (p : ℤ) ^ (r + 1) - 1 - (half : ℤ) := by
        simp only [h]; zify [hpr1, (by omega : half ≤ p ^ (r + 1) - 1)]
      have hpow1 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ m * (p : ℤ) ^ m := by rw [two_mul, pow_add]
      have hpow2 : (p : ℤ) ^ m = (p : ℤ) ^ (r + 1) * (p : ℤ) := by simp only [m]; rw [add_zero, pow_succ]
      have hpow3 : (p : ℤ) ^ (r + 1) = (p : ℤ) ^ r * (p : ℤ) := by rw [pow_succ]
      rw [hqm1, hhz]
      simp only [R_val, R_lo, R_hi, m, add_zero]
      zify [hpr, (by omega : 1 ≤ p), (by omega : 2 ≤ p)]
      rw [hpow1, hpow2, hpow3]
      linear_combination ((p : ℤ) ^ r * (p : ℤ) * (p : ℤ) + 1) * ((p : ℤ) ^ r * (p : ℤ)) * h2hz
    have hstar : starOp p (2 * m) e d = R_val :=
      starOp_eq_of_int_modEq (by omega) (by omega) he_pos hd_bounds.1 hR_pos hR_le hmod
    have hdig_lo : digitSum p R_lo = r * (p - 1) + 3 + (p - 2) := by
      simp only [R_lo]
      rw [digitSum_add_mul_pow (by omega) r _ _ (by omega), digitSum_pow_pred (by omega) r,
          digitSum_add_mul (by omega) (by omega), digitSum_lt (by omega) (by omega)]
      ring
    have hdig_hi : digitSum p R_hi = r * (p - 1) + (p - 1) + (p - 1) := by
      simp only [R_hi]
      rw [digitSum_add_mul_pow (by omega) r _ _ (by omega), digitSum_pow_pred (by omega) r,
          digitSum_add_mul (by omega) (by omega), digitSum_lt (by omega) (by omega)]
      ring
    have hdig_R : digitSum p R_val = m * (p - 1) + (r + 1) * (p - 1) + 2 := by
      rw [show R_val = R_lo + p ^ m * R_hi from rfl,
          digitSum_add_mul_pow (by omega) m R_lo R_hi hR_lo_lt, hdig_lo, hdig_hi]
      have h1 : m * (p - 1) = r * (p - 1) + 2 * (p - 1) := by simp only [m]; ring
      have h2 : (r + 1) * (p - 1) = r * (p - 1) + (p - 1) := by ring
      omega
    refine ⟨e, he_pos, he_le, ?_⟩
    rw [hstar, hdig_R, hdig_e]
    have : 2 * m * (p - 1) = 2 * (m * (p - 1)) := by ring
    omega
  · set h := p ^ (r + 1) - (p - 1)
    set e := (h + 1) + p ^ m * (p - 1 + h)
    have hh_ge : p - 1 ≤ p ^ (r + 1) := by
      have : p ≤ p ^ (r + 1) := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ r + 1)
      omega
    have he_lo_lt : h + 1 < p ^ m := by
      have : p ^ (r + 1) < p ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have he_hi_lt : p - 1 + h < p ^ m := by
      have : p - 1 + h = p ^ (r + 1) := by omega
      rw [this]; exact Nat.pow_lt_pow_right (by omega) (by omega)
    have he_pos : 1 ≤ e := by omega
    have he_le : e ≤ p ^ (2 * m) - 1 := by
      have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
      rw [h2m]; exact add_mul_le_mul_pred he_lo_lt he_hi_lt
    have hdig_e : digitSum p e = r * (p - 1) + 3 := by
      have hh1_eq : h + 1 = 2 + p * (p ^ r - 1) := by
        simp only [h]; zify [hpr, hh_ge, (by omega : 1 ≤ p)]; rw [pow_succ']; push_cast; ring
      have hph_eq : p - 1 + h = p ^ (r + 1) := by omega
      rw [show e = (h + 1) + p ^ m * (p - 1 + h) from rfl,
          digitSum_add_mul_pow (by omega) m (h + 1) (p - 1 + h) he_lo_lt,
          hh1_eq, digitSum_add_mul (by omega) (by omega), digitSum_pow_pred (by omega) r,
          hph_eq, digitSum_pow (by omega)]
      ring
    rcases r with _ | r'
    · set R_lo := (p - 1) + p * 4
      set R_hi := 2 + p * (p - 1)
      set R_val := R_lo + p ^ m * R_hi
      have hR_lo_lt : R_lo < p ^ m := by
        simp only [R_lo, m, add_zero]; rw [pow_two]; exact add_mul_lt_mul (by omega) (by omega)
      have hR_hi_lt : R_hi < p ^ m := by
        simp only [R_hi, m, add_zero]; rw [pow_two]; exact add_mul_lt_mul (by omega) (by omega)
      have hR_pos : 1 ≤ R_val := by omega
      have hR_le : R_val ≤ p ^ (2 * m) - 1 := by
        have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
        rw [h2m]; exact add_mul_le_mul_pred hR_lo_lt hR_hi_lt
      have hmod : (e : ℤ) * (d : ℤ) ≡ (R_val : ℤ) [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
        have hbase := bbD_mul_shift_congr (p := p) (r := 0) (s := 0) (t := p - 1) (U := 0)
          (t' := p - 2) (u0 := p - 2) (us := p - 2) (Γ := 0) (δ := 0) (h := (h : ℤ))
          (by omega) (Or.inr ⟨rfl, rfl, rfl⟩) (by simp) (by simp)
        have hez : (e : ℤ) = (((p : ℤ) - 1 + (h : ℤ)) * (p : ℤ) ^ m + ((h : ℤ) + 1)) := by
          simp only [e]; zify [(by omega : 1 ≤ p)]; ring
        rw [hez]; refine hbase.trans ?_; rw [Int.modEq_iff_dvd]
        refine ⟨-1, ?_⟩
        have hqm1 : ((p ^ (2 * m) - 1 : ℕ) : ℤ) = (p : ℤ) ^ (2 * m) - 1 := by zify [hp2m]
        have hhz : (h : ℤ) = 1 := by
          simp only [h]; zify [(by omega : 1 ≤ p), (by omega : p - 1 ≤ p ^ (0 + 1))]; ring
        rw [hqm1, hhz]
        simp only [R_val, R_lo, R_hi, m]
        zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p)]; ring
      have hstar : starOp p (2 * m) e d = R_val :=
        starOp_eq_of_int_modEq (by omega) (by omega) he_pos hd_bounds.1 hR_pos hR_le hmod
      have hdig_R : digitSum p R_val = 2 * (p - 1) + 6 := by
        rw [show R_val = R_lo + p ^ m * R_hi from rfl,
            digitSum_add_mul_pow (by omega) m R_lo R_hi hR_lo_lt]
        simp only [R_lo, R_hi]
        rw [digitSum_add_mul (by omega) (by omega), digitSum_lt (by omega) (by omega),
            digitSum_add_mul (by omega) (by omega), digitSum_lt (by omega) (by omega)]
        omega
      refine ⟨e, he_pos, he_le, ?_⟩
      rw [hstar, hdig_R, hdig_e]; simp only [m]; omega
    · have hpr' : 1 ≤ p ^ r' := Nat.one_le_pow r' p (by omega)
      set R_lo := (p ^ (r' + 1) - 1) + p ^ (r' + 1) * ((p - 1) + p * 4)
      set R_hi := (p ^ (r' + 1) - 2) + p ^ (r' + 1) * (3 + p * (p - 1))
      set R_val := R_lo + p ^ m * R_hi
      have hR_lo_lt : R_lo < p ^ m := by
        have hm_eq : p ^ m = p ^ (r' + 1) * (p * p) := by simp only [m]; rw [add_zero, ← sq, ← pow_add]
        rw [hm_eq]; exact add_mul_lt_mul (Nat.sub_lt hpr Nat.one_pos) (add_mul_lt_mul (by omega) (by omega))
      have hR_hi_lt : R_hi < p ^ m := by
        have hm_eq : p ^ m = p ^ (r' + 1) * (p * p) := by simp only [m]; rw [add_zero, ← sq, ← pow_add]
        have hsub2_lt : p ^ (r' + 1) - 2 < p ^ (r' + 1) :=
          Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (by omega : 1 ≤ 2) _) (Nat.sub_lt hpr Nat.one_pos)
        rw [hm_eq]; exact add_mul_lt_mul hsub2_lt (add_mul_lt_mul (by omega) (by omega))
      have hR_pos : 1 ≤ R_val := by
        have : 1 ≤ p ^ (r' + 1) * ((p - 1) + p * 4) := Nat.mul_pos (by omega) (by omega)
        omega
      have hR_le : R_val ≤ p ^ (2 * m) - 1 := by
        have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
        rw [h2m]; exact add_mul_le_mul_pred hR_lo_lt hR_hi_lt
      have hmod : (e : ℤ) * (d : ℤ) ≡ (R_val : ℤ) [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
        have hbase := bbD_mul_shift_congr (p := p) (r := r' + 1) (s := 0) (t := p - 1) (U := 0)
          (t' := p - 2) (u0 := p - 2) (us := p - 2) (Γ := 0) (δ := 0) (h := (h : ℤ))
          (by omega) (Or.inr ⟨rfl, rfl, rfl⟩) (by simp) (by simp)
        have hez : (e : ℤ) = (((p : ℤ) - 1 + (h : ℤ)) * (p : ℤ) ^ m + ((h : ℤ) + 1)) := by
          simp only [e]; zify [(by omega : 1 ≤ p)]; ring
        rw [hez]; refine hbase.trans ?_; rw [Int.modEq_iff_dvd]
        refine ⟨1 - 2 * (p : ℤ) ^ (r' + 1), ?_⟩
        have hqm1 : ((p ^ (2 * m) - 1 : ℕ) : ℤ) = (p : ℤ) ^ (2 * m) - 1 := by zify [hp2m]
        have hhz : (h : ℤ) = (p : ℤ) ^ (r' + 2) - ((p : ℤ) - 1) := by
          simp only [h]; zify [hh_ge, (by omega : 1 ≤ p)]
        have hpow1 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ m * (p : ℤ) ^ m := by rw [two_mul, pow_add]
        have hpow2 : (p : ℤ) ^ m = (p : ℤ) ^ (r' + 2) * (p : ℤ) := by simp only [m]; rw [add_zero, pow_succ]
        have hpow3 : (p : ℤ) ^ (r' + 2) = (p : ℤ) ^ (r' + 1) * (p : ℤ) := by rw [pow_succ]
        have hpr1_2 : 2 ≤ p ^ (r' + 1) := by
          calc 2 ≤ p := by omega
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (r' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [hqm1, hhz]
        simp only [R_val, R_lo, R_hi, m, add_zero]
        zify [hpr1_2, (by omega : 1 ≤ p ^ (r' + 1)), (by omega : 1 ≤ p), (by omega : 2 ≤ p)]
        rw [hpow1, hpow2, hpow3]; ring
      have hstar : starOp p (2 * m) e d = R_val :=
        starOp_eq_of_int_modEq (by omega) (by omega) he_pos hd_bounds.1 hR_pos hR_le hmod
      have hdig_lo : digitSum p R_lo = (r' + 1) * (p - 1) + (p - 1) + 4 := by
        simp only [R_lo]
        rw [digitSum_add_mul_pow (by omega) (r' + 1) _ _ (Nat.sub_lt hpr Nat.one_pos), digitSum_pow_pred (by omega),
            digitSum_add_mul (by omega) (by omega), digitSum_lt (by omega) (by omega)]
        ring
      have hdig_hi : digitSum p R_hi = (r' + 1) * (p - 1) - 1 + 3 + (p - 1) := by
        have hsub2 : p ^ (r' + 1) - 2 = (p - 2) + p * (p ^ r' - 1) := by
          have hpr1_2 : 2 ≤ p ^ (r' + 1) := by
            calc 2 ≤ p := by omega
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ (r' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          zify [hpr1_2, hpr', (by omega : 2 ≤ p)]; rw [pow_succ']; push_cast; ring
        have hdig_sub2 : digitSum p (p ^ (r' + 1) - 2) = (r' + 1) * (p - 1) - 1 := by
          rw [hsub2, digitSum_add_mul (by omega) (by omega), digitSum_pow_pred (by omega) r']
          have : (r' + 1) * (p - 1) = r' * (p - 1) + (p - 1) := by ring
          omega
        have hsub2_lt : p ^ (r' + 1) - 2 < p ^ (r' + 1) :=
          Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (by omega : 1 ≤ 2) _) (Nat.sub_lt hpr Nat.one_pos)
        simp only [R_hi]
        rw [digitSum_add_mul_pow (by omega) (r' + 1) _ _ hsub2_lt, hdig_sub2,
            digitSum_add_mul (by omega) (by omega), digitSum_lt (by omega) (by omega)]
        ring
      have hdig_R : digitSum p R_val = m * (p - 1) + (r' + 1) * (p - 1) + 6 := by
        rw [show R_val = R_lo + p ^ m * R_hi from rfl,
            digitSum_add_mul_pow (by omega) m R_lo R_hi hR_lo_lt, hdig_lo, hdig_hi]
        have h1 : 1 ≤ (r' + 1) * (p - 1) := Nat.mul_pos (by omega) (by omega)
        have h2 : m = r' + 3 := rfl
        rw [h2]; zify [h1, (by omega : 1 ≤ p)]; ring
      refine ⟨e, he_pos, he_le, ?_⟩
      rw [hstar, hdig_R, hdig_e]
      have : 2 * m * (p - 1) = 2 * (m * (p - 1)) := by ring
      omega

/-- Beierle–Beyne Lemma 4.5 for `s ≥ 1` (`t ∈ {1, p - 1}` and all digits of `U` in `{0, 1, p - 2, p - 1}`). -/
set_option maxHeartbeats 800000 in
lemma bb_remaining_spos {p r s t U : ℕ} (hp : 7 ≤ p) (hodd : Odd p)
    (hs : 1 ≤ s) (ht : t = 1 ∨ t = p - 1) (hU : U < p ^ s)
    (hedge : ∀ i < s, (U / p ^ i) % p ∈ ({0, 1, p - 2, p - 1} : Finset ℕ)) :
    ViolatesStickelberger p (2 * (r + s + 2)) (bbD p r s t U) := by
  set m := r + s + 2
  set d := bbD p r s t U
  set half := (p - 1) / 2
  have h2half : 2 * half = p - 1 := by rcases hodd with ⟨k, hk⟩; omega
  have hpr : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
  have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
  have hp2m : 1 ≤ p ^ (2 * m) := Nat.one_le_pow (2 * m) p (by omega)
  set t' := if t = 1 then 2 else p - 2
  set u0 := if t = 1 then 1 else p - 2
  have ht_pair : (t = 1 ∧ t' = 2 ∧ u0 = 1) ∨ (t = p - 1 ∧ t' = p - 2 ∧ u0 = p - 2) := by
    rcases ht with rfl | htp1
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · have hne1 : t ≠ 1 := by omega
      exact Or.inr ⟨htp1, by simp [t', hne1], by simp [u0, hne1]⟩
  have ht'_lo : 2 ≤ t' := by rcases ht_pair with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega
  have ht'_hi : t' ≤ p - 2 := by rcases ht_pair with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega
  have hu0_v : u0 = 1 ∨ u0 = p - 2 := by rcases ht_pair with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> omega
  have hd_bounds := bbD_pos_and_le (p := p) (r := r) (s := s) (t := t) (U := U) (by omega)
    (by rcases ht with rfl | rfl <;> omega) (by rcases ht with rfl | rfl <;> omega) hU
  set us := (U / p ^ (s - 1)) % p
  obtain ⟨δ, Γ, hδ_v, hΓ_lt, hΓ_eq, hus_lo, hus_hi, hΓ_mid⟩ :=
    bb_technical hp hs hU hu0_v hedge
  have hus_edge : us = 0 ∨ us = 1 ∨ us = p - 2 ∨ us = p - 1 := by
    have := hedge (s - 1) (by omega)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  -- Split into us ∈ {p - 2, p - 1} vs us ∈ {0, 1}!
  by_cases hus_hi_case : us = p - 2 ∨ us = p - 1
  · -- Subcase 1 & 2: us ∈ {p - 2, p - 1}!
    clear hΓ_mid
    have hd_top_lo : 0 ≤ (p : ℤ) - (us : ℤ) + 2 - δ := by
      rcases hus_hi_case with h | h <;> rcases hδ_v with h' | h' | h' <;>
        (rw [h, h']; zify [(by omega : 2 ≤ p), (by omega : 1 ≤ p)]; linarith)
    have hd_top_hi : (p : ℤ) - (us : ℤ) + 2 - δ < (p : ℤ) := by
      rcases hus_hi_case with h | h <;> rcases hδ_v with h' | h' | h' <;>
        (rw [h, h']; zify [(by omega : 2 ≤ p), (by omega : 1 ≤ p)]; linarith)
    set d_lo := ((p : ℤ) - (us : ℤ) + 2 - δ).toNat
    set d_hi := (1 + (us : ℤ) + δ).toNat
    have hd_lo_eq : (d_lo : ℤ) = (p : ℤ) - (us : ℤ) + 2 - δ := Int.toNat_of_nonneg hd_top_lo
    have hd_hi_eq : (d_hi : ℤ) = 1 + (us : ℤ) + δ := Int.toNat_of_nonneg (by linarith)
    have hd_lo_lt : d_lo < p := by exact_mod_cast (show (d_lo : ℤ) < (p : ℤ) by linarith)
    have hd_hi_lt : d_hi < p := by exact_mod_cast (show (d_hi : ℤ) < (p : ℤ) by linarith)
    have hd_sum : d_lo + d_hi = p + 3 := by exact_mod_cast (show (d_lo : ℤ) + (d_hi : ℤ) = (p : ℤ) + 3 by linarith)
    rcases r with _ | r'
    · -- Subcase 1: r = 0, h = 1, e = 2 + p^m * p
      set e := 2 + p ^ m * p
      have he_pos : 1 ≤ e := by omega
      have he_le : e ≤ p ^ (2 * m) - 1 := by
        have hpm_gt : p < p ^ m := by
          calc p = p ^ 1 := (pow_one p).symm
            _ < p ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
        have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
        rw [h2m]; exact add_mul_le_mul_pred (by omega) hpm_gt
      have hdig_e : digitSum p e = 3 := by
        rw [show e = 2 + p ^ m * p from rfl,
            digitSum_add_mul_pow (by omega) m 2 p (by
              calc 2 < p := by omega
                _ = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) (by omega)),
            digitSum_lt (by omega) (by omega : 2 < p),
            show digitSum p p = 1 from by simpa using digitSum_pow (by omega : 2 ≤ p) 1]
      set R_lo := (t' + 1) + p * (Γ + p ^ s * d_lo)
      set R_hi := (p - t') + p * ((p ^ s - 1 - Γ) + p ^ s * d_hi)
      set R_val := R_lo + p ^ m * R_hi
      have hR_lo_lt : R_lo < p ^ m := by
        have h1 : Γ + p ^ s * d_lo < p ^ (s + 1) := by
          rw [pow_succ', mul_comm p]; exact add_mul_lt_mul hΓ_lt hd_lo_lt
        have hm_eq : p ^ m = p * p ^ (s + 1) := by simp only [m]; rw [zero_add, ← pow_succ']
        rw [hm_eq]; exact add_mul_lt_mul (by omega) h1
      have hR_hi_lt : R_hi < p ^ m := by
        have h1 : (p ^ s - 1 - Γ) + p ^ s * d_hi < p ^ (s + 1) := by
          rw [pow_succ', mul_comm p]
          exact add_mul_lt_mul (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hps Nat.one_pos)) hd_hi_lt
        have hm_eq : p ^ m = p * p ^ (s + 1) := by simp only [m]; rw [zero_add, ← pow_succ']
        rw [hm_eq]; exact add_mul_lt_mul (by omega) h1
      have hR_pos : 1 ≤ R_val := by omega
      have hR_le : R_val ≤ p ^ (2 * m) - 1 := by
        have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
        rw [h2m]; exact add_mul_le_mul_pred hR_lo_lt hR_hi_lt
      have hmod : (e : ℤ) * (d : ℤ) ≡ (R_val : ℤ) [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
        have hbase := bbD_mul_shift_congr (p := p) (r := 0) (s := s) (t := t) (U := U)
          (t' := t') (u0 := u0) (us := us) (Γ := Γ) (δ := δ) (h := 1)
          (by omega) ht_pair hU hΓ_eq
        have hez : (e : ℤ) = (((p : ℤ) - 1 + 1) * (p : ℤ) ^ m + (1 + 1)) := by
          simp only [e]; push_cast; ring
        rw [hez]; refine hbase.trans ?_; rw [Int.modEq_iff_dvd]
        refine ⟨-1, ?_⟩
        have hqm1 : ((p ^ (2 * m) - 1 : ℕ) : ℤ) = (p : ℤ) ^ (2 * m) - 1 := by zify [hp2m]
        have hpow1 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ m * (p : ℤ) ^ m := by rw [two_mul, pow_add]
        have hpow2 : (p : ℤ) ^ m = (p : ℤ) ^ (0 + s + 1) * (p : ℤ) := pow_succ (p : ℤ) (0 + s + 1)
        have hpow3 : (p : ℤ) ^ (0 + s + 1) = (p : ℤ) * (p : ℤ) ^ s := by rw [zero_add, pow_succ']
        rw [hqm1]
        simp only [R_val, R_lo, R_hi]
        zify [hps, (by omega : t' ≤ p), (by omega : Γ ≤ p ^ s - 1)]
        rw [hd_lo_eq, hd_hi_eq, hpow1, hpow2, hpow3]; ring
      have hstar : starOp p (2 * m) e d = R_val :=
        starOp_eq_of_int_modEq (by omega) (by omega) he_pos hd_bounds.1 hR_pos hR_le hmod
      have hdig_lo : digitSum p R_lo = (t' + 1) + digitSum p Γ + d_lo := by
        simp only [R_lo]
        rw [digitSum_add_mul (by omega) (by omega), digitSum_add_mul_pow (by omega) s Γ d_lo hΓ_lt,
            digitSum_lt (by omega) hd_lo_lt]
        ring
      have hdig_hi : digitSum p R_hi = (p - t') + digitSum p (p ^ s - 1 - Γ) + d_hi := by
        simp only [R_hi]
        rw [digitSum_add_mul (by omega) (by omega),
            digitSum_add_mul_pow (by omega) s (p ^ s - 1 - Γ) d_hi (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hps Nat.one_pos)),
            digitSum_lt (by omega) hd_hi_lt]
        ring
      have hdig_R : digitSum p R_val = m * (p - 1) + 6 := by
        rw [show R_val = R_lo + p ^ m * R_hi from rfl,
            digitSum_add_mul_pow (by omega) m R_lo R_hi hR_lo_lt, hdig_lo, hdig_hi]
        have hcomp := digitSum_add_sub_pow_pred (by omega) s Γ hΓ_lt
        zify [(by omega : t' ≤ p), (by omega : 1 ≤ p)] at hcomp hd_sum ⊢
        simp only [m]; push_cast; linear_combination hcomp + hd_sum
      refine ⟨e, he_pos, he_le, ?_⟩
      rw [hstar, hdig_R, hdig_e]
      have : 2 * m * (p - 1) = 2 * (m * (p - 1)) := by ring
      omega
    · -- Subcase 2: r = r' + 1 ≥ 1, h = half * p^r - (p - 1)
      have hpr' : 1 ≤ p ^ r' := Nat.one_le_pow r' p (by omega)
      have hpow_r : p ^ (r' + 1) = p * p ^ r' := by rw [pow_succ']
      have hh_ge : p - 1 ≤ half * p ^ (r' + 1) := by
        have h1 : p ≤ p ^ (r' + 1) := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ r' + 1)
        have h2 : p ^ (r' + 1) ≤ half * p ^ (r' + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      set h := half * p ^ (r' + 1) - (p - 1)
      set e := (h + 1) + p ^ m * (p - 1 + h)
      have hph_eq : p - 1 + h = half * p ^ (r' + 1) := by omega
      have he_lo_lt : h + 1 < p ^ m := by
        have h1 : half * p ^ (r' + 1) < p ^ (r' + 2) := by
          rw [show p ^ (r' + 2) = p * p ^ (r' + 1) from pow_succ' p (r' + 1)]
          exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        have h2 : p ^ (r' + 2) ≤ p ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have he_hi_lt : p - 1 + h < p ^ m := by
        rw [hph_eq]
        have h1 : half * p ^ (r' + 1) < p ^ (r' + 2) := by
          rw [show p ^ (r' + 2) = p * p ^ (r' + 1) from pow_succ' p (r' + 1)]
          exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        have h2 : p ^ (r' + 2) ≤ p ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have he_pos : 1 ≤ e := by omega
      have he_le : e ≤ p ^ (2 * m) - 1 := by
        have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
        rw [h2m]; exact add_mul_le_mul_pred he_lo_lt he_hi_lt
      have hdig_e : digitSum p e = (r' + 1) * (p - 1) + 1 := by
        have hh1_eq : h + 1 = 2 + p * ((p ^ r' - 1) + p ^ r' * (half - 1)) := by
          simp only [h]
          have hpow_rz : (p : ℤ) ^ (r' + 1) = (p : ℤ) * (p : ℤ) ^ r' := by exact_mod_cast hpow_r
          zify [hh_ge, hpr', (by omega : 1 ≤ p), (by omega : 1 ≤ half)]
          rw [hpow_rz]; ring
        have hdig_h1 : digitSum p (h + 1) = 2 + r' * (p - 1) + (half - 1) := by
          rw [hh1_eq, digitSum_add_mul (by omega) (by omega),
              digitSum_add_mul_pow (by omega) r' _ _ (Nat.sub_lt hpr' Nat.one_pos),
              digitSum_pow_pred (by omega) r', digitSum_lt (by omega) (by omega : half - 1 < p)]
          ring
        have hdig_ph : digitSum p (p - 1 + h) = half := by
          rw [hph_eq, digitSum_mul_pow_right (by omega), digitSum_lt (by omega) (by omega : half < p)]
        rw [show e = (h + 1) + p ^ m * (p - 1 + h) from rfl,
            digitSum_add_mul_pow (by omega) m (h + 1) (p - 1 + h) he_lo_lt, hdig_h1, hdig_ph]
        have : (r' + 1) * (p - 1) = r' * (p - 1) + (p - 1) := by ring
        omega
      set pre1 := (p ^ r' - 1) + p ^ r' * (p - 2)
      set pre2 := pre1 - 1
      have hpre1_ge2 : 2 ≤ pre1 := by
        have : 1 * (p - 2) ≤ p ^ r' * (p - 2) := Nat.mul_le_mul_right _ hpr'
        omega
      have hpre1_lt : pre1 < p ^ (r' + 1) := by
        rw [hpow_r, mul_comm p]; exact add_mul_lt_mul (Nat.sub_lt hpr' Nat.one_pos) (by omega)
      have hdig_pre1 : digitSum p pre1 = r' * (p - 1) + (p - 2) := by
        simp only [pre1]
        rw [digitSum_add_mul_pow (by omega) r' _ _ (Nat.sub_lt hpr' Nat.one_pos), digitSum_pow_pred (by omega) r',
            digitSum_lt (by omega) (by omega : p - 2 < p)]
      have hdig_pre2 : digitSum p pre2 = r' * (p - 1) + (p - 3) := by
        have hnotdvd : ¬ p ∣ pre1 := by
          rcases r' with _ | r''
          · simp only [pre1, pow_zero, Nat.sub_self, zero_add, one_mul]
            exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          · have hmod : pre1 % p = p - 1 := by
              have h1 : pre1 = (p - 1) + p * ((p ^ r'' - 1) + p ^ r'' * (p - 2)) := by
                have hpr'' : 1 ≤ p ^ r'' := Nat.one_le_pow r'' p (by omega)
                simp only [pre1]; zify [hpr'', hpr', (by omega : 1 ≤ p), (by omega : 2 ≤ p)]
                rw [pow_succ']; push_cast; ring
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            intro hdvd; have := Nat.mod_eq_zero_of_dvd hdvd; omega
        have hsub := digitSum_sub_one_of_not_dvd (by omega) (by omega : 1 ≤ pre1) hnotdvd
        simp only [pre2]; rw [hdig_pre1] at hsub; omega
      set R_lo := pre1 + p ^ (r' + 1) * (t' + p * (Γ + p ^ s * d_lo))
      set R_hi := pre2 + p ^ (r' + 1) * ((p - t') + p * ((p ^ s - 1 - Γ) + p ^ s * d_hi))
      set R_val := R_lo + p ^ m * R_hi
      have hR_lo_lt : R_lo < p ^ m := by
        have h1 : Γ + p ^ s * d_lo < p ^ (s + 1) := by
          rw [pow_succ', mul_comm p]; exact add_mul_lt_mul hΓ_lt hd_lo_lt
        have h2 : t' + p * (Γ + p ^ s * d_lo) < p ^ (s + 2) := by
          rw [pow_succ']; exact add_mul_lt_mul (by omega) h1
        have hm_eq : p ^ m = p ^ (r' + 1) * p ^ (s + 2) := pow_add p (r' + 1) (s + 2)
        rw [hm_eq]; exact add_mul_lt_mul hpre1_lt h2
      have hR_hi_lt : R_hi < p ^ m := by
        have h1 : (p ^ s - 1 - Γ) + p ^ s * d_hi < p ^ (s + 1) := by
          rw [pow_succ', mul_comm p]
          exact add_mul_lt_mul (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hps Nat.one_pos)) hd_hi_lt
        have h2 : (p - t') + p * ((p ^ s - 1 - Γ) + p ^ s * d_hi) < p ^ (s + 2) := by
          rw [pow_succ']; exact add_mul_lt_mul (by omega) h1
        have hm_eq : p ^ m = p ^ (r' + 1) * p ^ (s + 2) := pow_add p (r' + 1) (s + 2)
        rw [hm_eq]; exact add_mul_lt_mul (by omega) h2
      have hR_pos : 1 ≤ R_val := by omega
      have hR_le : R_val ≤ p ^ (2 * m) - 1 := by
        have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
        rw [h2m]; exact add_mul_le_mul_pred hR_lo_lt hR_hi_lt
      have hmod : (e : ℤ) * (d : ℤ) ≡ (R_val : ℤ) [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
        have hbase := bbD_mul_shift_congr (p := p) (r := r' + 1) (s := s) (t := t) (U := U)
          (t' := t') (u0 := u0) (us := us) (Γ := Γ) (δ := δ) (h := (h : ℤ))
          (by omega) ht_pair hU hΓ_eq
        have hez : (e : ℤ) = (((p : ℤ) - 1 + (h : ℤ)) * (p : ℤ) ^ m + ((h : ℤ) + 1)) := by
          simp only [e]; zify [(by omega : 1 ≤ p)]; ring
        rw [hez]; refine hbase.trans ?_; rw [Int.modEq_iff_dvd]
        refine ⟨1 - (p : ℤ) ^ (r' + 1) + (p : ℤ) ^ r', ?_⟩
        have hqm1 : ((p ^ (2 * m) - 1 : ℕ) : ℤ) = (p : ℤ) ^ (2 * m) - 1 := by zify [hp2m]
        have h2hz : (2 * half : ℤ) = (p : ℤ) - 1 := by zify [(by omega : 1 ≤ p)] at h2half ⊢; exact_mod_cast h2half
        have hhz : (h : ℤ) = (half : ℤ) * (p : ℤ) ^ (r' + 1) - ((p : ℤ) - 1) := by
          simp only [h]; zify [hh_ge, (by omega : 1 ≤ p)]
        have hpre1z : (pre1 : ℤ) = (p : ℤ) ^ (r' + 1) - (p : ℤ) ^ r' - 1 := by
          simp only [pre1]; zify [hpr', (by omega : 2 ≤ p)]; rw [hpow_r]; push_cast; ring
        have hpre2z : (pre2 : ℤ) = (p : ℤ) ^ (r' + 1) - (p : ℤ) ^ r' - 2 := by
          have : (pre2 : ℤ) = (pre1 : ℤ) - 1 := by simp only [pre2]; zify [(by omega : 1 ≤ pre1)]
          linarith
        have hpow1 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ m * (p : ℤ) ^ m := by rw [two_mul, pow_add]
        have hpow2 : (p : ℤ) ^ m = (p : ℤ) ^ (r' + 1 + s + 1) * (p : ℤ) := pow_succ (p : ℤ) (r' + 1 + s + 1)
        have hpow3 : (p : ℤ) ^ (r' + 1 + s + 1) = (p : ℤ) ^ (r' + 1) * (p : ℤ) ^ (s + 1) :=
          pow_add (p : ℤ) (r' + 1) (s + 1)
        have hpow4 : (p : ℤ) ^ (s + 1) = (p : ℤ) * (p : ℤ) ^ s := by rw [pow_succ']
        have hpow5 : (p : ℤ) ^ (r' + 1) = (p : ℤ) * (p : ℤ) ^ r' := by rw [pow_succ']
        rw [hqm1, hhz]
        simp only [R_val, R_lo, R_hi]
        zify [hps, (by omega : t' ≤ p), (by omega : Γ ≤ p ^ s - 1)]
        rw [hpre1z, hpre2z, hd_lo_eq, hd_hi_eq, hpow1, hpow2, hpow3, hpow4, hpow5]
        linear_combination -((p : ℤ) * (p : ℤ) ^ r' * ((p : ℤ) * (p : ℤ) ^ s) * (p : ℤ) + 1) *
          ((p : ℤ) * (p : ℤ) ^ r' * ((p : ℤ) * (p : ℤ) ^ s)) * ((p : ℤ) * (p : ℤ) ^ r') * h2hz
      have hstar : starOp p (2 * m) e d = R_val :=
        starOp_eq_of_int_modEq (by omega) (by omega) he_pos hd_bounds.1 hR_pos hR_le hmod
      have hdig_lo : digitSum p R_lo = r' * (p - 1) + (p - 2) + t' + digitSum p Γ + d_lo := by
        simp only [R_lo]
        rw [digitSum_add_mul_pow (by omega) (r' + 1) pre1 _ hpre1_lt, hdig_pre1,
            digitSum_add_mul (by omega) (by omega), digitSum_add_mul_pow (by omega) s Γ d_lo hΓ_lt,
            digitSum_lt (by omega) hd_lo_lt]
        ring
      have hdig_hi : digitSum p R_hi = r' * (p - 1) + (p - 3) + (p - t') + digitSum p (p ^ s - 1 - Γ) + d_hi := by
        simp only [R_hi]
        rw [digitSum_add_mul_pow (by omega) (r' + 1) pre2 _ (by omega), hdig_pre2,
            digitSum_add_mul (by omega) (by omega),
            digitSum_add_mul_pow (by omega) s (p ^ s - 1 - Γ) d_hi (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hps Nat.one_pos)),
            digitSum_lt (by omega) hd_hi_lt]
        ring
      have hdig_R : digitSum p R_val = m * (p - 1) + (r' + 1) * (p - 1) + 2 := by
        rw [show R_val = R_lo + p ^ m * R_hi from rfl,
            digitSum_add_mul_pow (by omega) m R_lo R_hi hR_lo_lt, hdig_lo, hdig_hi]
        have hcomp := digitSum_add_sub_pow_pred (by omega) s Γ hΓ_lt
        zify [(by omega : t' ≤ p), (by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : 3 ≤ p)] at hcomp hd_sum ⊢
        simp only [m]; push_cast; linear_combination hcomp + hd_sum
      refine ⟨e, he_pos, he_le, ?_⟩
      rw [hstar, hdig_R, hdig_e]
      have : 2 * m * (p - 1) = 2 * (m * (p - 1)) := by ring
      omega
  · -- Subcase 3: us ∈ {0, 1}!
    have hus_01 : us = 0 ∨ us = 1 := by omega
    by_cases hbad : us = 1 ∧ δ = 1
    · -- Subcase 3b: (us, δ) = (1, 1)! Use j < s from bb_technical with 2 ≤ γ_j ≤ p - 3, z = j + 1!
      rcases hbad with ⟨hus1, hδ1⟩
      obtain ⟨j, hj, hγj_lo, hγj_hi⟩ := hΓ_mid hus1 hδ1
      clear hΓ_mid
      have hpair := digitSum_add_two_pow_pair (by omega) hΓ_lt hj hγj_lo hγj_hi
      set Γ' := Γ + 2 * p ^ j
      set C' := (p ^ s - 1 - Γ) + 2 * p ^ j
      have hpr1 : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p (by omega)
      have hprz : 1 ≤ p ^ (r + 2 + j) := Nat.one_le_pow (r + 2 + j) p (by omega)
      have hh_ge : half + 2 ≤ p ^ (r + 1) + p ^ (r + 2 + j) := by
        have : p ≤ p ^ (r + 1) := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ r + 1)
        omega
      set h := (p ^ (r + 2 + j) - 1) + (p ^ (r + 1) - 1 - half)
      set e := (h + 1) + p ^ m * (p - 1 + h)
      have hpr1_ge : half + 1 ≤ p ^ (r + 1) := by
        have : p ≤ p ^ (r + 1) := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ r + 1)
        omega
      have he_lo_lt : h + 1 < p ^ m := by
        have h1 : p ^ (r + 1) ≤ p ^ (r + 2 + j) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : p ^ (r + 2 + j) ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hm_eq : p ^ m = p * p ^ (m - 1) := by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        have h3 : 3 * p ^ (m - 1) ≤ p * p ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have he_hi_lt : p - 1 + h < p ^ m := by
        have h1 : p ^ (r + 1) ≤ p ^ (r + 2 + j) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : p ^ (r + 2 + j) ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hm_eq : p ^ m = p * p ^ (m - 1) := by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        have h3 : 3 * p ^ (m - 1) ≤ p * p ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
        have h4 : p ≤ p ^ (r + 1) := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ r + 1)
        omega
      have he_pos : 1 ≤ e := by omega
      have he_le : e ≤ p ^ (2 * m) - 1 := by
        have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
        rw [h2m]; exact add_mul_le_mul_pred he_lo_lt he_hi_lt
      have hdig_e : digitSum p e = (r + 1) * (p - 1) + 1 := by
        have h2hz : 2 * (half : ℤ) = (p : ℤ) - 1 := by
          zify [(by omega : 1 ≤ p)] at h2half ⊢; exact_mod_cast h2half
        have hh1_eq : h + 1 = (half + p * (p ^ r - 1)) + p ^ (r + 2 + j) * 1 := by
          simp only [h]
          zify [hpr, hpr1, hprz, (by omega : half ≤ p ^ (r + 1) - 1)]
          rw [pow_succ']; push_cast; linarith
        have hph_eq : p - 1 + h = (half - 2) + p ^ (r + 1) * (1 + p ^ (j + 1) * 1) := by
          have hpow : p ^ (r + 2 + j) = p ^ (r + 1) * p ^ (j + 1) := by rw [← pow_add]; congr 1; omega
          simp only [h]
          zify [hpr1, hprz, (by omega : half ≤ p ^ (r + 1) - 1), (by omega : 1 ≤ p), (by omega : 2 ≤ half)]
          rw [hpow]; push_cast; linarith
        have hdig_h1 : digitSum p (h + 1) = half + r * (p - 1) + 1 := by
          have hlt1 : half + p * (p ^ r - 1) < p ^ (r + 2 + j) := by
            have h1 : half + p * (p ^ r - 1) < p ^ (r + 1) := by
              rw [pow_succ']; exact add_mul_lt_mul (by omega) (Nat.sub_lt hpr Nat.one_pos)
            exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
          rw [hh1_eq, digitSum_add_mul_pow (by omega) (r + 2 + j) _ 1 hlt1,
              digitSum_add_mul (by omega) (by omega), digitSum_pow_pred (by omega) r, digitSum_one (by omega)]
        have hdig_ph : digitSum p (p - 1 + h) = half := by
          have hlt1 : half - 2 < p ^ (r + 1) :=
            lt_of_lt_of_le (by omega : half - 2 < p) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ r + 1))
          have hlt2 : 1 < p ^ (j + 1) :=
            lt_of_lt_of_le (by omega : 1 < p) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ j + 1))
          rw [hph_eq, digitSum_add_mul_pow (by omega) (r + 1) _ _ hlt1,
              digitSum_lt (by omega) (by omega : half - 2 < p),
              digitSum_add_mul_pow (by omega) (j + 1) 1 1 hlt2, digitSum_one (by omega)]
          omega
        rw [show e = (h + 1) + p ^ m * (p - 1 + h) from rfl,
            digitSum_add_mul_pow (by omega) m (h + 1) (p - 1 + h) he_lo_lt, hdig_h1, hdig_ph]
        have : (r + 1) * (p - 1) = r * (p - 1) + (p - 1) := by ring
        omega
      set R_lo := (p ^ r - 1) + p ^ r * ((t' + 1) + p * (Γ' + p ^ s * (p - 5)))
      set R_hi := (p ^ r - 1) + p ^ r * ((p - t' + 1) + p * (C' + p ^ s * (p - 2)))
      set R_val := R_lo + p ^ m * R_hi
      have hR_lo_lt : R_lo < p ^ m := by
        have h1 : Γ' + p ^ s * (p - 5) < p ^ (s + 1) := by
          rw [pow_succ', mul_comm p]; exact add_mul_lt_mul hpair.1 (by omega)
        have h2 : (t' + 1) + p * (Γ' + p ^ s * (p - 5)) < p ^ (s + 2) := by
          rw [pow_succ']; exact add_mul_lt_mul (by omega) h1
        have hm_eq : p ^ m = p ^ r * p ^ (s + 2) := pow_add p r (s + 2)
        rw [hm_eq]; exact add_mul_lt_mul (Nat.sub_lt hpr Nat.one_pos) h2
      have hR_hi_lt : R_hi < p ^ m := by
        have h1 : C' + p ^ s * (p - 2) < p ^ (s + 1) := by
          rw [pow_succ', mul_comm p]; exact add_mul_lt_mul hpair.2.1 (by omega)
        have h2 : (p - t' + 1) + p * (C' + p ^ s * (p - 2)) < p ^ (s + 2) := by
          rw [pow_succ']; exact add_mul_lt_mul (by omega) h1
        have hm_eq : p ^ m = p ^ r * p ^ (s + 2) := pow_add p r (s + 2)
        rw [hm_eq]; exact add_mul_lt_mul (Nat.sub_lt hpr Nat.one_pos) h2
      have hR_pos : 1 ≤ R_val := by
        have : 1 ≤ p ^ r * ((t' + 1) + p * (Γ' + p ^ s * (p - 5))) := Nat.mul_pos (by omega) (by omega)
        omega
      have hR_le : R_val ≤ p ^ (2 * m) - 1 := by
        have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
        rw [h2m]; exact add_mul_le_mul_pred hR_lo_lt hR_hi_lt
      have hmod : (e : ℤ) * (d : ℤ) ≡ (R_val : ℤ) [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
        have hbase := bbD_mul_shift_congr (p := p) (r := r) (s := s) (t := t) (U := U)
          (t' := t') (u0 := u0) (us := 1) (Γ := Γ) (δ := 1) (h := (h : ℤ))
          (by omega) ht_pair hU (by rw [← hus1, ← hδ1]; exact hΓ_eq)
        have hez : (e : ℤ) = (((p : ℤ) - 1 + (h : ℤ)) * (p : ℤ) ^ m + ((h : ℤ) + 1)) := by
          simp only [e]; zify [(by omega : 1 ≤ p)]; ring
        rw [hez]; refine hbase.trans ?_; rw [Int.modEq_iff_dvd]
        refine ⟨1 - 2 * (p : ℤ) ^ r - 2 * (p : ℤ) ^ (r + 1 + j), ?_⟩
        have hqm1 : ((p ^ (2 * m) - 1 : ℕ) : ℤ) = (p : ℤ) ^ (2 * m) - 1 := by zify [hp2m]
        have h2hz : (2 * half : ℤ) = (p : ℤ) - 1 := by zify [(by omega : 1 ≤ p)] at h2half ⊢; exact_mod_cast h2half
        have hhz : (h : ℤ) = (p : ℤ) ^ (r + 2 + j) - 1 + (p : ℤ) ^ (r + 1) - 1 - (half : ℤ) := by
          simp only [h]; zify [hpr1, hprz, (by omega : half ≤ p ^ (r + 1) - 1)]; ring
        have hpow1 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ m * (p : ℤ) ^ m := by rw [two_mul, pow_add]
        have hpow2 : (p : ℤ) ^ m = (p : ℤ) ^ (r + s + 1) * (p : ℤ) := pow_succ (p : ℤ) (r + s + 1)
        have hpow3 : (p : ℤ) ^ (r + s + 1) = (p : ℤ) ^ r * (p : ℤ) ^ (s + 1) :=
          pow_add (p : ℤ) r (s + 1)
        have hpow4 : (p : ℤ) ^ (s + 1) = (p : ℤ) * (p : ℤ) ^ s := by rw [pow_succ']
        have hpow5 : (p : ℤ) ^ (r + 1) = (p : ℤ) ^ r * (p : ℤ) := by rw [pow_succ]
        have hpow6 : (p : ℤ) ^ (r + 2 + j) = (p : ℤ) ^ (r + 1 + j) * (p : ℤ) := by
          rw [← pow_succ]; congr 1; omega
        have hpow7 : (p : ℤ) ^ (r + 1 + j) = (p : ℤ) ^ r * (p : ℤ) * (p : ℤ) ^ j := by
          rw [← pow_succ, ← pow_add]
        rw [hqm1, hhz]
        simp only [R_val, R_lo, R_hi, Γ', C']
        zify [hpr, hps, (by omega : t' ≤ p), (by omega : Γ ≤ p ^ s - 1),
              (by omega : 2 ≤ p), (by omega : 5 ≤ p)]
        rw [hpow1, hpow2, hpow3, hpow4, hpow5, hpow6, hpow7]
        linear_combination ((p : ℤ) ^ r * ((p : ℤ) * (p : ℤ) ^ s) * (p : ℤ) + 1) *
          ((p : ℤ) ^ r * ((p : ℤ) * (p : ℤ) ^ s)) * h2hz
      have hstar : starOp p (2 * m) e d = R_val :=
        starOp_eq_of_int_modEq (by omega) (by omega) he_pos hd_bounds.1 hR_pos hR_le hmod
      have hdig_lo : digitSum p R_lo = r * (p - 1) + (t' + 1) + digitSum p Γ' + (p - 5) := by
        simp only [R_lo]
        rw [digitSum_add_mul_pow (by omega) r _ _ (Nat.sub_lt hpr Nat.one_pos), digitSum_pow_pred (by omega) r,
            digitSum_add_mul (by omega) (by omega),
            digitSum_add_mul_pow (by omega) s Γ' (p - 5) hpair.1, digitSum_lt (by omega) (by omega : p - 5 < p)]
        ring
      have hdig_hi : digitSum p R_hi = r * (p - 1) + (p - t' + 1) + digitSum p C' + (p - 2) := by
        simp only [R_hi]
        rw [digitSum_add_mul_pow (by omega) r _ _ (Nat.sub_lt hpr Nat.one_pos), digitSum_pow_pred (by omega) r,
            digitSum_add_mul (by omega) (by omega),
            digitSum_add_mul_pow (by omega) s C' (p - 2) hpair.2.1, digitSum_lt (by omega) (by omega : p - 2 < p)]
        ring
      have hdig_R : digitSum p R_val = m * (p - 1) + (r + 1) * (p - 1) + 2 := by
        rw [show R_val = R_lo + p ^ m * R_hi from rfl,
            digitSum_add_mul_pow (by omega) m R_lo R_hi hR_lo_lt, hdig_lo, hdig_hi]
        have hsum := hpair.2.2
        zify [(by omega : t' ≤ p), (by omega : 1 ≤ p), (by omega : 2 ≤ p), (by omega : 5 ≤ p)] at hsum ⊢
        simp only [m]; push_cast; linear_combination hsum
      refine ⟨e, he_pos, he_le, ?_⟩
      rw [hstar, hdig_R, hdig_e]
      have : 2 * m * (p - 1) = 2 * (m * (p - 1)) := by ring
      omega
    · -- Subcase 3a: us ∈ {0, 1} and (us, δ) ≠ (1, 1)! Take z = s + 1 (reduced e_red)!
      clear hΓ_mid
      have hpr1 : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p (by omega)
      have hpr1_ge : half + 1 ≤ p ^ (r + 1) := by
        have : p ≤ p ^ (r + 1) := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ r + 1)
        omega
      set e := (p ^ (r + 1) - half) + p ^ m * (p ^ (r + 1) + (half - 1))
      have he_lo_lt : p ^ (r + 1) - half < p ^ m := by
        have : p ^ (r + 1) < p ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have he_hi_lt : p ^ (r + 1) + (half - 1) < p ^ m := by
        have h1 : p ^ (r + 1) + (half - 1) < p ^ (r + 2) := by
          rw [pow_succ']
          have : 2 * p ^ (r + 1) ≤ p * p ^ (r + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
      have he_pos : 1 ≤ e := by omega
      have he_le : e ≤ p ^ (2 * m) - 1 := by
        have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
        rw [h2m]; exact add_mul_le_mul_pred he_lo_lt he_hi_lt
      have hdig_e : digitSum p e = (r + 1) * (p - 1) + 1 := by
        have h2hz : 2 * (half : ℤ) = (p : ℤ) - 1 := by
          zify [(by omega : 1 ≤ p)] at h2half ⊢; exact_mod_cast h2half
        have hlo_eq : p ^ (r + 1) - half = (half + 1) + p * (p ^ r - 1) := by
          zify [hpr, hpr1, (by omega : half ≤ p ^ (r + 1))]; rw [pow_succ']; push_cast; linarith
        have hhi_eq : p ^ (r + 1) + (half - 1) = (half - 1) + p ^ (r + 1) * 1 := by ring
        have hlt1 : half - 1 < p ^ (r + 1) :=
          lt_of_lt_of_le (by omega : half - 1 < p) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ r + 1))
        rw [show e = (p ^ (r + 1) - half) + p ^ m * (p ^ (r + 1) + (half - 1)) from rfl,
            digitSum_add_mul_pow (by omega) m _ _ he_lo_lt,
            hlo_eq, digitSum_add_mul (by omega) (by omega), digitSum_pow_pred (by omega) r,
            hhi_eq, digitSum_add_mul_pow (by omega) (r + 1) _ 1 hlt1,
            digitSum_lt (by omega) (by omega : half - 1 < p), digitSum_one (by omega)]
        have : (r + 1) * (p - 1) = r * (p - 1) + (p - 1) := by ring
        omega
      -- Digits d_lo = p - us - 1 - δ, d_hi = p - 2 + us + δ!
      have hd_lo_nn : 0 ≤ (p : ℤ) - (us : ℤ) - 1 - δ := by
        rcases hus_01 with h | h <;> rcases hδ_v with h' | h' | h' <;> (rw [h, h']; push_cast; linarith)
      have hd_hi_nn : 0 ≤ (p : ℤ) - 2 + (us : ℤ) + δ := by
        rcases hus_01 with h | h <;> rcases hδ_v with h' | h' | h' <;> (rw [h, h']; push_cast; linarith)
      set d_lo := ((p : ℤ) - (us : ℤ) - 1 - δ).toNat
      set d_hi := ((p : ℤ) - 2 + (us : ℤ) + δ).toNat
      have hd_lo_eq : (d_lo : ℤ) = (p : ℤ) - (us : ℤ) - 1 - δ := Int.toNat_of_nonneg hd_lo_nn
      have hd_hi_eq : (d_hi : ℤ) = (p : ℤ) - 2 + (us : ℤ) + δ := Int.toNat_of_nonneg hd_hi_nn
      have hd_lo_lt : d_lo < p := by
        exact_mod_cast (show (d_lo : ℤ) < (p : ℤ) by linarith)
      have hd_hi_lt : d_hi < p := by
        have : (d_hi : ℤ) < (p : ℤ) := by
          rcases hus_01 with h | h <;> rcases hδ_v with h' | h' | h'
          · rw [hd_hi_eq, h, h']; push_cast; linarith
          · rw [hd_hi_eq, h, h']; push_cast; linarith
          · rw [hd_hi_eq, h, h']; push_cast; linarith
          · rw [hd_hi_eq, h, h']; push_cast; linarith
          · rw [hd_hi_eq, h, h']; push_cast; linarith
          · exfalso; exact hbad ⟨h, h'⟩
        exact_mod_cast this
      have hd_sum : d_lo + d_hi = 2 * p - 3 := by
        have : (d_lo : ℤ) + (d_hi : ℤ) = 2 * (p : ℤ) - 3 := by linarith
        zify [(by omega : 3 ≤ 2 * p)]; exact this
      set R_lo := (p ^ r - 1) + p ^ r * ((t' + 1) + p * (Γ + p ^ s * d_lo))
      set R_hi := (p ^ r - 1) + p ^ r * ((p - t' + 1) + p * ((p ^ s - 1 - Γ) + p ^ s * d_hi))
      set R_val := R_lo + p ^ m * R_hi
      have hR_lo_lt : R_lo < p ^ m := by
        have h1 : Γ + p ^ s * d_lo < p ^ (s + 1) := by
          rw [pow_succ', mul_comm p]; exact add_mul_lt_mul hΓ_lt hd_lo_lt
        have h2 : (t' + 1) + p * (Γ + p ^ s * d_lo) < p ^ (s + 2) := by
          rw [pow_succ']; exact add_mul_lt_mul (by omega) h1
        have hm_eq : p ^ m = p ^ r * p ^ (s + 2) := pow_add p r (s + 2)
        rw [hm_eq]; exact add_mul_lt_mul (Nat.sub_lt hpr Nat.one_pos) h2
      have hR_hi_lt : R_hi < p ^ m := by
        have h1 : (p ^ s - 1 - Γ) + p ^ s * d_hi < p ^ (s + 1) := by
          rw [pow_succ', mul_comm p]
          exact add_mul_lt_mul (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hps Nat.one_pos)) hd_hi_lt
        have h2 : (p - t' + 1) + p * ((p ^ s - 1 - Γ) + p ^ s * d_hi) < p ^ (s + 2) := by
          rw [pow_succ']; exact add_mul_lt_mul (by omega) h1
        have hm_eq : p ^ m = p ^ r * p ^ (s + 2) := pow_add p r (s + 2)
        rw [hm_eq]; exact add_mul_lt_mul (Nat.sub_lt hpr Nat.one_pos) h2
      have hR_pos : 1 ≤ R_val := by
        have : 1 ≤ p ^ r * ((t' + 1) + p * (Γ + p ^ s * d_lo)) := Nat.mul_pos (by omega) (by omega)
        omega
      have hR_le : R_val ≤ p ^ (2 * m) - 1 := by
        have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
        rw [h2m]; exact add_mul_le_mul_pred hR_lo_lt hR_hi_lt
      have hmod : (e : ℤ) * (d : ℤ) ≡ (R_val : ℤ) [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
        -- Set h_z = p^m - 1 + p^(r+1) - 1 - half; note e ≡ ((p - 1 + h_z) * p^m + (h_z + 1)) [ZMOD p^(2m) - 1]!
        set hz : ℤ := (p : ℤ) ^ m - 1 + (p : ℤ) ^ (r + 1) - 1 - (half : ℤ)
        have he_congr : (e : ℤ) ≡ (((p : ℤ) - 1 + hz) * (p : ℤ) ^ m + (hz + 1))
            [ZMOD ((p ^ (2 * m) - 1 : ℕ) : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨1, ?_⟩
          have hqm1 : ((p ^ (2 * m) - 1 : ℕ) : ℤ) = (p : ℤ) ^ (2 * m) - 1 := by zify [hp2m]
          have hpow1 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ m * (p : ℤ) ^ m := by rw [two_mul, pow_add]
          have h2hz : (2 * half : ℤ) = (p : ℤ) - 1 := by zify [(by omega : 1 ≤ p)] at h2half ⊢; exact_mod_cast h2half
          rw [hqm1, hpow1]
          simp only [e, hz]
          zify [(by omega : half ≤ p ^ (r + 1)), (by omega : 1 ≤ half)]
          linear_combination -(p : ℤ) ^ m * h2hz
        have hbase := bbD_mul_shift_congr (p := p) (r := r) (s := s) (t := t) (U := U)
          (t' := t') (u0 := u0) (us := us) (Γ := Γ) (δ := δ) (h := hz)
          (by omega) ht_pair hU hΓ_eq
        refine (he_congr.mul_right (d : ℤ)).trans (hbase.trans ?_)
        rw [Int.modEq_iff_dvd]
        refine ⟨1 - 2 * (p : ℤ) ^ r - 2 * (p : ℤ) ^ (r + s + 1), ?_⟩
        have hqm1 : ((p ^ (2 * m) - 1 : ℕ) : ℤ) = (p : ℤ) ^ (2 * m) - 1 := by zify [hp2m]
        have h2hz : (2 * half : ℤ) = (p : ℤ) - 1 := by zify [(by omega : 1 ≤ p)] at h2half ⊢; exact_mod_cast h2half
        have hpow1 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ m * (p : ℤ) ^ m := by rw [two_mul, pow_add]
        have hpow2 : (p : ℤ) ^ m = (p : ℤ) ^ (r + s + 1) * (p : ℤ) := pow_succ (p : ℤ) (r + s + 1)
        have hpow3 : (p : ℤ) ^ (r + s + 1) = (p : ℤ) ^ r * (p : ℤ) ^ (s + 1) :=
          pow_add (p : ℤ) r (s + 1)
        have hpow4 : (p : ℤ) ^ (s + 1) = (p : ℤ) * (p : ℤ) ^ s := by rw [pow_succ']
        have hpow5 : (p : ℤ) ^ (r + 1) = (p : ℤ) ^ r * (p : ℤ) := by rw [pow_succ]
        rw [hqm1]
        simp only [R_val, R_lo, R_hi, hz]
        zify [hpr, hps, (by omega : t' ≤ p), (by omega : Γ ≤ p ^ s - 1)]
        rw [hd_lo_eq, hd_hi_eq, hpow1, hpow2, hpow3, hpow4, hpow5]
        linear_combination ((p : ℤ) ^ r * ((p : ℤ) * (p : ℤ) ^ s) * (p : ℤ) + 1) *
          ((p : ℤ) ^ r * ((p : ℤ) * (p : ℤ) ^ s)) * h2hz
      have hstar : starOp p (2 * m) e d = R_val :=
        starOp_eq_of_int_modEq (by omega) (by omega) he_pos hd_bounds.1 hR_pos hR_le hmod
      have hdig_lo : digitSum p R_lo = r * (p - 1) + (t' + 1) + digitSum p Γ + d_lo := by
        simp only [R_lo]
        rw [digitSum_add_mul_pow (by omega) r _ _ (Nat.sub_lt hpr Nat.one_pos), digitSum_pow_pred (by omega) r,
            digitSum_add_mul (by omega) (by omega),
            digitSum_add_mul_pow (by omega) s Γ d_lo hΓ_lt, digitSum_lt (by omega) hd_lo_lt]
        ring
      have hdig_hi : digitSum p R_hi = r * (p - 1) + (p - t' + 1) + digitSum p (p ^ s - 1 - Γ) + d_hi := by
        simp only [R_hi]
        rw [digitSum_add_mul_pow (by omega) r _ _ (Nat.sub_lt hpr Nat.one_pos), digitSum_pow_pred (by omega) r,
            digitSum_add_mul (by omega) (by omega),
            digitSum_add_mul_pow (by omega) s (p ^ s - 1 - Γ) d_hi (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hps Nat.one_pos)),
            digitSum_lt (by omega) hd_hi_lt]
        ring
      have hdig_R : digitSum p R_val = m * (p - 1) + (r + 1) * (p - 1) + 2 := by
        rw [show R_val = R_lo + p ^ m * R_hi from rfl,
            digitSum_add_mul_pow (by omega) m R_lo R_hi hR_lo_lt, hdig_lo, hdig_hi]
        have hcomp := digitSum_add_sub_pow_pred (by omega) s Γ hΓ_lt
        zify [(by omega : t' ≤ p), (by omega : 1 ≤ p), (by omega : 3 ≤ 2 * p)] at hcomp hd_sum ⊢
        simp only [m]; push_cast; linear_combination hcomp + hd_sum
      refine ⟨e, he_pos, he_le, ?_⟩
      rw [hstar, hdig_R, hdig_e]
      have : 2 * m * (p - 1) = 2 * (m * (p - 1)) := by ring
      omega

/-- Unified Beierle–Beyne Lemma 4.2 (`lem:power_2`): for ALL primes `p ≥ 7`, ALL `r, s : ℕ`,
`1 ≤ t ≤ p - 1`, `U < p^s`, `bbD p r s t U` violates Stickelberger's degree bound! -/
theorem bbD_violates {p r s t U : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (ht1 : 1 ≤ t) (htp : t ≤ p - 1) (hU : U < p ^ s) :
    ViolatesStickelberger p (2 * (r + s + 2)) (bbD p r s t U) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  by_cases ht_edge : t = 1 ∨ t = p - 1
  · by_cases hu_all : ∀ i < s, (U / p ^ i) % p ∈ ({0, 1, p - 2, p - 1} : Finset ℕ)
    · rcases s with _ | s'
      · have hU0 : U = 0 := by simpa using hU
        subst hU0
        exact bb_remaining_s0 hp7 hodd ht_edge
      · exact bb_remaining_spos hp7 hodd (by omega) ht_edge hU hu_all
    · push_neg at hu_all
      rcases hu_all with ⟨j, hj, hnotmem⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotmem
      have hj_lt_p : (U / p ^ j) % p < p := Nat.mod_lt _ (by omega)
      exact bb_finite_u_not_edge (by omega) hodd ht1 htp hU hj (by omega) (by omega)
  · exact bb_finite_t_not_edge (by omega) (by omega) (by omega) hU

/-! ## Coulter–Lazebnik Decomposition & Complete Case A Elimination -/

/-- Helper: extract the `p`-adic valuation `r` of a positive `x < p^(m - 1)`:
`x = p^r * (t + p * U)` with `r + s + 2 = m`, `1 ≤ t ≤ p - 1`, `U < p^s`. -/
lemma nat_padic_split {p : ℕ} (hp : 2 ≤ p) :
    ∀ k x : ℕ, 1 ≤ k → 1 ≤ x → x < p ^ k →
      ∃ r s t U : ℕ, r + s + 1 = k ∧ 1 ≤ t ∧ t ≤ p - 1 ∧ U < p ^ s ∧
        x = p ^ r * (t + p * U)
  | 0, _, hk, _, _ => by omega
  | k + 1, x, _, hx1, hxk => by
      by_cases hdvd : p ∣ x
      · rcases hdvd with ⟨y, rfl⟩
        have hy1 : 1 ≤ y := by nlinarith
        have hyk : y < p ^ k := by
          rw [pow_succ'] at hxk; exact Nat.lt_of_mul_lt_mul_left hxk
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; simp at hyk; omega
        obtain ⟨r, s, t, U, hrs, ht1, htp, hU, hy_eq⟩ := nat_padic_split hp k y hk1 hy1 hyk
        refine ⟨r + 1, s, t, U, by omega, ht1, htp, hU, ?_⟩
        rw [hy_eq, pow_succ']; ring
      · have hmod_pos : 1 ≤ x % p := by
          have : x % p ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
          omega
        have hmod_lt : x % p < p := Nat.mod_lt x (by omega)
        have hdiv_lt : x / p < p ^ k := by
          rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← pow_succ']
          exact hxk
        refine ⟨0, k, x % p, x / p, by omega, hmod_pos, by omega, hdiv_lt, ?_⟩
        simpa using (Nat.mod_add_div x p).symm

/-- **Complete Case A Elimination for ALL Even `n = 2m` (`m ≥ 2`, `p ≥ 7`):**
If `1 ≤ d ≤ p^(2m) - 1` satisfies `d ≡ 2 * p^j [MOD p^m - 1]`, then either:
- `d` is a Case-1 exponent (`d = 2 * p^i` for some `i < 2m`, or `d = p^i + p^(i + m)` for some `i < m`), OR
- `ViolatesStickelberger p (2 * m) d`. -/
theorem beierle_beyne_caseA_even {p m j d : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hm : 2 ≤ m)
    (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ (2 * m) - 1)
    (hmod : d ≡ 2 * p ^ j [MOD p ^ m - 1]) :
    (∃ i < 2 * m, d = 2 * p ^ i) ∨
    (∃ i < m, d = p ^ i + p ^ (i + m)) ∨
    ViolatesStickelberger p (2 * m) d := by
  -- Step 1: First prove the special case `d ≡ 2 * p^(m - 1) [MOD p^m - 1]`!
  have hbase : ∀ x : ℕ, 1 ≤ x → x ≤ p ^ (2 * m) - 1 →
      x ≡ 2 * p ^ (m - 1) [MOD p ^ m - 1] →
      (x = 2 * p ^ (m - 1) ∨ x = 2 * p ^ (2 * m - 1) ∨ x = p ^ (m - 1) + p ^ (2 * m - 1)) ∨
      ViolatesStickelberger p (2 * m) x := by
    intro x hx1 hx2 hxmod
    have hpm : 2 ≤ p ^ m := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ m))
    have hpm1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow (m - 1) p hp.pos
    have hpow_m : p ^ m = p * p ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
    have h2pm1_lt : 2 * p ^ (m - 1) < p ^ m - 1 := by
      rw [hpow_m]
      have h4 : 4 * p ^ (m - 1) ≤ p * p ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hx_lt : x < p ^ (2 * m) - 1 := by
      by_contra hge
      have htop : x = p ^ (2 * m) - 1 := by omega
      subst htop
      have hdvd : p ^ m - 1 ∣ p ^ (2 * m) - 1 := by
        rw [mul_comm, pow_mul]; simpa using Nat.sub_dvd_pow_sub_pow (p ^ m) 1 2
      have h0 : (p ^ (2 * m) - 1) % (p ^ m - 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [Nat.ModEq, h0, Nat.mod_eq_of_lt h2pm1_lt] at hxmod
      omega
    set A := x % p ^ m
    set B := x / p ^ m
    have hA_lt : A < p ^ m := Nat.mod_lt x (by omega)
    have hB_lt : B < p ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have h2m : p ^ m * p ^ m = p ^ (2 * m) := by rw [two_mul, pow_add]
      omega
    have hx_split : x = A + B * p ^ m := by
      have := (Nat.mod_add_div x (p ^ m)).symm; simpa [A, B, mul_comm] using this
    have hAB_pos : 1 ≤ A + B := by
      by_contra h0
      have hAB0 : A + B = 0 := Nat.eq_zero_of_not_pos h0
      have hA0 : A = 0 := (Nat.add_eq_zero_iff.mp hAB0).1
      have hB0 : B = 0 := (Nat.add_eq_zero_iff.mp hAB0).2
      rw [hx_split, hA0, hB0] at hx1; simp at hx1
    have hAB_lt : A + B < 2 * (p ^ m - 1) := by
      by_contra hge
      have : A = p ^ m - 1 ∧ B = p ^ m - 1 := by omega
      have htop : x = p ^ (2 * m) - 1 := by
        rw [hx_split, this.1, this.2]
        have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
        rw [h2m]
        have hpm2 : 1 ≤ p ^ m * p ^ m := Nat.mul_pos (by omega) (by omega)
        zify [(by omega : 1 ≤ p ^ m), hpm2]; ring
      omega
    have hAB_mod : A + B ≡ 2 * p ^ (m - 1) [MOD p ^ m - 1] := by
      have hxAB : x ≡ A + B [MOD p ^ m - 1] := by
        have hdiff : x = (A + B) + B * (p ^ m - 1) := by
          zify [(by omega : 1 ≤ p ^ m)]; rw [hx_split]; push_cast; ring
        rw [hdiff]
        simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).add_left (A + B)
      exact hxAB.symm.trans hxmod
    have hAB_cases : A + B = 2 * p ^ (m - 1) ∨ A + B = (p ^ m - 1) + 2 * p ^ (m - 1) := by
      have hdiv := (Nat.mod_add_div (A + B) (p ^ m - 1)).symm
      rw [Nat.ModEq, Nat.mod_eq_of_lt h2pm1_lt] at hAB_mod
      rw [hAB_mod] at hdiv
      have hq_lt2 : (A + B) / (p ^ m - 1) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
      have hq01 : (A + B) / (p ^ m - 1) = 0 ∨ (A + B) / (p ^ m - 1) = 1 := by
        cases hq : (A + B) / (p ^ m - 1) with
        | zero => left; rfl
        | succ k =>
          right
          rw [hq] at hq_lt2
          have : k = 0 := by omega
          rw [this]
      rcases hq01 with hq0 | hq1
      · left; rw [hq0, mul_zero, add_zero] at hdiv; exact hdiv
      · right; rw [hq1, mul_one] at hdiv; rw [hdiv, add_comm]
    -- Split A and B at p^(m - 1)
    set Alo := A % p ^ (m - 1)
    set a := A / p ^ (m - 1)
    set Blo := B % p ^ (m - 1)
    set b := B / p ^ (m - 1)
    have hAlo_lt : Alo < p ^ (m - 1) := Nat.mod_lt A (by omega)
    have hBlo_lt : Blo < p ^ (m - 1) := Nat.mod_lt B (by omega)
    have ha_lt : a < p := by rw [Nat.div_lt_iff_lt_mul (by omega), ← hpow_m]; exact hA_lt
    have hb_lt : b < p := by rw [Nat.div_lt_iff_lt_mul (by omega), ← hpow_m]; exact hB_lt
    have hA_eq : A = Alo + p ^ (m - 1) * a := (Nat.mod_add_div A (p ^ (m - 1))).symm
    have hB_eq : B = Blo + p ^ (m - 1) * b := (Nat.mod_add_div B (p ^ (m - 1))).symm
    rcases hAB_cases with hcase13 | hcase2
    · -- A + B = 2 * p^(m - 1): Case 1 or Case 3!
      by_cases hlo0 : Alo + Blo = 0
      · left
        have hAlo0 : Alo = 0 := (Nat.add_eq_zero_iff.mp hlo0).1
        have hBlo0 : Blo = 0 := (Nat.add_eq_zero_iff.mp hlo0).2
        have hab2 : a + b = 2 := by
          have h1 : (a + b) * p ^ (m - 1) = 2 * p ^ (m - 1) := by
            calc (a + b) * p ^ (m - 1) = A + B := by rw [hA_eq, hB_eq, hAlo0, hBlo0]; ring
              _ = 2 * p ^ (m - 1) := hcase13
          exact Nat.eq_of_mul_eq_mul_right (by omega) h1
        have h2m1 : p ^ (2 * m - 1) = p ^ (m - 1) * p ^ m := by
          rw [← pow_add]; congr 1; omega
        have hab_c : (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1) := by
          generalize ha_v : a = av at hab2
          generalize hb_v : b = bv at hab2
          omega
        rcases hab_c with ⟨ha2, hb0⟩ | ⟨ha0, hb2⟩ | ⟨ha1, hb1⟩
        · left; rw [hx_split, hA_eq, hB_eq, hAlo0, hBlo0, ha2, hb0]; ring
        · right; left; rw [hx_split, hA_eq, hB_eq, hAlo0, hBlo0, ha0, hb2, h2m1]; ring
        · right; right; rw [hx_split, hA_eq, hB_eq, hAlo0, hBlo0, ha1, hb1, h2m1]; ring
      · -- Case 3: Alo + Blo = p^(m - 1) and a + b = 1!
        right
        have hlo_eq : Alo + Blo = p ^ (m - 1) ∧ a + b = 1 := by
          have hsum_eq : (Alo + Blo) + (a + b) * p ^ (m - 1) = 2 * p ^ (m - 1) := by
            rw [hA_eq, hB_eq] at hcase13; linarith
          have hlo_lt2 : Alo + Blo < 2 * p ^ (m - 1) := by omega
          have hlo_pos : 1 ≤ Alo + Blo := Nat.pos_of_ne_zero hlo0
          have hab_le1 : a + b ≤ 1 := by
            by_contra h2
            have : 2 * p ^ (m - 1) ≤ (a + b) * p ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          have hab_ge1 : 1 ≤ a + b := by
            by_contra h0
            have hzero : a + b = 0 := Nat.eq_zero_of_not_pos h0
            rw [hzero, zero_mul, add_zero] at hsum_eq
            omega
          have hab1 : a + b = 1 := by omega
          rw [hab1, one_mul] at hsum_eq
          exact ⟨by omega, hab1⟩
        have hAlo_pos : 1 ≤ Alo := by
          by_contra h0; have : Alo = 0 := Nat.eq_zero_of_not_pos h0; omega
        have hBlo_pos : 1 ≤ Blo := by
          by_contra h0; have : Blo = 0 := Nat.eq_zero_of_not_pos h0; omega
        have hab01 : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
          have hab1 := hlo_eq.2
          generalize ha_v : a = av at hab1
          generalize hb_v : b = bv at hab1
          omega
        rcases hab01 with ⟨ha1, hb0⟩ | ⟨ha0, hb1⟩
        · obtain ⟨r, s, t, U, hrs, ht1, htp, hU, hAlo_form⟩ :=
            nat_padic_split hp.two_le (m - 1) Alo (by omega) hAlo_pos hAlo_lt
          have hm_eq : m = r + s + 2 := by omega
          have hBlo_form : Blo = p ^ r * ((p - t) + p * (p ^ s - 1 - U)) := by
            have hpow : p ^ (m - 1) = p ^ r * (p * p ^ s) := by
              rw [← pow_succ', ← pow_add]; congr 1; omega
            have hps : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
            zify [(by omega : t ≤ p), hps, (by omega : U ≤ p ^ s - 1)]
            have h1 : (Alo : ℤ) + (Blo : ℤ) = (p : ℤ) ^ (m - 1) := by exact_mod_cast hlo_eq.1
            have h2 : (Alo : ℤ) = (p : ℤ) ^ r * ((t : ℤ) + (p : ℤ) * (U : ℤ)) := by exact_mod_cast hAlo_form
            have h3 : (p : ℤ) ^ (m - 1) = (p : ℤ) ^ r * ((p : ℤ) * (p : ℤ) ^ s) := by exact_mod_cast hpow
            linarith
          have hx_bbD : x = bbD p r s t U := by
            rw [hx_split, hA_eq, hB_eq, ha1, hb0, mul_one, mul_zero, add_zero, hAlo_form, hBlo_form]
            simp only [bbD]
            have hm1 : p ^ (m - 1) = p ^ r * p ^ (s + 1) := by rw [← pow_add]; congr 1; omega
            have hmr : p ^ (r + s + 2 + r) = p ^ m * p ^ r := by rw [← hm_eq, pow_add]
            rw [hm1, hmr]; ring
          rw [hm_eq, hx_bbD]
          exact bbD_violates hp hp7 ht1 htp hU
        · -- (a, b) = (0, 1): shift by p^m! x' = B + A * p^m ≡ p^m * x [MOD p^(2m) - 1]
          set x' := B + A * p ^ m
          have hx'1 : 1 ≤ x' := by
            have : A ≤ A * p ^ m := Nat.le_mul_of_pos_right A (by omega)
            omega
          have hx'2 : x' ≤ p ^ (2 * m) - 1 := by
            have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
            rw [h2m]; simp only [x']; rw [mul_comm A (p ^ m)]
            exact add_mul_le_mul_pred hB_lt hA_lt
          have hshift : x' ≡ p ^ m * x [MOD p ^ (2 * m) - 1] := by
            have hdiff : p ^ m * x = x' + B * (p ^ (2 * m) - 1) := by
              have h2m : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
              have hp2m : 1 ≤ p ^ (2 * m) := Nat.one_le_pow (2 * m) p hp.pos
              rw [h2m, hx_split]; simp only [x']
              zify [(by rw [← h2m]; exact hp2m : 1 ≤ p ^ m * p ^ m)]; ring
            rw [hdiff]
            exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).add_left x').symm
          apply violatesStickelberger_of_p_shift hp.two_le (by omega) hx1 hx2 hx'1 hx'2 hshift
          obtain ⟨r, s, t, U, hrs, ht1, htp, hU, hBlo_form⟩ :=
            nat_padic_split hp.two_le (m - 1) Blo (by omega) hBlo_pos hBlo_lt
          have hm_eq : m = r + s + 2 := by omega
          have hAlo_form : Alo = p ^ r * ((p - t) + p * (p ^ s - 1 - U)) := by
            have hpow : p ^ (m - 1) = p ^ r * (p * p ^ s) := by
              rw [← pow_succ', ← pow_add]; congr 1; omega
            have hps : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
            zify [(by omega : t ≤ p), hps, (by omega : U ≤ p ^ s - 1)]
            have h1 : (Alo : ℤ) + (Blo : ℤ) = (p : ℤ) ^ (m - 1) := by exact_mod_cast hlo_eq.1
            have h2 : (Blo : ℤ) = (p : ℤ) ^ r * ((t : ℤ) + (p : ℤ) * (U : ℤ)) := by exact_mod_cast hBlo_form
            have h3 : (p : ℤ) ^ (m - 1) = (p : ℤ) ^ r * ((p : ℤ) * (p : ℤ) ^ s) := by exact_mod_cast hpow
            linarith
          have hx'_bbD : x' = bbD p r s t U := by
            simp only [x']
            rw [hA_eq, hB_eq, ha0, hb1, mul_one, mul_zero, add_zero, hAlo_form, hBlo_form]
            simp only [bbD]
            have hm1 : p ^ (m - 1) = p ^ r * p ^ (s + 1) := by rw [← pow_add]; congr 1; omega
            have hmr : p ^ (r + s + 2 + r) = p ^ m * p ^ r := by rw [← hm_eq, pow_add]
            rw [hm1, hmr]; ring
          rw [hm_eq, hx'_bbD]
          exact bbD_violates hp hp7 ht1 htp hU
    · -- Case 2: A + B = (p^m - 1) + 2 * p^(m - 1) -> s_p(x) = m*(p-1) + 2 -> e = 1 wins!
      right
      have hlo_ab : Alo + Blo = p ^ (m - 1) - 1 ∧ a + b = p + 1 := by
        have hsum_eq : (Alo + Blo) + (a + b) * p ^ (m - 1) = (p ^ (m - 1) - 1) + (p + 1) * p ^ (m - 1) := by
          rw [hA_eq, hB_eq, hpow_m] at hcase2
          have hpos : 1 ≤ p * p ^ (m - 1) := Nat.mul_pos (by omega) hpm1
          zify [hpm1, hpos] at hcase2 ⊢
          push_cast at hcase2 ⊢; linarith
        have hlo_lt2 : Alo + Blo ≤ 2 * p ^ (m - 1) - 2 := by omega
        have hab_le : a + b ≤ p + 1 := by
          by_contra hgt
          have hmul : (p + 2) * p ^ (m - 1) ≤ (a + b) * p ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
          have h1 : (p + 2) * p ^ (m - 1) = (p + 1) * p ^ (m - 1) + p ^ (m - 1) := by ring
          have h2 : (p ^ (m - 1) - 1) + (p + 1) * p ^ (m - 1) < (p + 2) * p ^ (m - 1) := by omega
          linarith
        have hab_ge : p + 1 ≤ a + b := by
          by_contra hlt
          have hmul : (a + b) * p ^ (m - 1) ≤ p * p ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
          have h1 : (p + 1) * p ^ (m - 1) = p * p ^ (m - 1) + p ^ (m - 1) := by ring
          have h2 : Alo + Blo + (a + b) * p ^ (m - 1) ≤ (2 * p ^ (m - 1) - 2) + p * p ^ (m - 1) :=
            Nat.add_le_add hlo_lt2 hmul
          omega
        have hab_eq : a + b = p + 1 := by omega
        rw [hab_eq] at hsum_eq
        exact ⟨by omega, hab_eq⟩
      have hdig_x : digitSum p x = m * (p - 1) + 2 := by
        rw [hx_split, mul_comm B (p ^ m), digitSum_add_mul_pow hp.two_le m A B hA_lt,
            hA_eq, hB_eq,
            digitSum_add_mul_pow hp.two_le (m - 1) Alo a hAlo_lt,
            digitSum_add_mul_pow hp.two_le (m - 1) Blo b hBlo_lt,
            digitSum_lt hp.two_le ha_lt, digitSum_lt hp.two_le hb_lt]
        have hcomp := digitSum_add_sub_pow_pred hp.two_le (m - 1) Alo hAlo_lt
        have hBlo_eq : Blo = p ^ (m - 1) - 1 - Alo := by omega
        rw [hBlo_eq]
        have hm_mul : (m - 1) * (p - 1) + (p - 1) = m * (p - 1) := by
          calc (m - 1) * (p - 1) + (p - 1) = ((m - 1) + 1) * (p - 1) := by ring
            _ = m * (p - 1) := by rw [Nat.sub_add_cancel (by omega)]
        omega
      have h2m_mul : 2 * m * (p - 1) = 2 * (m * (p - 1)) := by ring
      exact violatesStickelberger_of_digitSum_large hp.two_le (by omega) hx1 hx2 (by omega)
  -- Step 2: Reduce general `j` to `j = m - 1` via cyclic `p^k`-shift!
  set j0 := j % m
  have hj0_lt : j0 < m := Nat.mod_lt j (by omega)
  set k := m - 1 - j0
  have hkj0 : k + j0 = m - 1 := by omega
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  set d' := starOp p (2 * m) (p ^ k) d
  have hd' := starOp_pos_and_le (n := 2 * m) hp.two_le (by omega) hpk hd1
  have hshift : d' ≡ p ^ k * d [MOD p ^ (2 * m) - 1] :=
    starOp_modEq (n := 2 * m) hp.two_le (by omega) hpk hd1
  -- Show d' ≡ 2 * p^(m - 1) [MOD p^m - 1]
  have hd'_mod : d' ≡ 2 * p ^ (m - 1) [MOD p ^ m - 1] := by
    have hdvd : p ^ m - 1 ∣ p ^ (2 * m) - 1 := by
      rw [mul_comm, pow_mul]; simpa using Nat.sub_dvd_pow_sub_pow (p ^ m) 1 2
    have h1 : d' ≡ p ^ k * d [MOD p ^ m - 1] := Nat.ModEq.of_dvd hdvd hshift
    have h2 : p ^ k * d ≡ p ^ k * (2 * p ^ j) [MOD p ^ m - 1] := hmod.mul_left (p ^ k)
    have hpj_mod : p ^ j ≡ p ^ j0 [MOD p ^ m - 1] := by
      have hj_eq : j = j0 + m * (j / m) := (Nat.mod_add_div j m).symm
      rw [hj_eq, pow_add, pow_mul]
      have hpm1 : p ^ m ≡ 1 [MOD p ^ m - 1] := by
        have h1 : p ^ m = 1 + (p ^ m - 1) := by
          have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos; omega
        conv_lhs => rw [h1]
        simpa using (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_left 1
      simpa using (hpm1.pow (j / m)).mul_left (p ^ j0)
    have h3 : p ^ k * (2 * p ^ j) ≡ 2 * p ^ (m - 1) [MOD p ^ m - 1] := by
      have hmul : p ^ k * (2 * p ^ j) = 2 * (p ^ k * p ^ j) := by ring
      have hpow : p ^ k * p ^ j0 = p ^ (m - 1) := by rw [← pow_add, hkj0]
      rw [hmul, ← hpow]
      exact (hpj_mod.mul_left (p ^ k)).mul_left 2
    exact h1.trans (h2.trans h3)
  rcases hbase d' hd'.1 hd'.2 hd'_mod with hcase1 | hviol
  · -- Shift back from d' ∈ {2*p^(m-1), 2*p^(2m-1), p^(m-1) + p^(2m-1)} using p^(2m - k) * d' ≡ d [MOD p^(2m) - 1]!
    have hback : d ≡ p ^ (2 * m - k) * d' [MOD p ^ (2 * m) - 1] := by
      have h1 : p ^ (2 * m - k) * d' ≡ p ^ (2 * m - k) * (p ^ k * d) [MOD p ^ (2 * m) - 1] :=
        hshift.mul_left _
      have h2 : p ^ (2 * m - k) * (p ^ k * d) = p ^ (2 * m) * d := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      have h3 : p ^ (2 * m) * d ≡ d [MOD p ^ (2 * m) - 1] := by
        have hp2m : 1 ≤ p ^ (2 * m) := Nat.one_le_pow (2 * m) p hp.pos
        have hdiff : p ^ (2 * m) * d = d + d * (p ^ (2 * m) - 1) := by zify [hp2m]; ring
        rw [hdiff]
        simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).add_left d
      exact (h1.trans (h2 ▸ h3)).symm
    have hpow_red : ∀ a : ℕ, p ^ (a + 2 * m) ≡ p ^ a [MOD p ^ (2 * m) - 1] := fun a => by
      have hp2m : 1 ≤ p ^ (2 * m) := Nat.one_le_pow (2 * m) p hp.pos
      have h1 : p ^ (2 * m) ≡ 1 [MOD p ^ (2 * m) - 1] := by
        conv_lhs => rw [show p ^ (2 * m) = 1 + (p ^ (2 * m) - 1) by omega]
        simpa using (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_left 1
      rw [pow_add]; simpa using h1.mul_left (p ^ a)
    have hpow_lt : ∀ a : ℕ, a < 2 * m → 2 * p ^ a ≤ p ^ (2 * m) - 1 := fun a ha => by
      have h1 : p ^ a ≤ p ^ (2 * m - 1) := Nat.pow_le_pow_right hp.pos (by omega)
      have h2 : p ^ (2 * m) = p * p ^ (2 * m - 1) := by
        conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
      have h3 : 2 * p ^ (2 * m - 1) < p * p ^ (2 * m - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos _)
      omega
    rcases hcase1 with hd'1 | hd'2 | hd'3
    · -- d' = 2 * p^(m - 1) => d = 2 * p^j0
      left; refine ⟨j0, by omega, ?_⟩
      have hstar_d := starOp_one_left hp.two_le (by omega) hd1 hd2
      have hmod_d : 1 * d ≡ 2 * p ^ j0 [MOD p ^ (2 * m) - 1] := by
        rw [one_mul]; refine hback.trans ?_
        have hexp : 2 * m - k + (m - 1) = j0 + 2 * m := by omega
        rw [hd'1, show p ^ (2 * m - k) * (2 * p ^ (m - 1)) = 2 * p ^ (j0 + 2 * m) by
          rw [mul_left_comm, ← pow_add, hexp]]
        exact (hpow_red j0).mul_left 2
      have := starOp_eq_of_modEq hp.two_le (by omega) le_rfl hd1
        (Nat.mul_pos (by omega) (pow_pos hp.pos _)) (hpow_lt j0 (by omega)) hmod_d
      omega
    · -- d' = 2 * p^(2m - 1) => d = 2 * p^(m + j0)
      left; refine ⟨m + j0, by omega, ?_⟩
      have hstar_d := starOp_one_left hp.two_le (by omega) hd1 hd2
      have hmod_d : 1 * d ≡ 2 * p ^ (m + j0) [MOD p ^ (2 * m) - 1] := by
        rw [one_mul]; refine hback.trans ?_
        have hexp : 2 * m - k + (2 * m - 1) = (m + j0) + 2 * m := by omega
        rw [hd'2, show p ^ (2 * m - k) * (2 * p ^ (2 * m - 1)) = 2 * p ^ ((m + j0) + 2 * m) by
          rw [mul_left_comm, ← pow_add, hexp]]
        exact (hpow_red (m + j0)).mul_left 2
      have := starOp_eq_of_modEq hp.two_le (by omega) le_rfl hd1
        (Nat.mul_pos (by omega) (pow_pos hp.pos _)) (hpow_lt (m + j0) (by omega)) hmod_d
      omega
    · -- d' = p^(m - 1) + p^(2m - 1) => d = p^j0 + p^(j0 + m)
      right; left; refine ⟨j0, hj0_lt, ?_⟩
      have hstar_d := starOp_one_left hp.two_le (by omega) hd1 hd2
      have hle_sum : p ^ j0 + p ^ (j0 + m) ≤ p ^ (2 * m) - 1 := by
        have h1 : p ^ j0 ≤ p ^ (j0 + m) := Nat.pow_le_pow_right hp.pos (by omega)
        have h2 := hpow_lt (j0 + m) (by omega)
        omega
      have hmod_d : 1 * d ≡ p ^ j0 + p ^ (j0 + m) [MOD p ^ (2 * m) - 1] := by
        rw [one_mul]; refine hback.trans ?_
        rw [hd'3, mul_add]
        have hexpA : 2 * m - k + (m - 1) = j0 + 2 * m := by omega
        have hexpB : 2 * m - k + (2 * m - 1) = (j0 + m) + 2 * m := by omega
        have hA : p ^ (2 * m - k) * p ^ (m - 1) = p ^ (j0 + 2 * m) := by
          rw [← pow_add, hexpA]
        have hB : p ^ (2 * m - k) * p ^ (2 * m - 1) = p ^ ((j0 + m) + 2 * m) := by
          rw [← pow_add, hexpB]
        rw [hA, hB]
        exact (hpow_red j0).add (hpow_red (j0 + m))
      have hpos_sum : 1 ≤ p ^ j0 + p ^ (j0 + m) := by
        have := pow_pos hp.pos j0; omega
      have := starOp_eq_of_modEq hp.two_le (by omega) le_rfl hd1 hpos_sum hle_sum hmod_d
      omega
  · right; right
    exact violatesStickelberger_of_p_shift hp.two_le (by omega) hd1 hd2 hd'.1 hd'.2 hshift hviol

end DembowskiOstromPlanar


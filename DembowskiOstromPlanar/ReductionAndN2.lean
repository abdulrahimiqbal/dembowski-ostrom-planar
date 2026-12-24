module

public import DembowskiOstromPlanar.Basic

/-!
# Theorem 1: Full Reduction of Beierle–Beyne Conjecture 5.1 & Complete `n = 2`

This module proves:
1. `conjecture51_not_two_mod`: For EVERY prime `p`, EVERY `n ≥ 1`, and EVERY
   `1 ≤ d ≤ p^n - 1` with `d % (p - 1) ∉ {1, 2, (p + 1) / 2 % (p - 1)}`,
   there exists `1 ≤ e ≤ p^n - 1` (in fact a repunit multiple `e = a * R`)
   such that `2 * s_p(e ⋆ d) > 2 * s_p(e) + n * (p - 1)`.
2. `beierle_beyne_remark52_unique_obstruction`: Algebraic explanation of Beierle–Beyne
   Remark 5.2 — for any odd `m ≥ 5` and `3 ≤ r ≤ (m - 1) / 2` with `a = (m - 1) / r`,
   `b = (m - 1) % r`, we have `a * (r - 2) > b` EXCEPT at the unique composite
   `(m, r, a, b) = (9, 3, 2, 2)`.
3. `conjecture51_n2`: For EVERY prime `p`, Conjecture 5.1 holds for ALL `1 ≤ d ≤ p^2 - 1`
   with `d % (p - 1) ∉ {1, (p + 1) / 2 % (p - 1)}` and `s_p(d) ≠ 2`
   (closing Beierle–Beyne's finite `p ≤ 800` computational check!).
-/

@[expose] public section

namespace DembowskiOstromPlanar

/-- Algebraic explanation of Beierle–Beyne Remark 5.2: for odd `m ≥ 5` and
`3 ≤ r ≤ (m - 1) / 2`, letting `a = (m - 1) / r` and `b = (m - 1) % r`,
`a * (r - 2) > b` holds unless `m = 9` and `r = 3` (where `a = 2, b = 2`). -/
theorem beierle_beyne_remark52_unique_obstruction {m r : ℕ}
    (hodd : Odd m) (hm5 : 5 ≤ m) (hr3 : 3 ≤ r) (hr_le : 2 * r ≤ m - 1) :
    ((m - 1) / r) * (r - 2) > (m - 1) % r ∨ (m = 9 ∧ r = 3) := by
  set a := (m - 1) / r
  set b := (m - 1) % r
  have hdiv : a * r + b = m - 1 := by
    simpa [a, b, mul_comm] using Nat.div_add_mod (m - 1) r
  have hb_lt : b < r := Nat.mod_lt (m - 1) (by omega)
  have ha_ge : 2 ≤ a := by
    by_contra ha1
    have : a ≤ 1 := by omega
    nlinarith
  by_cases ha3 : 3 ≤ a
  · left
    have h1 : 3 * (r - 2) ≤ a * (r - 2) := Nat.mul_le_mul_right (r - 2) ha3
    omega
  · have ha2 : a = 2 := by omega
    by_cases hr4 : 4 ≤ r
    · left
      rw [ha2]; omega
    · have hr3' : r = 3 := by omega
      have hb_even : Even b := by
        rcases hodd with ⟨k, hk⟩
        have h2 : 6 + b = 2 * k := by rw [ha2, hr3'] at hdiv; omega
        exact ⟨k - 3, by omega⟩
      rcases hb_even with ⟨t, ht⟩
      have hb02 : b = 0 ∨ b = 2 := by omega
      rcases hb02 with hb0 | hb2
      · left; rw [ha2, hr3', hb0]; omega
      · right
        rw [ha2, hr3', hb2] at hdiv
        exact ⟨by omega, hr3'⟩

/-- **Theorem 1 (Full Reduction of Beierle–Beyne Conjecture 5.1):**
For EVERY prime `p`, EVERY `n ≥ 1`, and EVERY `1 ≤ d ≤ p^n - 1` with
`d ≢ 1, 2, ⌊(p + 1) / 2⌋ (mod p - 1)`, `d` violates Stickelberger's degree bound
via an explicit repunit witness `e = a * (p^n - 1) / (p - 1)`. -/
theorem conjecture51_not_two_mod {p n d : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ n - 1)
    (hnot1 : d % (p - 1) ≠ 1 % (p - 1))
    (hnot2 : d % (p - 1) ≠ 2 % (p - 1))
    (hnothalf : d % (p - 1) ≠ ((p + 1) / 2) % (p - 1)) :
    ViolatesStickelberger p n d := by
  -- For p = 2 or p = 3, the hypotheses are vacuous!
  by_cases hp2 : p = 2
  · subst hp2; simp [Nat.mod_one] at hnot1
  by_cases hp3 : p = 3
  · subst hp3
    have hmod : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · exfalso; exact hnot2 (by simpa using h0)
    · exfalso; exact hnot1 (by simpa using h1)
  have hp5 : 5 ≤ p := by
    have hge := hp.two_le
    have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hp
    omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  set r := d % (p - 1)
  have hr_lt : r < p - 1 := Nat.mod_lt d (by omega)
  have hnot1' : r ≠ 1 := by
    intro hr1; exact hnot1 (by rw [Nat.mod_eq_of_lt (by omega : 1 < p - 1)]; exact hr1)
  have hnot2' : r ≠ 2 := by
    intro hr2; exact hnot2 (by rw [Nat.mod_eq_of_lt (by omega : 2 < p - 1)]; exact hr2)
  have hhalf_lt : (p + 1) / 2 < p - 1 := by omega
  have hnothalf' : r ≠ (p + 1) / 2 := by
    intro hrh; exact hnothalf (by rw [Nat.mod_eq_of_lt hhalf_lt]; exact hrh)
  -- Repunit R = (p^n - 1) / (p - 1)
  set R := (p ^ n - 1) / (p - 1)
  have hR_dvd : p - 1 ∣ p ^ n - 1 := by simpa using Nat.sub_dvd_pow_sub_pow p 1 n
  have hR_mul : (p - 1) * R = p ^ n - 1 := Nat.mul_div_cancel' hR_dvd
  have hR_pos : 1 ≤ R := by
    have hpn : 2 ≤ p ^ n := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hn)
    have hqm1 : p - 1 ≤ p ^ n - 1 := by
      have : p ≤ p ^ n := by simpa using Nat.pow_le_pow_right hp.pos hn
      omega
    nlinarith
  have hR_le : R ≤ p ^ n - 1 := by nlinarith
  -- Helper: (a * R) * d ≡ (a * r) * R [MOD p^n - 1]
  have hmod_rep : ∀ a : ℕ, (a * R) * d ≡ (a * r) * R [MOD p ^ n - 1] := by
    intro a
    have hd_eq : d = r + (p - 1) * (d / (p - 1)) := by
      have := (Nat.mod_add_div d (p - 1)).symm
      simpa [r] using this
    have hcalc : (a * R) * d = (a * r) * R + (a * (d / (p - 1))) * (p ^ n - 1) := by
      conv_lhs => rw [hd_eq]
      rw [← hR_mul]; ring
    rw [hcalc]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (p ^ n - 1) (a * (d / (p - 1))))).add_left ((a * r) * R)
  -- Case 1: r = 0
  by_cases hr0 : r = 0
  · refine ⟨R, hR_pos, hR_le, ?_⟩
    have hstar : starOp p n R d = p ^ n - 1 := by
      apply starOp_eq_of_modEq hp.two_le hn hR_pos hd1 (by nlinarith) le_rfl
      have h1 := hmod_rep 1
      rw [one_mul, one_mul, hr0, zero_mul] at h1
      exact h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
    have hdig_e : digitSum p R = n := by
      simpa [one_mul] using digitSum_repunit hp.two_le n 1 (by omega)
    rw [hstar, digitSum_pow_pred hp.two_le n, hdig_e]
    have h1 : n * 2 < n * (p - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  -- Case 2: (p + 3) / 2 ≤ r ≤ p - 2
  by_cases hrlarge : (p + 3) / 2 ≤ r
  · refine ⟨R, hR_pos, hR_le, ?_⟩
    have hr_pos : 1 ≤ r := by omega
    have hrR_pos : 1 ≤ r * R := Nat.mul_pos hr_pos hR_pos
    have hrR_le : r * R ≤ p ^ n - 1 := by
      rw [← hR_mul]
      exact Nat.mul_le_mul_right R (le_of_lt hr_lt)
    have hstar : starOp p n R d = r * R := by
      apply starOp_eq_of_modEq hp.two_le hn hR_pos hd1 hrR_pos hrR_le
      simpa [one_mul] using hmod_rep 1
    have hdig_e : digitSum p R = n := by
      simpa [one_mul] using digitSum_repunit hp.two_le n 1 (by omega)
    have hdig_ed : digitSum p (r * R) = n * r :=
      digitSum_repunit hp.two_le n r (by omega)
    rw [hstar, hdig_ed, hdig_e]
    have h2r : p + 3 ≤ 2 * r := by
      rcases hodd with ⟨k, hk⟩; omega
    have h1 : n * (p + 3) ≤ n * (2 * r) := Nat.mul_le_mul_left n h2r
    have h2 : 2 * (n * r) = n * (2 * r) := by ring
    have h3 : 2 * n + n * (p - 1) = n * (p + 1) := by zify [(by omega : 1 ≤ p)]; ring
    have h4 : n * (p + 1) < n * (p + 3) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  -- Case 3: 3 ≤ r ≤ (p - 1) / 2
  · have hr3 : 3 ≤ r := by omega
    have h2r_le : 2 * r ≤ p - 1 := by
      rcases hodd with ⟨k, hk⟩; omega
    set a := (p - 1) / r
    set b := (p - 1) % r
    have hdiv : a * r + b = p - 1 := by
      simpa [a, b, mul_comm] using Nat.div_add_mod (p - 1) r
    have ha_pos : 1 ≤ a := by
      by_contra ha0
      have : a = 0 := Nat.eq_zero_of_not_pos ha0
      have hb_lt : b < r := Nat.mod_lt (p - 1) (by omega)
      nlinarith
    have ha_lt : a < p - 1 := by nlinarith
    have haR_pos : 1 ≤ a * R := by nlinarith
    have haR_le : a * R ≤ p ^ n - 1 := by
      rw [← hR_mul]
      exact Nat.mul_le_mul_right R (le_of_lt ha_lt)
    have har_pos : 1 ≤ a * r := by nlinarith
    have har_le : a * r ≤ p - 1 := by omega
    have harR_pos : 1 ≤ (a * r) * R := by nlinarith
    have harR_le : (a * r) * R ≤ p ^ n - 1 := by
      rw [← hR_mul]
      exact Nat.mul_le_mul_right R har_le
    refine ⟨a * R, haR_pos, haR_le, ?_⟩
    have hstar : starOp p n (a * R) d = (a * r) * R :=
      starOp_eq_of_modEq hp.two_le hn haR_pos hd1 harR_pos harR_le (hmod_rep a)
    have hdig_e : digitSum p (a * R) = n * a :=
      digitSum_repunit hp.two_le n a (by omega)
    have hdig_ed : digitSum p ((a * r) * R) = n * (a * r) := by
      by_cases htop : a * r = p - 1
      · rw [htop, hR_mul, digitSum_pow_pred hp.two_le n]
      · exact digitSum_repunit hp.two_le n (a * r) (by omega)
    rw [hstar, hdig_ed, hdig_e]
    -- Apply Remark 5.2 obstruction lemma: since p is prime, p ≠ 9!
    have hobs := beierle_beyne_remark52_unique_obstruction hodd hp5 hr3 h2r_le
    have hne9 : p ≠ 9 := by
      intro h9; subst h9; norm_num at hp
    have hgt : a * (r - 2) > b := by
      rcases hobs with h | ⟨h9, _⟩
      · exact h
      · exact absurd h9 hne9
    have hlin : 2 * (a * r) > 2 * a + (p - 1) := by
      have har2 : a * (r - 2) + 2 * a = a * r := by
        zify [(by omega : 2 ≤ r)]; ring
      omega
    nlinarith

/-- **Theorem 1 (Complete `n = 2` Case of Beierle–Beyne Conjecture 5.1):**
For EVERY prime `p` and EVERY `1 ≤ d ≤ p^2 - 1` with
`d ≢ 1, ⌊(p + 1) / 2⌋ (mod p - 1)` and `s_p(d) ≠ 2`, `d` violates Stickelberger's bound. -/
theorem conjecture51_n2 {p d : ℕ} (hp : p.Prime)
    (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ 2 - 1)
    (hnot1 : d % (p - 1) ≠ 1 % (p - 1))
    (hnothalf : d % (p - 1) ≠ ((p + 1) / 2) % (p - 1))
    (hs_ne2 : digitSum p d ≠ 2) :
    ViolatesStickelberger p 2 d := by
  by_cases hnot2 : d % (p - 1) ≠ 2 % (p - 1)
  · exact conjecture51_not_two_mod hp (by omega) hd1 hd2 hnot1 hnot2 hnothalf
  · push Not at hnot2
    by_cases hp2 : p = 2
    · subst hp2; simp [Nat.mod_one] at hnot1
    by_cases hp3 : p = 3
    · subst hp3
      have hhalf : ((3 + 1) / 2) % (3 - 1) = 0 := by norm_num
      have htwo : 2 % (3 - 1) = 0 := by norm_num
      exfalso; exact hnothalf (hnot2.trans (htwo.trans hhalf.symm))
    have hp5 : 5 ≤ p := by
      have hge := hp.two_le
      have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hp
      omega
    -- Now d ≡ 2 (mod p - 1), so s_p(d) ≡ 2 (mod p - 1).
    have hmod_s : digitSum p d % (p - 1) = 2 := by
      have h1 : digitSum p d ≡ d [MOD p - 1] := digitSum_modEq hp.two_le d
      rw [Nat.ModEq] at h1
      rw [h1, hnot2, Nat.mod_eq_of_lt (by omega : 2 < p - 1)]
    have hs_ge : p + 1 ≤ digitSum p d := by
      have hdiv : digitSum p d = (digitSum p d) % (p - 1) + (p - 1) * (digitSum p d / (p - 1)) :=
        (Nat.mod_add_div _ _).symm
      have hq_pos : 1 ≤ digitSum p d / (p - 1) := by
        by_contra hq0
        have : digitSum p d / (p - 1) = 0 := Nat.eq_zero_of_not_pos hq0
        rw [this, mul_zero, add_zero, hmod_s] at hdiv
        exact hs_ne2 hdiv
      have : (p - 1) * 1 ≤ (p - 1) * (digitSum p d / (p - 1)) :=
        Nat.mul_le_mul_left (p - 1) hq_pos
      omega
    exact violatesStickelberger_of_digitSum_large hp.two_le (by omega) hd1 hd2 (by omega)

end DembowskiOstromPlanar

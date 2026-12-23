import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Basic Definitions for Beierle–Beyne's Digit-Sum Conjecture and Planar Monomials

This module provides:
1. Base-`p` digit sum `digitSum p x` with complete, self-contained algebraic identities
   (block decomposition, complement sums, `p`-adic valuation shifts, modulo `p - 1` invariance).
2. The commutative monoid operation `starOp p n e d = e ⋆ d` on `{0, …, p^n - 1}`
   from Beierle–Beyne (*Combinatorial Theory* 2025) and the Stickelberger violation predicate
   `ViolatesStickelberger p n d`.
3. Cyclic `p`-shift invariance of `ViolatesStickelberger`.
4. Definition of `IsPlanar`, characteristic-2 impossibility, subfield restriction,
   elementary elimination of `d = 1` and `d = (p + 1) / 2` over `F_p` (`p ≥ 5`),
   and complete characterization of planar Dembowski–Ostrom monomials `X^{p^i + p^j}`.
-/

namespace DembowskiOstromPlanar

/-! ## Section 1: Base-`p` Digit Sum -/

/-- Sum of the base-`p` digits of `x : ℕ` (for `p ≥ 2`; returns `0` for `p < 2`). -/
def digitSum (p : ℕ) (x : ℕ) : ℕ :=
  if hp : 2 ≤ p then
    if hx : x = 0 then 0
    else x % p + digitSum p (x / p)
  else 0
termination_by x
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hx) hp

@[simp]
lemma digitSum_zero (p : ℕ) : digitSum p 0 = 0 := by
  unfold digitSum
  split_ifs <;> rfl

lemma digitSum_eq {p x : ℕ} (hp : 2 ≤ p) (hx : x ≠ 0) :
    digitSum p x = x % p + digitSum p (x / p) := by
  conv_lhs => unfold digitSum
  simp [hp, hx]

lemma digitSum_lt {p x : ℕ} (hp : 2 ≤ p) (hx : x < p) : digitSum p x = x := by
  by_cases h0 : x = 0
  · subst h0; simp
  · rw [digitSum_eq hp h0, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx, digitSum_zero, add_zero]

lemma digitSum_one {p : ℕ} (hp : 2 ≤ p) : digitSum p 1 = 1 :=
  digitSum_lt hp (by omega)

lemma digitSum_add_mul {p a b : ℕ} (hp : 2 ≤ p) (ha : a < p) :
    digitSum p (a + p * b) = a + digitSum p b := by
  by_cases h0 : a + p * b = 0
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by nlinarith
    subst ha0; subst hb0; simp
  · rw [digitSum_eq hp h0]
    have hmod : (a + p * b) % p = a := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have hdiv : (a + p * b) / p = b := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
    rw [hmod, hdiv]

lemma digitSum_add_mul_right {p a b : ℕ} (hp : 2 ≤ p) (ha : a < p) :
    digitSum p (a + b * p) = a + digitSum p b := by
  rw [mul_comm b p, digitSum_add_mul hp ha]

lemma digitSum_mul_p {p x : ℕ} (hp : 2 ≤ p) : digitSum p (p * x) = digitSum p x := by
  simpa using digitSum_add_mul (a := 0) (b := x) hp (by omega)

lemma digitSum_mul_p_right {p x : ℕ} (hp : 2 ≤ p) : digitSum p (x * p) = digitSum p x := by
  rw [mul_comm, digitSum_mul_p hp]

lemma digitSum_add_mul_pow {p : ℕ} (hp : 2 ≤ p) :
    ∀ r a b : ℕ, a < p ^ r → digitSum p (a + p ^ r * b) = digitSum p a + digitSum p b
  | 0, a, b, ha => by
      have ha0 : a = 0 := by simpa using ha
      subst ha0; simp
  | r + 1, a, b, ha => by
      have hp0 : 0 < p := by omega
      have hrem : a % p < p := Nat.mod_lt a hp0
      have hdiv : a / p < p ^ r := by
        rw [Nat.div_lt_iff_lt_mul hp0]
        simpa [pow_succ, mul_comm] using ha
      have ha_eq : a = a % p + p * (a / p) := (Nat.mod_add_div a p).symm
      have h1 : a + p ^ (r + 1) * b = a % p + p * (a / p + p ^ r * b) := by
        rw [pow_succ']
        calc a + p * p ^ r * b = (a % p + p * (a / p)) + p * (p ^ r * b) := by
              rw [← ha_eq]; ring
          _ = a % p + p * (a / p + p ^ r * b) := by ring
      rw [h1, digitSum_add_mul hp hrem, digitSum_add_mul_pow hp r (a / p) b hdiv]
      conv_rhs => rw [ha_eq, digitSum_add_mul hp hrem]
      ring

lemma digitSum_mul_pow {p : ℕ} (hp : 2 ≤ p) (k x : ℕ) :
    digitSum p (p ^ k * x) = digitSum p x := by
  have h0 : (0 : ℕ) < p ^ k := pow_pos (by omega) k
  simpa using digitSum_add_mul_pow hp k 0 x h0

lemma digitSum_mul_pow_right {p : ℕ} (hp : 2 ≤ p) (x k : ℕ) :
    digitSum p (x * p ^ k) = digitSum p x := by
  rw [mul_comm, digitSum_mul_pow hp k x]

lemma digitSum_pow {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : digitSum p (p ^ k) = 1 := by
  simpa [digitSum_one hp] using digitSum_mul_pow hp k 1

lemma digitSum_pow_pred {p : ℕ} (hp : 2 ≤ p) :
    ∀ r : ℕ, digitSum p (p ^ r - 1) = r * (p - 1)
  | 0 => by simp
  | r + 1 => by
      have hpr : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
      have hEq : p ^ (r + 1) - 1 = (p - 1) + p * (p ^ r - 1) := by
        rw [pow_succ']
        zify [hpr, (by omega : 1 ≤ p), (by nlinarith : 1 ≤ p * p ^ r)]
        ring
      rw [hEq, digitSum_add_mul hp (by omega), digitSum_pow_pred hp r]
      ring

lemma digitSum_add_sub_pow_pred {p : ℕ} (hp : 2 ≤ p) :
    ∀ r x : ℕ, x < p ^ r → digitSum p x + digitSum p (p ^ r - 1 - x) = r * (p - 1)
  | 0, x, hx => by
      have hx0 : x = 0 := by simpa using hx
      subst hx0; simp
  | r + 1, x, hx => by
      have hp0 : 0 < p := by omega
      have hpr : 1 ≤ p ^ r := Nat.one_le_pow r p hp0
      have hrem : x % p < p := Nat.mod_lt x hp0
      have hdiv : x / p < p ^ r := by
        rw [Nat.div_lt_iff_lt_mul hp0]
        simpa [pow_succ, mul_comm] using hx
      have hx_eq : x = x % p + p * (x / p) := (Nat.mod_add_div x p).symm
      have hcomp_eq : p ^ (r + 1) - 1 - x = (p - 1 - x % p) + p * (p ^ r - 1 - x / p) := by
        have h1 : x % p ≤ p - 1 := by omega
        have h2 : x / p ≤ p ^ r - 1 := by omega
        have h3 : x ≤ p ^ (r + 1) - 1 := by omega
        have h4 : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p hp0
        zify [h1, h2, h3, h4, hpr, (by omega : 1 ≤ p)]
        have hxz : (x : ℤ) = (x % p : ℤ) + (p : ℤ) * (x / p : ℤ) := by exact_mod_cast hx_eq
        rw [pow_succ', Nat.cast_mul, hxz]
        ring
      rw [hcomp_eq, digitSum_add_mul hp (by omega)]
      conv_lhs => rw [hx_eq, digitSum_add_mul hp hrem]
      have ih := digitSum_add_sub_pow_pred hp r (x / p) hdiv
      have h1 : x % p ≤ p - 1 := by omega
      have h2 : 1 ≤ p := by omega
      omega

lemma digitSum_le_mul_pred {p : ℕ} (hp : 2 ≤ p) (r x : ℕ) (hx : x < p ^ r) :
    digitSum p x ≤ r * (p - 1) := by
  have h := digitSum_add_sub_pow_pred hp r x hx
  omega

lemma digitSum_sub_one_of_not_dvd {p x : ℕ} (hp : 2 ≤ p) (hx : 1 ≤ x) (hdvd : ¬ p ∣ x) :
    digitSum p (x - 1) + 1 = digitSum p x := by
  have hmod_pos : 1 ≤ x % p := by
    have : x % p ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
    omega
  have hmod_lt : x % p < p := Nat.mod_lt x (by omega)
  have hx_eq : x = x % p + p * (x / p) := (Nat.mod_add_div x p).symm
  have hxm1 : x - 1 = (x % p - 1) + p * (x / p) := by omega
  rw [hxm1, digitSum_add_mul hp (by omega)]
  conv_rhs => rw [hx_eq, digitSum_add_mul hp hmod_lt]
  omega

lemma digitSum_add_sub_pow_of_not_dvd {p r x : ℕ} (hp : 2 ≤ p)
    (hx1 : 1 ≤ x) (hxr : x < p ^ r) (hdvd : ¬ p ∣ x) :
    digitSum p x + digitSum p (p ^ r - x) = r * (p - 1) + 1 := by
  have h1 : p ^ r - x = p ^ r - 1 - (x - 1) := by omega
  have h2 : x - 1 < p ^ r := by omega
  have h3 := digitSum_add_sub_pow_pred hp r (x - 1) h2
  have h4 := digitSum_sub_one_of_not_dvd hp hx1 hdvd
  rw [h1]; omega

lemma digitSum_add_sub_pow_general {p r v t' : ℕ} (hp : 2 ≤ p)
    (hvr : v < r) (ht1 : 1 ≤ t') (htr : t' < p ^ (r - v)) (hdvd : ¬ p ∣ t') :
    digitSum p (p ^ v * t') + digitSum p (p ^ r - p ^ v * t') = (r - v) * (p - 1) + 1 := by
  have hpr : p ^ r = p ^ v * p ^ (r - v) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hvr)]
  have hsub : p ^ r - p ^ v * t' = p ^ v * (p ^ (r - v) - t') := by
    rw [hpr, ← Nat.mul_sub_left_distrib]
  rw [hsub, digitSum_mul_pow hp v t', digitSum_mul_pow hp v (p ^ (r - v) - t')]
  exact digitSum_add_sub_pow_of_not_dvd hp ht1 htr hdvd

lemma digitSum_add_sub_pow_add_one {p r x : ℕ} (hp : 2 ≤ p)
    (hr : 1 ≤ r) (hx1 : 1 ≤ x) (hxr : x < p ^ r)
    (hm0 : x % p ≠ 0) (hm1 : x % p ≠ 1) :
    digitSum p x + digitSum p (p ^ r + 1 - x) = r * (p - 1) + 2 := by
  have hp0 : 0 < p := by omega
  have ha_ge : 2 ≤ x % p := by omega
  have ha_lt : x % p < p := Nat.mod_lt x hp0
  have hpr : p ^ r = p * p ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  have hdiv : x / p < p ^ (r - 1) := by
    rw [Nat.div_lt_iff_lt_mul hp0]
    simpa [mul_comm, ← hpr] using hxr
  have hpr1 : 1 ≤ p ^ (r - 1) := Nat.one_le_pow (r - 1) p hp0
  have hx_eq : x = x % p + p * (x / p) := (Nat.mod_add_div x p).symm
  have hcomp_eq : p ^ r + 1 - x = (p + 1 - x % p) + p * (p ^ (r - 1) - 1 - x / p) := by
    have h1 : x % p ≤ p + 1 := by omega
    have h2 : x / p ≤ p ^ (r - 1) - 1 := by omega
    have h3 : x ≤ p ^ r + 1 := by omega
    zify [h1, h2, h3, hpr1]
    have hxz : (x : ℤ) = (x % p : ℤ) + (p : ℤ) * (x / p : ℤ) := by exact_mod_cast hx_eq
    have hprz : (p ^ r : ℤ) = (p : ℤ) * (p ^ (r - 1) : ℤ) := by exact_mod_cast hpr
    rw [hxz, hprz]; ring
  rw [hcomp_eq, digitSum_add_mul hp (by omega)]
  conv_lhs => rw [hx_eq, digitSum_add_mul hp ha_lt]
  have ih := digitSum_add_sub_pow_pred hp (r - 1) (x / p) hdiv
  have hr_eq : (r - 1) * (p - 1) + (p - 1) = r * (p - 1) := by
    calc (r - 1) * (p - 1) + (p - 1) = ((r - 1) + 1) * (p - 1) := by ring
      _ = r * (p - 1) := by rw [Nat.sub_add_cancel hr]
  omega

lemma digitSum_modEq {p : ℕ} (hp : 2 ≤ p) : ∀ x : ℕ, digitSum p x ≡ x [MOD p - 1] := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · rw [digitSum_eq hp hx]
      have hlt : x / p < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) hp
      have h1 := ih (x / p) hlt
      have hp1' : p * (x / p) ≡ x / p [MOD p - 1] := by
        have hsub : p = (p - 1) + 1 := by omega
        conv_lhs => rw [hsub, add_mul, one_mul]
        exact Nat.ModEq.add_right (x / p) (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (p - 1) (x / p)))
      have hsum : x % p + digitSum p (x / p) ≡ x % p + p * (x / p) [MOD p - 1] :=
        Nat.ModEq.add_left (x % p) (h1.trans hp1'.symm)
      simpa [Nat.mod_add_div] using hsum

lemma digitSum_eq_sum_digits {p : ℕ} (hp : 2 ≤ p) :
    ∀ n x : ℕ, x < p ^ n → digitSum p x = ∑ i ∈ Finset.range n, (x / p ^ i) % p
  | 0, x, hx => by
      have hx0 : x = 0 := by simpa using hx
      subst hx0; simp
  | n + 1, x, hx => by
      have hp0 : 0 < p := by omega
      have hdiv : x / p < p ^ n := by
        rw [Nat.div_lt_iff_lt_mul hp0]
        simpa [pow_succ, mul_comm] using hx
      have hx_eq : x = x % p + p * (x / p) := (Nat.mod_add_div x p).symm
      conv_lhs => rw [hx_eq, digitSum_add_mul hp (Nat.mod_lt x hp0)]
      rw [digitSum_eq_sum_digits hp n (x / p) hdiv, Finset.sum_range_succ']
      simp [pow_succ', Nat.div_div_eq_div_mul, add_comm]

/-- Helper for 3-digit base-`p` sums. -/
lemma digitSum_blocks3 {p d0 d1 d2 : ℕ} (hp : 2 ≤ p)
    (h0 : d0 < p) (h1 : d1 < p) (h2 : d2 < p) :
    digitSum p (d0 + d1 * p + d2 * p ^ 2) = d0 + d1 + d2 := by
  have hEq : d0 + d1 * p + d2 * p ^ 2 = d0 + p * (d1 + p * d2) := by ring
  rw [hEq, digitSum_add_mul hp h0, digitSum_add_mul hp h1, digitSum_lt hp h2]
  ring

/-- Helper for 6-block base-`P` sums (`P = p^r`). -/
lemma digitSum_blocks6 {p r b0 b1 b2 b3 b4 b5 : ℕ} (hp : 2 ≤ p)
    (h0 : b0 < p ^ r) (h1 : b1 < p ^ r) (h2 : b2 < p ^ r)
    (h3 : b3 < p ^ r) (h4 : b4 < p ^ r) (h5 : b5 < p ^ r) :
    digitSum p (b0 + b1 * p ^ r + b2 * (p ^ r) ^ 2 + b3 * (p ^ r) ^ 3 +
      b4 * (p ^ r) ^ 4 + b5 * (p ^ r) ^ 5) =
    digitSum p b0 + digitSum p b1 + digitSum p b2 +
      digitSum p b3 + digitSum p b4 + digitSum p b5 := by
  set P := p ^ r
  have hEq : b0 + b1 * P + b2 * P ^ 2 + b3 * P ^ 3 + b4 * P ^ 4 + b5 * P ^ 5 =
      b0 + P * (b1 + P * (b2 + P * (b3 + P * (b4 + P * b5)))) := by ring
  rw [hEq,
      digitSum_add_mul_pow hp r b0 _ h0,
      digitSum_add_mul_pow hp r b1 _ h1,
      digitSum_add_mul_pow hp r b2 _ h2,
      digitSum_add_mul_pow hp r b3 _ h3,
      digitSum_add_mul_pow hp r b4 _ h4]
  ring

/-- Helper for 12-digit base-`p` sums. -/
lemma digitSum_blocks12 {p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ} (hp : 2 ≤ p)
    (h0 : a0 < p) (h1 : a1 < p) (h2 : a2 < p) (h3 : a3 < p)
    (h4 : a4 < p) (h5 : a5 < p) (h6 : a6 < p) (h7 : a7 < p)
    (h8 : a8 < p) (h9 : a9 < p) (h10 : a10 < p) (h11 : a11 < p) :
    digitSum p (a0 + a1 * p + a2 * p ^ 2 + a3 * p ^ 3 + a4 * p ^ 4 + a5 * p ^ 5 +
      a6 * p ^ 6 + a7 * p ^ 7 + a8 * p ^ 8 + a9 * p ^ 9 + a10 * p ^ 10 + a11 * p ^ 11) =
    a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 := by
  have hEq : a0 + a1 * p + a2 * p ^ 2 + a3 * p ^ 3 + a4 * p ^ 4 + a5 * p ^ 5 +
      a6 * p ^ 6 + a7 * p ^ 7 + a8 * p ^ 8 + a9 * p ^ 9 + a10 * p ^ 10 + a11 * p ^ 11 =
      a0 + p * (a1 + p * (a2 + p * (a3 + p * (a4 + p * (a5 + p * (a6 + p * (a7 +
        p * (a8 + p * (a9 + p * (a10 + p * a11)))))))))) := by ring
  rw [hEq,
      digitSum_add_mul hp h0, digitSum_add_mul hp h1, digitSum_add_mul hp h2,
      digitSum_add_mul hp h3, digitSum_add_mul hp h4, digitSum_add_mul hp h5,
      digitSum_add_mul hp h6, digitSum_add_mul hp h7, digitSum_add_mul hp h8,
      digitSum_add_mul hp h9, digitSum_add_mul hp h10, digitSum_lt hp h11]
  ring

lemma digitSum_repunit {p : ℕ} (hp : 2 ≤ p) :
    ∀ n a : ℕ, a < p → digitSum p (a * ((p ^ n - 1) / (p - 1))) = n * a
  | 0, a, _ => by simp
  | n + 1, a, ha => by
      have hp1 : 1 ≤ p - 1 := by omega
      have hdvd : p - 1 ∣ p ^ n - 1 := by
        simpa using Nat.sub_dvd_pow_sub_pow p 1 n
      have hgeom : (p ^ (n + 1) - 1) / (p - 1) = 1 + p * ((p ^ n - 1) / (p - 1)) := by
        have hmul : (p - 1) * (1 + p * ((p ^ n - 1) / (p - 1))) = p ^ (n + 1) - 1 := by
          have h1 : (p - 1) * ((p ^ n - 1) / (p - 1)) = p ^ n - 1 :=
            Nat.mul_div_cancel' hdvd
          have hpn : 1 ≤ p ^ n := Nat.one_le_pow n p (by omega)
          calc (p - 1) * (1 + p * ((p ^ n - 1) / (p - 1)))
              = (p - 1) + p * ((p - 1) * ((p ^ n - 1) / (p - 1))) := by ring
            _ = (p - 1) + p * (p ^ n - 1) := by rw [h1]
            _ = p ^ (n + 1) - 1 := by
                rw [pow_succ']
                zify [hpn, (by omega : 1 ≤ p), (by nlinarith : 1 ≤ p * p ^ n)]
                ring
        exact (Nat.div_eq_of_eq_mul_right (by omega) hmul.symm)
      rw [hgeom, mul_add, mul_one, ← mul_assoc, mul_comm a p, mul_assoc,
          digitSum_add_mul hp ha, digitSum_repunit hp n a ha]
      ring

/-! ## Section 2: The `⋆` Monoid Operation and Stickelberger Violation Predicate -/

/-- Beierle–Beyne's commutative monoid product `e ⋆ d` on `{0, …, p^n - 1}`. -/
def starOp (p n e d : ℕ) : ℕ :=
  if e = 0 ∨ d = 0 then 0
  else
    let qm1 := p ^ n - 1
    let r := (e * d) % qm1
    if r = 0 then qm1 else r

/-- `d` violates Beierle–Beyne's Stickelberger degree bound over `F_{p^n}` if there exists
`1 ≤ e ≤ p^n - 1` with `s_p(e ⋆ d) - s_p(e) > n (p - 1) / 2`. -/
def ViolatesStickelberger (p n d : ℕ) : Prop :=
  ∃ e : ℕ, 1 ≤ e ∧ e ≤ p ^ n - 1 ∧
    2 * digitSum p (starOp p n e d) > 2 * digitSum p e + n * (p - 1)

lemma starOp_pos_and_le {p n e d : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) (he : 1 ≤ e) (hd : 1 ≤ d) :
    1 ≤ starOp p n e d ∧ starOp p n e d ≤ p ^ n - 1 := by
  have hqm1 : 1 ≤ p ^ n - 1 := by
    have : 2 ≤ p ^ n := by
      calc 2 ≤ p := hp
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  unfold starOp
  have hne : ¬ (e = 0 ∨ d = 0) := by omega
  simp only [hne, ↓reduceIte]
  split_ifs with hr
  · exact ⟨hqm1, le_rfl⟩
  · exact ⟨by omega, le_of_lt (Nat.mod_lt _ (by omega))⟩

lemma starOp_modEq {p n e d : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) (he : 1 ≤ e) (hd : 1 ≤ d) :
    starOp p n e d ≡ e * d [MOD p ^ n - 1] := by
  have hqm1 : 0 < p ^ n - 1 := by
    have : 2 ≤ p ^ n := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega) hn)
    omega
  unfold starOp
  have hne : ¬ (e = 0 ∨ d = 0) := by omega
  simp only [hne, ↓reduceIte]
  split_ifs with hr
  · rw [Nat.ModEq, Nat.mod_self, hr]
  · exact Nat.mod_modEq (e * d) (p ^ n - 1)

lemma starOp_eq_of_modEq {p n e d r : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (he : 1 ≤ e) (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hr2 : r ≤ p ^ n - 1)
    (hmod : e * d ≡ r [MOD p ^ n - 1]) :
    starOp p n e d = r := by
  have hqm1 : 0 < p ^ n - 1 := by
    have : 2 ≤ p ^ n := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega) hn)
    omega
  unfold starOp
  have hne : ¬ (e = 0 ∨ d = 0) := by omega
  simp only [hne, ↓reduceIte]
  rw [show (e * d) % (p ^ n - 1) = r % (p ^ n - 1) from hmod]
  by_cases htop : r = p ^ n - 1
  · subst htop; simp
  · have hlt : r < p ^ n - 1 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    simp [show r ≠ 0 by omega]

lemma starOp_eq_of_int_modEq {p n e d r : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (he : 1 ≤ e) (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hr2 : r ≤ p ^ n - 1)
    (hmod : (e : ℤ) * (d : ℤ) ≡ (r : ℤ) [ZMOD ((p ^ n - 1 : ℕ) : ℤ)]) :
    starOp p n e d = r := by
  apply starOp_eq_of_modEq hp hn he hd hr1 hr2
  rw [← Int.natCast_modEq_iff]
  simpa [Nat.cast_mul] using hmod

lemma starOp_one_left {p n d : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ n - 1) :
    starOp p n 1 d = d := by
  apply starOp_eq_of_modEq hp hn le_rfl hd1 hd1 hd2
  simp [Nat.ModEq]

lemma starOp_comm (p n e d : ℕ) : starOp p n e d = starOp p n d e := by
  unfold starOp
  by_cases h : e = 0 ∨ d = 0
  · have h' : d = 0 ∨ e = 0 := h.symm
    simp [h, h']
  · have h' : ¬ (d = 0 ∨ e = 0) := fun x => h x.symm
    simp [h, h', mul_comm]

lemma starOp_assoc {p n a b c : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    starOp p n (starOp p n a b) c = starOp p n a (starOp p n b c) := by
  have hab := starOp_pos_and_le hp hn ha hb
  have hbc := starOp_pos_and_le hp hn hb hc
  have hL := starOp_pos_and_le hp hn hab.1 hc
  have hR := starOp_pos_and_le hp hn ha hbc.1
  apply starOp_eq_of_modEq hp hn hab.1 hc hR.1 hR.2
  have h1 : starOp p n a b * c ≡ a * b * c [MOD p ^ n - 1] :=
    (starOp_modEq hp hn ha hb).mul_right c
  have h2 : a * starOp p n b c ≡ a * (b * c) [MOD p ^ n - 1] :=
    (starOp_modEq hp hn hb hc).mul_left a
  have h3 : starOp p n a (starOp p n b c) ≡ a * starOp p n b c [MOD p ^ n - 1] :=
    starOp_modEq hp hn ha hbc.1
  rw [mul_assoc] at h1
  exact h1.trans (h2.symm.trans h3.symm)

lemma digitSum_starOp_mul_p {p n x : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (hx1 : 1 ≤ x) (hx2 : x ≤ p ^ n - 1) :
    digitSum p (starOp p n p x) = digitSum p x := by
  have hpn : 1 ≤ p ^ n := Nat.one_le_pow n p (by omega)
  by_cases htop : x = p ^ n - 1
  · subst htop
    have hstar : starOp p n p (p ^ n - 1) = p ^ n - 1 := by
      apply starOp_eq_of_modEq hp hn (by omega) hx1 hx1 le_rfl
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _) |>.trans
        (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
    rw [hstar]
  · have hxlt : x < p ^ n - 1 := by omega
    have hpm : p ^ n = p * p ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    set q := x / p ^ (n - 1)
    set r := x % p ^ (n - 1)
    have hq_lt : q < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) (n - 1))]
      have : x < p ^ n := by omega
      simpa [mul_comm, ← hpm] using this
    have hr_lt : r < p ^ (n - 1) := Nat.mod_lt x (pow_pos (by omega) (n - 1))
    have hx_decomp : x = r + p ^ (n - 1) * q := by
      have := (Nat.mod_add_div x (p ^ (n - 1))).symm
      simpa [q, r, mul_comm] using this
    set y := q + p * r
    have hy_lt : y < p ^ n := by
      have : r ≤ p ^ (n - 1) - 1 := by omega
      have h1 : 1 ≤ p ^ (n - 1) := Nat.one_le_pow (n - 1) p (by omega)
      nlinarith
    have hy_pos : 1 ≤ y := by
      by_contra hy0
      have hq0 : q = 0 := by omega
      have hr0 : r = 0 := by omega
      have : x = 0 := by rw [hx_decomp, hq0, hr0]; simp
      omega
    have hmod : p * x ≡ y [MOD p ^ n - 1] := by
      have hdiff : p * x = y + q * (p ^ n - 1) := by
        have h1 : p * x = p * r + p ^ n * q := by
          calc p * x = p * (r + p ^ (n - 1) * q) := by rw [hx_decomp]
            _ = p * r + (p * p ^ (n - 1)) * q := by ring
            _ = p * r + p ^ n * q := by rw [← hpm]
        zify [hpn] at h1 ⊢
        linarith
      rw [hdiff]
      simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (p ^ n - 1) q)).add_left y
    have hstar : starOp p n p x = y :=
      starOp_eq_of_modEq hp hn (by omega) hx1 hy_pos (by omega) hmod
    rw [hstar, digitSum_add_mul hp hq_lt]
    conv_rhs => rw [hx_decomp, digitSum_add_mul_pow hp (n - 1) r q hr_lt, digitSum_lt hp hq_lt]
    ring

lemma digitSum_starOp_mul_pow {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ∀ k x : ℕ, 1 ≤ x → x ≤ p ^ n - 1 → digitSum p (starOp p n (p ^ k) x) = digitSum p x
  | 0, x, hx1, hx2 => by
      simp [starOp_one_left hp hn hx1 hx2]
  | k + 1, x, hx1, hx2 => by
      have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      have hstar_pk := starOp_pos_and_le hp hn hpk hx1
      have h1 : starOp p n (p ^ (k + 1)) x = starOp p n p (starOp p n (p ^ k) x) := by
        rw [pow_succ']
        have hR := starOp_pos_and_le hp hn (by omega : 1 ≤ p) hstar_pk.1
        apply starOp_eq_of_modEq hp hn (Nat.one_le_pow (k + 1) p (by omega)) hx1 hR.1 hR.2
        have hm1 : p * (p ^ k * x) ≡ p * starOp p n (p ^ k) x [MOD p ^ n - 1] :=
          (starOp_modEq hp hn hpk hx1).symm.mul_left p
        have hm2 := starOp_modEq hp hn (by omega : 1 ≤ p) hstar_pk.1
        rw [mul_assoc]
        exact hm1.trans hm2.symm
      rw [h1, digitSum_starOp_mul_p hp hn hstar_pk.1 hstar_pk.2,
          digitSum_starOp_mul_pow hp hn k x hx1 hx2]

/-- Cyclic `p`-shift invariance: if `d' ≡ p^k * d [MOD p^n - 1]`, then
`ViolatesStickelberger p n d' → ViolatesStickelberger p n d`. -/
lemma violatesStickelberger_of_p_shift {p n k d d' : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ n - 1) (hd'1 : 1 ≤ d') (hd'2 : d' ≤ p ^ n - 1)
    (hshift : d' ≡ p ^ k * d [MOD p ^ n - 1])
    (hviol : ViolatesStickelberger p n d') :
    ViolatesStickelberger p n d := by
  rcases hviol with ⟨e, he1, he2, hgt⟩
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
  set e' := starOp p n (p ^ k) e
  have he' := starOp_pos_and_le hp hn hpk he1
  have hdig_e : digitSum p e' = digitSum p e :=
    digitSum_starOp_mul_pow hp hn k e he1 he2
  have hed' := starOp_pos_and_le hp hn he1 hd'1
  have hprod : starOp p n e' d = starOp p n e d' := by
    apply starOp_eq_of_modEq hp hn he'.1 hd1 hed'.1 hed'.2
    have h1 : e' * d ≡ (p ^ k * e) * d [MOD p ^ n - 1] :=
      (starOp_modEq hp hn hpk he1).mul_right d
    have h2 : (p ^ k * e) * d = e * (p ^ k * d) := by ring
    have h3 : e * (p ^ k * d) ≡ e * d' [MOD p ^ n - 1] := hshift.symm.mul_left e
    have h4 : e * d' ≡ starOp p n e d' [MOD p ^ n - 1] := (starOp_modEq hp hn he1 hd'1).symm
    exact h1.trans (h2 ▸ h3.trans h4)
  exact ⟨e', he'.1, he'.2, by rw [hprod, hdig_e]; exact hgt⟩

/-- Trivial `e = 1` criterion: if `2 * s_p(d) > n * (p - 1) + 2`, then `d` violates Stickelberger. -/
lemma violatesStickelberger_of_digitSum_large {p n d : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ n - 1)
    (hbig : 2 * digitSum p d > n * (p - 1) + 2) :
    ViolatesStickelberger p n d := by
  have hqm1 : 1 ≤ p ^ n - 1 := by
    have : 2 ≤ p ^ n := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega) hn)
    omega
  refine ⟨1, le_rfl, hqm1, ?_⟩
  rw [starOp_one_left hp hn hd1 hd2, digitSum_one hp]
  omega

/-! ## Section 3: Planar Functions, Subfield Restriction, and Elementary Monomial Facts -/

/-- A function `f : F → F` on a field is *planar* if for every `a ≠ 0`, the derivative
`x ↦ f (x + a) - f x` is bijective on `F`. -/
def IsPlanar {F : Type*} [Field F] (f : F → F) : Prop :=
  ∀ a : F, a ≠ 0 → Function.Bijective (fun x : F => f (x + a) - f x)

/-- No function over a field of characteristic `2` is planar. -/
lemma isPlanar_not_char_two {F : Type*} [Field F] [CharP F 2] (f : F → F) :
    ¬ IsPlanar f := by
  intro hf
  have hbij := hf 1 one_ne_zero
  have heq : f (0 + 1) - f 0 = f (1 + 1) - f 1 := by
    have h2 : (1 : F) + 1 = 0 := by simpa [two_mul] using CharP.cast_eq_zero F 2
    rw [zero_add, h2]
    have hneg : ∀ x : F, -x = x := fun x => by
      have : x + x = 0 := by
        rw [← two_mul]
        have : (2 : F) = 0 := CharP.cast_eq_zero F 2
        rw [this, zero_mul]
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination this)
    rw [sub_eq_add_neg, sub_eq_add_neg, hneg, hneg, add_comm]
  have h01 : (0 : F) = 1 := hbij.1 heq
  exact zero_ne_one h01

/-- No linear monomial `x ↦ x` is planar over any field. -/
lemma isPlanar_not_linear {F : Type*} [Field F] : ¬ IsPlanar (fun x : F => x ^ 1) := by
  intro hf
  have hbij := hf 1 one_ne_zero
  have heq : (0 + 1 : F) ^ 1 - 0 ^ 1 = (1 + 1 : F) ^ 1 - 1 ^ 1 := by ring
  exact zero_ne_one (hbij.1 heq)

/-- If `d₁ ≡ d₂ [MOD p^n - 1]` with `1 ≤ d₁, d₂`, then `x ^ d₁ = x ^ d₂` on `F` of size `p^n`. -/
lemma pow_eq_of_modEq {F : Type*} [Field F] [Fintype F] {q d1 d2 : ℕ}
    (hcard : Fintype.card F = q) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hmod : d1 ≡ d2 [MOD q - 1]) (x : F) :
    x ^ d1 = x ^ d2 := by
  by_cases hx : x = 0
  · subst hx; rw [zero_pow (by omega), zero_pow (by omega)]
  · have hpow : x ^ (q - 1) = 1 := by
      have hcard_units : Fintype.card Fˣ = q - 1 := by
        rw [Fintype.card_units, hcard]
      have hu : (Units.mk0 x hx) ^ (q - 1) = 1 := by
        rw [← hcard_units, pow_card_eq_one]
      exact congrArg Units.val hu
    have hrem : ∀ d : ℕ, x ^ d = x ^ (d % (q - 1)) := fun d => by
      conv_lhs => rw [← Nat.mod_add_div d (q - 1)]
      rw [pow_add, pow_mul, hpow, one_pow, mul_one]
    rw [hrem d1, hrem d2, hmod]

/-- Over a prime field `F` of prime order `p ≥ 5`, `x ↦ x ^ ((p + 1) / 2)` is never planar
(elementary 4-line collision proof via `{0, 1, 2, 3, -1}` — zero Hermite criterion). -/
lemma isPlanar_not_half_prime_field {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hcard : Fintype.card F = p) :
    ¬ IsPlanar (fun x : F => x ^ ((p + 1) / 2)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP F p := by
    have hring : ringChar F = p := by
      have hdiv := CharP.char_is_prime_or_zero F (ringChar F)
      have hcard_dvd : ringChar F ∣ Fintype.card F := by
        simpa using ringChar.dvd (by
          have : (Fintype.card F : F) = 0 := by simp
          exact this)
      rw [hcard] at hcard_dvd
      rcases (Nat.dvd_prime hp).mp hcard_dvd with h1 | heq
      · exfalso
        have : (1 : F) = 0 := by simpa [h1] using (CharP.cast_eq_zero F (ringChar F))
        exact one_ne_zero this
      · exact heq
    rw [← hring]; exact ringChar.charP F
  intro hf
  have hbij := hf 1 one_ne_zero
  set m := (p - 1) / 2
  have hm2 : 2 * m = p - 1 := by
    have hodd := hp.odd_of_ne_two (by omega)
    omega
  have hm1 : (p + 1) / 2 = m + 1 := by omega
  -- For every nonzero x : F, x^m ∈ {1, -1}
  have hchi : ∀ x : F, x ≠ 0 → x ^ m = 1 ∨ x ^ m = -1 := by
    intro x hx
    have hpow : x ^ (p - 1) = 1 := by
      have hu : (Units.mk0 x hx) ^ (p - 1) = 1 := by
        have hc : Fintype.card Fˣ = p - 1 := by rw [Fintype.card_units, hcard]
        rw [← hc, pow_card_eq_one]
      exact congrArg Units.val hu
    have hsq : (x ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hm2, hpow]
    exact sq_eq_one_iff.mp hsq
  have hval : ∀ x : F, x ^ (m + 1) = x ^ m * x := fun x => by rw [pow_succ']
  have h0 : (0 + 1 : F) ^ ((p + 1) / 2) - 0 ^ ((p + 1) / 2) = 1 := by
    rw [zero_add, one_pow, zero_pow (by omega), sub_zero]
  -- Case 1: (-1)^m = 1, i.e. p ≡ 1 (mod 4)
  rcases hchi (-1) (neg_ne_zero.mpr one_ne_zero) with hneg1 | hneg1
  · have hcol : ((-1 : F) + 1) ^ ((p + 1) / 2) - (-1 : F) ^ ((p + 1) / 2) = 1 := by
      rw [neg_add_cancel, zero_pow (by omega), zero_sub, hm1, hval, hneg1, one_mul, neg_neg]
    have h0eq : (0 : F) = -1 := hbij.1 (h0.trans hcol.symm)
    have : (1 : F) = 0 := by linear_combination -h0eq
    exact one_ne_zero this
  -- Case 2: (-1)^m = -1, i.e. p ≡ 3 (mod 4), so p ≥ 7
  · have h_m1 : ((-1 : F) + 1) ^ ((p + 1) / 2) - (-1 : F) ^ ((p + 1) / 2) = -1 := by
      rw [neg_add_cancel, zero_pow (by omega), zero_sub, hm1, hval, hneg1]; ring
    have hne : ∀ k : ℕ, 1 ≤ k → k < p → (k : F) ≠ 0 := by
      intro k hk1 hkp h0k
      have hdvd : p ∣ k := (CharP.cast_eq_zero_iff F p k).mp h0k
      exact Nat.not_dvd_of_pos_of_lt hk1 hkp hdvd
    have h2ne : (2 : F) ≠ 0 := by exact_mod_cast hne 2 (by omega) (by omega)
    have h3ne : (3 : F) ≠ 0 := by exact_mod_cast hne 3 (by omega) (by omega)
    have h4sq : (4 : F) ^ m = 1 := by
      have h4 : (4 : F) = 2 ^ 2 := by norm_num
      rw [h4, ← pow_mul, hm2]
      have hu : (Units.mk0 (2 : F) h2ne) ^ (p - 1) = 1 := by
        have hc : Fintype.card Fˣ = p - 1 := by rw [Fintype.card_units, hcard]
        rw [← hc, pow_card_eq_one]
      exact congrArg Units.val hu
    rcases hchi 2 h2ne with h2 | h2
    · -- g(1) = 2 - 1 = 1 = g(0)
      have hcol : (1 + 1 : F) ^ ((p + 1) / 2) - 1 ^ ((p + 1) / 2) = 1 := by
        rw [show (1 : F) + 1 = 2 by norm_num, hm1, hval, h2, one_mul, one_pow]; ring
      exact zero_ne_one (hbij.1 (h0.trans hcol.symm))
    · rcases hchi 3 h3ne with h3 | h3
      · -- g(3) = 4 - 3 = 1 = g(0)
        have hcol : (3 + 1 : F) ^ ((p + 1) / 2) - 3 ^ ((p + 1) / 2) = 1 := by
          rw [show (3 : F) + 1 = 4 by norm_num, hm1, hval, hval, h4sq, h3]; ring
        have : (0 : F) = 3 := hbij.1 (h0.trans hcol.symm)
        exact h3ne this.symm
      · -- g(2) = -3 - (-2) = -1 = g(-1)
        have hcol : (2 + 1 : F) ^ ((p + 1) / 2) - 2 ^ ((p + 1) / 2) = -1 := by
          rw [show (2 : F) + 1 = 3 by norm_num, hm1, hval, hval, h3, h2]; ring
        have h2eq : (-1 : F) = 2 := hbij.1 (h_m1.trans hcol.symm)
        have : (3 : F) = 0 := by linear_combination -h2eq
        exact h3ne this

/-- Subfield of `F` fixed by `x ↦ x ^ (p ^ m)`: for `m ∣ n` and `|F| = p^n`, it has
exact cardinality `p^m` and inherits planarity of every monomial `x ↦ x^d`. -/
def fixedSubfield (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (m : ℕ) : Subfield F where
  carrier := {x : F | x ^ (p ^ m) = x}
  mul_mem' {a b} ha hb := by simp only [Set.mem_setOf_eq] at *; rw [mul_pow, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    rw [add_pow_char_pow, ha, hb]
  zero_mem' := by
    simp only [Set.mem_setOf_eq]
    exact zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
  neg_mem' {a} ha := by
    simp only [Set.mem_setOf_eq] at *
    by_cases hp2 : p = 2
    · subst hp2
      have hneg : ∀ x : F, -x = x := fun x => by
        have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
        have : x + x = 0 := by rw [← two_mul, h2, zero_mul]
        exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination this)
      rw [hneg, ha]
    · have hodd : Odd (p ^ m) := ((Fact.out : p.Prime).odd_of_ne_two hp2).pow
      rw [hodd.neg_pow, ha]
  inv_mem' {a} ha := by simp only [Set.mem_setOf_eq] at *; rw [inv_pow, ha]

/-- Characteristic of a finite field of cardinality `p^n` (`n ≥ 1`, `p` prime) is `p`. -/
lemma charP_of_card_eq_prime_pow {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hcard : Fintype.card F = p ^ n) :
    CharP F p := by
  have hring : ringChar F = p := by
    have hcard_dvd : ringChar F ∣ Fintype.card F := by
      exact ringChar.dvd (by simp)
    rw [hcard] at hcard_dvd
    have hprime_or : (ringChar F).Prime ∨ ringChar F = 0 := CharP.char_is_prime_or_zero F (ringChar F)
    rcases hprime_or with hpr | h0
    · have hdvd : ringChar F ∣ p := hpr.dvd_of_dvd_pow hcard_dvd
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
      · exact absurd h1 hpr.ne_one
      · exact heq
    · rw [h0, zero_dvd_iff] at hcard_dvd
      exact absurd hcard_dvd (pow_ne_zero n hp.ne_zero)
  rw [← hring]; exact ringChar.charP F

/-- For `m ∣ n` and `|F| = p^n`, `fixedSubfield F p m` has exact cardinality `p^m`. -/
lemma card_fixedSubfield {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p m n : ℕ} [Fact p.Prime] [CharP F p] (hm : 1 ≤ m) (hmn : m ∣ n)
    (hcard : Fintype.card F = p ^ n) :
    Fintype.card (fixedSubfield F p m) = p ^ m := by
  have hp : p.Prime := Fact.out
  have hpm : 2 ≤ p ^ m := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hm)
  have hpm_dvd : p ^ m - 1 ∣ p ^ n - 1 := by
    rcases hmn with ⟨k, rfl⟩
    rw [pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (p ^ m) 1 k
  -- Every root of X^(p^m - 1) - 1 in F^\times gives a nonzero element of fixedSubfield F p m.
  -- Since F^\times is cyclic of order p^n - 1 and (p^m - 1) ∣ (p^n - 1),
  -- there are exactly p^m - 1 elements x ∈ F^\times with x^(p^m - 1) = 1.
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = p ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Fintype.card_units, hcard]
  rcases hpm_dvd with ⟨t, ht⟩
  have ht_pos : 1 ≤ t := by
    have hpn : 2 ≤ p ^ n := by
      have : p ^ m - 1 ≠ 0 := by omega
      rcases hmn with ⟨k, rfl⟩
      have hk : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; simp at ht; omega
      calc 2 ≤ p ^ m := hpm
        _ = (p ^ m) ^ 1 := (pow_one _).symm
        _ ≤ (p ^ m) ^ k := Nat.pow_le_pow_right (by omega) hk
        _ = p ^ (m * k) := (pow_mul p m k).symm
    nlinarith
  -- Construct explicit bijection Fin (p^m - 1) ≃ {x : Fˣ // x ^ (p^m - 1) = 1} via j ↦ g ^ (t * j)
  have hcard_nz : Fintype.card {x : F // x ≠ 0 ∧ x ^ (p ^ m) = x} = p ^ m - 1 := by
    let S := {x : F // x ≠ 0 ∧ x ^ (p ^ m) = x}
    have hbij : Function.Bijective (fun j : Fin (p ^ m - 1) =>
        (⟨(g ^ (t * j.1) : Fˣ).1, (g ^ (t * j.1) : Fˣ).ne_zero, by
          have hpow : (g ^ (t * j.1)) ^ (p ^ m - 1) = 1 := by
            rw [← pow_mul, show t * j.1 * (p ^ m - 1) = ((p ^ m - 1) * t) * j.1 by ring,
                ← ht, ← hord, pow_mul, pow_orderOf_eq_one, one_pow]
          have hv : ((g ^ (t * j.1) : Fˣ) : F) ^ (p ^ m - 1) = 1 := by
            exact_mod_cast congrArg Units.val hpow
          calc ((g ^ (t * j.1) : Fˣ) : F) ^ (p ^ m)
              = ((g ^ (t * j.1) : Fˣ) : F) ^ ((p ^ m - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
            _ = ((g ^ (t * j.1) : Fˣ) : F) ^ (p ^ m - 1) * ((g ^ (t * j.1) : Fˣ) : F) := by rw [pow_succ]
            _ = ((g ^ (t * j.1) : Fˣ) : F) := by rw [hv, one_mul]⟩ : S)) := by
      constructor
      · intro i j hij
        have hu : g ^ (t * i.1) = g ^ (t * j.1) := Units.ext (congrArg Subtype.val hij)
        have hlt_i : t * i.1 < orderOf g := by rw [hord, ht, mul_comm]; exact Nat.mul_lt_mul_of_pos_left i.2 (by omega)
        have hlt_j : t * j.1 < orderOf g := by rw [hord, ht, mul_comm]; exact Nat.mul_lt_mul_of_pos_left j.2 (by omega)
        have heq_mul : t * i.1 = t * j.1 := by
          wlog hle : t * i.1 ≤ t * j.1 generalizing i j
          · exact (this j i hu.symm hlt_j hlt_i (le_of_not_ge hle)).symm
          have hpow1 : g ^ (t * j.1 - t * i.1) = 1 := by
            apply mul_right_cancel (b := g ^ (t * i.1))
            rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hu]
          have hdvd := orderOf_dvd_of_pow_eq_one hpow1
          by_contra hne
          have hpos : 0 < t * j.1 - t * i.1 := by omega
          have hge := Nat.le_of_dvd hpos hdvd
          omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) heq_mul)
      · rintro ⟨x, hx0, hxf⟩
        let u : Fˣ := Units.mk0 x hx0
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
        -- reduce k mod orderOf g to a natural r < p^n - 1
        let r : ℕ := (k % (orderOf g : ℤ)).toNat
        have hr_lt : r < orderOf g := by
          have hpos : (0 : ℤ) < orderOf g := by rw [hord]; omega
          have hnn : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (ne_of_gt hpos)
          have hlt : k % (orderOf g : ℤ) < orderOf g := Int.emod_lt_of_pos k hpos
          omega
        have hgr : g ^ r = u := by
          have hpos : (0 : ℤ) < orderOf g := by rw [hord]; omega
          have hnn : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (ne_of_gt hpos)
          have hrz : (r : ℤ) = k % (orderOf g : ℤ) := Int.toNat_of_nonneg hnn
          rw [← hk, ← zpow_natCast, hrz]
          have hdiv : k = k % (orderOf g : ℤ) + (orderOf g : ℤ) * (k / (orderOf g : ℤ)) :=
            (Int.emod_add_mul_ediv k (orderOf g : ℤ)).symm
          conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
        have hu_pow : u ^ (p ^ m - 1) = 1 := by
          apply Units.ext
          have hv : x ^ (p ^ m - 1) * x = 1 * x := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega), hxf, one_mul]
          exact mul_right_cancel₀ hx0 hv
        have hdvd_ord : orderOf g ∣ r * (p ^ m - 1) := by
          apply orderOf_dvd_of_pow_eq_one
          rw [pow_mul, hgr, hu_pow]
        rw [hord, ht] at hdvd_ord
        have ht_dvd : t ∣ r := by
          rw [mul_comm (p ^ m - 1) t, mul_comm r (p ^ m - 1)] at hdvd_ord
          exact Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd_ord
        rcases ht_dvd with ⟨j, rfl⟩
        have hj_lt : j < p ^ m - 1 := by
          rw [hord, ht, mul_comm] at hr_lt
          exact Nat.lt_of_mul_lt_mul_left hr_lt
        refine ⟨⟨j, hj_lt⟩, Subtype.ext ?_⟩
        simpa [u] using congrArg Units.val hgr
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  -- Now add the zero element 0 ∈ fixedSubfield F p m
  have hsplit : Fintype.card (fixedSubfield F p m) =
      Fintype.card {x : F // x ≠ 0 ∧ x ^ (p ^ m) = x} + 1 := by
    let e : fixedSubfield F p m ≃ Option {x : F // x ≠ 0 ∧ x ^ (p ^ m) = x} :=
      { toFun := fun x => if hx : (x : F) = 0 then none else some ⟨x.1, hx, x.2⟩
        invFun := fun o => match o with
          | none => ⟨0, (fixedSubfield F p m).zero_mem⟩
          | some y => ⟨y.1, y.2.2⟩
        left_inv := fun ⟨x, hx⟩ => by
          by_cases h0 : x = 0
          · subst h0; simp
          · simp [h0]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some y => simp [y.2.1] }
    rw [Fintype.card_congr e, Fintype.card_option]
  rw [hsplit, hcard_nz, Nat.sub_add_cancel (by omega)]

/-- Planarity of a monomial `x ↦ x^d` descends to every subfield `fixedSubfield F p m`. -/
lemma isPlanar_fixedSubfield {F : Type*} [Field F] [Fintype F]
    {p m d : ℕ} [Fact p.Prime] [CharP F p]
    (hf : IsPlanar (fun x : F => x ^ d)) :
    IsPlanar (fun x : fixedSubfield F p m => x ^ d) := by
  intro a ha
  have haF : (a : F) ≠ 0 := fun h => ha (Subtype.ext h)
  have hbijF := hf (a : F) haF
  refine Finite.injective_iff_bijective.mp ?_
  intro x y hxy
  apply Subtype.ext
  apply hbijF.1
  exact congrArg Subtype.val hxy

/-- Complete characterization of planar Dembowski–Ostrom monomials `X^{p^i + p^j}` over `F_{p^n}`
for odd prime `p`: planar if and only if `n / gcd(j - i, n)` is odd (for `i ≤ j`). -/
lemma isPlanar_do_monomial_iff {F : Type*} [Field F] [Fintype F]
    {p n i j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) (hij : i ≤ j) :
    IsPlanar (fun x : F => x ^ (p ^ i + p ^ j)) ↔ Odd (n / Nat.gcd (j - i) n) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP F p := charP_of_card_eq_prime_pow hp hn hcard
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hpn_pos : 2 ≤ p ^ n := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hn)
  -- Helper: (x + a)^(p^i + p^j) - x^(p^i + p^j) - a^(p^i + p^j) = a^(p^i) x^(p^j) + a^(p^j) x^(p^i)
  have hdiff : ∀ a x : F,
      (x + a) ^ (p ^ i + p ^ j) - x ^ (p ^ i + p ^ j) - a ^ (p ^ i + p ^ j) =
      a ^ (p ^ i) * x ^ (p ^ j) + a ^ (p ^ j) * x ^ (p ^ i) := by
    intro a x
    rw [pow_add, pow_add, pow_add, add_pow_char_pow, add_pow_char_pow]
    ring
  -- Helper: planarity ↔ for all x ≠ 0, x^(p^(j-i) - 1) ≠ -1
  have hker : IsPlanar (fun x : F => x ^ (p ^ i + p ^ j)) ↔
      ∀ y : F, y ≠ 0 → y ^ (p ^ (j - i) - 1) ≠ -1 := by
    constructor
    · intro hpl y hy0 hy
      have hbij := hpl 1 one_ne_zero
      have h1 : (y + 1) ^ (p ^ i + p ^ j) - y ^ (p ^ i + p ^ j) =
          (0 + 1) ^ (p ^ i + p ^ j) - 0 ^ (p ^ i + p ^ j) := by
        have hlin : (y + 1) ^ (p ^ i + p ^ j) - y ^ (p ^ i + p ^ j) - 1 ^ (p ^ i + p ^ j) =
            1 ^ (p ^ i) * y ^ (p ^ j) + 1 ^ (p ^ j) * y ^ (p ^ i) := hdiff 1 y
        have hsum0 : y ^ (p ^ j) + y ^ (p ^ i) = 0 := by
          have hj_eq : p ^ j = p ^ i * p ^ (j - i) := by
            rw [← pow_add, Nat.add_sub_of_le hij]
          have h1p : 1 ≤ p ^ (j - i) := Nat.one_le_pow _ p hp.pos
          have hyj : y ^ (p ^ j) = (y ^ (p ^ (j - i))) ^ (p ^ i) := by
            rw [← pow_mul, mul_comm, hj_eq]
          have hyp : y ^ (p ^ (j - i)) = -y := by
            calc y ^ (p ^ (j - i)) = y ^ ((p ^ (j - i) - 1) + 1) := by rw [Nat.sub_add_cancel h1p]
              _ = y ^ (p ^ (j - i) - 1) * y := by rw [pow_succ]
              _ = -1 * y := by rw [hy]
              _ = -y := by ring
          rw [hyj, hyp, hodd_p.pow.neg_pow]
          ring
        rw [one_pow, one_mul, one_mul, hsum0] at hlin
        rw [zero_add, zero_pow (by positivity), sub_zero]
        linear_combination hlin
      exact hy0 (hbij.1 h1)
    · intro hno a ha
      refine Finite.injective_iff_bijective.mp ?_
      intro x z hxz
      set u := x - z
      by_contra hne
      have hu0 : u ≠ 0 := sub_ne_zero.mpr hne
      have hlin_x := hdiff a x
      have hlin_z := hdiff a z
      have hsub0 : a ^ (p ^ i) * u ^ (p ^ j) + a ^ (p ^ j) * u ^ (p ^ i) = 0 := by
        have h1 : a ^ (p ^ i) * x ^ (p ^ j) + a ^ (p ^ j) * x ^ (p ^ i) =
            a ^ (p ^ i) * z ^ (p ^ j) + a ^ (p ^ j) * z ^ (p ^ i) := by
          linear_combination -hlin_x + hlin_z + hxz
        have hup : ∀ k : ℕ, u ^ (p ^ k) = x ^ (p ^ k) - z ^ (p ^ k) := fun k => by
          rw [show u = x + (-z) by ring, add_pow_char_pow, hodd_p.pow.neg_pow]; ring
        rw [hup j, hup i]
        linear_combination h1
      -- Set y = u / a ≠ 0
      set y := u / a
      have hy0 : y ≠ 0 := div_ne_zero hu0 ha
      have hdiv : y ^ (p ^ j) + y ^ (p ^ i) = 0 := by
        have hap : a ^ (p ^ i) * a ^ (p ^ j) ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ ha)
        have hmul : (a ^ (p ^ i) * a ^ (p ^ j)) * (y ^ (p ^ j) + y ^ (p ^ i)) = 0 := by
          have hyj : a ^ (p ^ j) * y ^ (p ^ j) = u ^ (p ^ j) := by
            rw [← mul_pow, mul_div_cancel₀ _ ha]
          have hyi : a ^ (p ^ i) * y ^ (p ^ i) = u ^ (p ^ i) := by
            rw [← mul_pow, mul_div_cancel₀ _ ha]
          calc (a ^ (p ^ i) * a ^ (p ^ j)) * (y ^ (p ^ j) + y ^ (p ^ i))
              = a ^ (p ^ i) * (a ^ (p ^ j) * y ^ (p ^ j)) +
                a ^ (p ^ j) * (a ^ (p ^ i) * y ^ (p ^ i)) := by ring
            _ = a ^ (p ^ i) * u ^ (p ^ j) + a ^ (p ^ j) * u ^ (p ^ i) := by rw [hyj, hyi]
            _ = 0 := hsub0
        exact (mul_eq_zero.mp hmul).resolve_left hap
      -- Take p^i-th root via Frobenius injectivity: (y^(p^(j-i)) + y)^(p^i) = 0
      have hfr : (y ^ (p ^ (j - i)) + y) ^ (p ^ i) = 0 := by
        rw [add_pow_char_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hij]
        exact hdiv
      have hy_neg : y ^ (p ^ (j - i)) + y = 0 := pow_eq_zero hfr
      have hy_pow : y ^ (p ^ (j - i) - 1) = -1 := by
        have h1p : 1 ≤ p ^ (j - i) := Nat.one_le_pow _ p hp.pos
        apply mul_right_cancel₀ hy0
        rw [← pow_succ, Nat.sub_add_cancel h1p]
        linear_combination hy_neg
      exact hno y hy0 hy_pow
  rw [hker]
  -- Translate `∀ y ≠ 0, y^(p^(j-i) - 1) ≠ -1` using cyclic Fˣ of order p^n - 1
  set k := j - i
  set g0 := Nat.gcd k n
  have hg0_pos : 1 ≤ g0 := Nat.gcd_pos_of_pos_right k (by omega)
  have hg0_dvd_n : g0 ∣ n := Nat.gcd_dvd_right k n
  have hg0_dvd_k : g0 ∣ k := Nat.gcd_dvd_left k n
  -- Key number-theoretic fact: gcd(p^k - 1, p^n - 1) = p^(gcd k n) - 1
  have hgcd_pow : Nat.gcd (p ^ k - 1) (p ^ n - 1) = p ^ g0 - 1 := by
    have haux : ∀ a b : ℕ, Nat.gcd (p ^ a - 1) (p ^ b - 1) = p ^ (Nat.gcd a b) - 1 := by
      intro a b
      induction a, b using Nat.gcd.induction with
      | H0 b => simp
      | H1 a b ha ih =>
          rw [Nat.gcd_rec, ← ih, Nat.gcd_comm]
          congr 1
          -- Show (p^b - 1) % (p^a - 1) = p^(b % a) - 1? Better: Nat.gcd (p^a - 1) (p^b - 1) = Nat.gcd (p^a - 1) (p^(b % a) - 1)
          -- Let's prove via `p^b - 1 = p^(b % a) * (p^(a * (b/a)) - 1) + (p^(b % a) - 1)`!
          have hb_eq : p ^ b - 1 = (p ^ (b % a) - 1) + p ^ (b % a) * (p ^ (a * (b / a)) - 1) := by
            have h1 : 1 ≤ p ^ (b % a) := Nat.one_le_pow _ p hp.pos
            have h2 : 1 ≤ p ^ (a * (b / a)) := Nat.one_le_pow _ p hp.pos
            have h3 : 1 ≤ p ^ b := Nat.one_le_pow _ p hp.pos
            have hpow : p ^ b = p ^ (b % a) * p ^ (a * (b / a)) := by
              rw [← pow_add, Nat.mod_add_div]
            zify [h1, h2, h3]
            rw [hpow]; push_cast; ring
          have hdvd : p ^ a - 1 ∣ p ^ (a * (b / a)) - 1 := by
            rw [pow_mul]; simpa using Nat.sub_dvd_pow_sub_pow (p ^ a) 1 (b / a)
          rcases hdvd with ⟨q, hq⟩
          rw [hb_eq, hq, ← mul_assoc, mul_comm (p ^ (b % a)) (p ^ a - 1), mul_assoc]
          apply Nat.dvd_antisymm
          · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            have h1 := Nat.gcd_dvd_left (p ^ a - 1) (p ^ (b % a) - 1 + (p ^ a - 1) * (p ^ (b % a) * q))
            have h2 := Nat.gcd_dvd_right (p ^ a - 1) (p ^ (b % a) - 1 + (p ^ a - 1) * (p ^ (b % a) * q))
            exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h1 _)).mpr h2
          · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            exact dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    exact haux k n
  -- Also (p^n - 1) / (p^g0 - 1) has the same parity as n / g0!
  have hquot_odd : Odd ((p ^ n - 1) / (p ^ g0 - 1)) ↔ Odd (n / g0) := by
    set q := n / g0
    have hn_eq : n = g0 * q := (Nat.mul_div_cancel' hg0_dvd_n).symm
    have hpg : 2 ≤ p ^ g0 := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hg0_pos)
    have hdvd : p ^ g0 - 1 ∣ p ^ n - 1 := by
      rw [hn_eq, pow_mul]; simpa using Nat.sub_dvd_pow_sub_pow (p ^ g0) 1 q
    have hsum : (p ^ n - 1) / (p ^ g0 - 1) = ∑ r ∈ Finset.range q, (p ^ g0) ^ r := by
      apply Nat.div_eq_of_eq_mul_right (by omega)
      -- directly prove (∑ r ∈ range q, (p^g0)^r) * (p^g0 - 1) = p^n - 1 by induction on q
      have hgeo : ∀ t : ℕ, (∑ r ∈ Finset.range t, (p ^ g0) ^ r) * (p ^ g0 - 1) = (p ^ g0) ^ t - 1 := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
            rw [Finset.sum_range_succ, add_mul, ih]
            have h1 : 1 ≤ (p ^ g0) ^ t := Nat.one_le_pow t _ (by omega)
            have h2 : 1 ≤ (p ^ g0) ^ (t + 1) := Nat.one_le_pow (t + 1) _ (by omega)
            zify [h1, h2, (by omega : 1 ≤ p ^ g0)]
            rw [pow_succ]; push_cast; ring
      rw [mul_comm, hgeo q, ← pow_mul, ← hn_eq]
    rw [hsum]
    have hmod2 : (∑ r ∈ Finset.range q, (p ^ g0) ^ r) % 2 = q % 2 := by
      have h1 : ∀ r : ℕ, (p ^ g0) ^ r % 2 = 1 := fun r => by
        have ho : Odd ((p ^ g0) ^ r) := (hodd_p.pow).pow
        exact Nat.odd_iff.mp ho
      induction q with
      | zero => simp
      | succ q ih =>
          rw [Finset.sum_range_succ, Nat.add_mod, ih, h1 q]
          omega
    rw [Nat.odd_iff, Nat.odd_iff, hmod2]
  rw [← hquot_odd]
  -- Now relate `∀ y ≠ 0, y^(p^k - 1) ≠ -1` to `Odd ((p^n - 1) / gcd(p^k - 1, p^n - 1))`
  rw [← hgcd_pow]
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf gen = p ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Fintype.card_units, hcard]
  have hneg1_ne : (-1 : F) ≠ 1 := by
    intro h
    have h2 : (2 : F) = 0 := by linear_combination -h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by exact_mod_cast h2)
    have : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have heven_qn : Even (p ^ n - 1) := by
    have ho : Odd (p ^ n) := hodd_p.pow
    rcases ho with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  set M := (p ^ n - 1) / 2
  have h2M : 2 * M = p ^ n - 1 := by rcases heven_qn with ⟨m, hm⟩; omega
  have hgenM : (gen ^ M : Fˣ) = Units.mk0 (-1 : F) (neg_ne_zero.mpr one_ne_zero) := by
    have hsq : ((gen ^ M : Fˣ) : F) ^ 2 = 1 := by
      have h1 : (gen ^ M) ^ 2 = 1 := by rw [← pow_mul, mul_comm, h2M, ← hord, pow_orderOf_eq_one]
      exact_mod_cast congrArg Units.val h1
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exfalso
      have hgu : gen ^ M = 1 := Units.ext h1
      have hdvd := orderOf_dvd_of_pow_eq_one hgu
      rw [hord] at hdvd
      have hM_pos : 0 < M := by omega
      have hle := Nat.le_of_dvd hM_pos hdvd
      omega
    · exact Units.ext hm1
  set D := Nat.gcd (p ^ k - 1) (p ^ n - 1)
  have hD_pos : 0 < D := by
    rw [hgcd_pow]
    have : 2 ≤ p ^ g0 := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hg0_pos)
    omega
  have hD_dvd_qn : D ∣ p ^ n - 1 := Nat.gcd_dvd_right _ _
  constructor
  · intro hno
    rw [Nat.odd_iff]
    by_contra hev
    have h2dvd : 2 ∣ (p ^ n - 1) / D := by omega
    rcases h2dvd with ⟨q, hq⟩
    -- Then D ∣ M! Since D = gcd(p^k - 1, p^n - 1), Bezout gives a*(p^k - 1) ≡ D (mod p^n - 1)
    have hD_dvd_M : D ∣ M := by
      have h1 : 2 * M = D * (2 * q) := by
        calc 2 * M = p ^ n - 1 := h2M
          _ = D * ((p ^ n - 1) / D) := (Nat.mul_div_cancel' hD_dvd_qn).symm
          _ = D * (2 * q) := by rw [hq]
      exact ⟨q, by omega⟩
    rcases hD_dvd_M with ⟨s, hs⟩
    -- Use Bezout's identity for D = gcd(p^k - 1, p^n - 1)
    have hbez := Nat.gcd_eq_gcd_ab (p ^ k - 1) (p ^ n - 1)
    set a := Nat.gcdA (p ^ k - 1) (p ^ n - 1)
    set b := Nat.gcdB (p ^ k - 1) (p ^ n - 1)
    -- Let y = (gen ^ (a * s) : Fˣ)
    let yU : Fˣ := gen ^ (a * (s : ℤ))
    have hyU_pow : yU ^ (p ^ k - 1) = Units.mk0 (-1 : F) (neg_ne_zero.mpr one_ne_zero) := by
      rw [← hgenM]
      show (gen ^ (a * (s : ℤ))) ^ (p ^ k - 1) = gen ^ M
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast]
      have hexp : a * (s : ℤ) * ((p ^ k - 1 : ℕ) : ℤ) =
          (M : ℤ) + (-b * (s : ℤ)) * (orderOf gen : ℤ) := by
        have hM : (M : ℤ) = (D : ℤ) * (s : ℤ) := by exact_mod_cast hs
        have hD : (D : ℤ) = ((p ^ k - 1 : ℕ) : ℤ) * a + ((p ^ n - 1 : ℕ) : ℤ) * b := hbez
        rw [hM, hD, hord]; ring
      rw [hexp, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
    exact hno yU.1 yU.ne_zero (by exact_mod_cast congrArg Units.val hyU_pow)
  · intro hodd_q y hy0 hy_eq
    let u : Fˣ := Units.mk0 y hy0
    obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.mp (hgen u)
    have hpow_eq : gen ^ (c * ((p ^ k - 1 : ℕ) : ℤ)) = gen ^ (M : ℤ) := by
      rw [zpow_mul, hc, zpow_natCast, zpow_natCast, hgenM]
      exact Units.ext hy_eq
    have hdvd_z : ((p ^ n - 1 : ℕ) : ℤ) ∣ c * ((p ^ k - 1 : ℕ) : ℤ) - (M : ℤ) := by
      have h1 : gen ^ (c * ((p ^ k - 1 : ℕ) : ℤ) - (M : ℤ)) = 1 := by
        rw [zpow_sub, hpow_eq, mul_inv_cancel]
      have hz : (orderOf gen : ℤ) ∣ c * ((p ^ k - 1 : ℕ) : ℤ) - (M : ℤ) := by
        set z := c * ((p ^ k - 1 : ℕ) : ℤ) - (M : ℤ)
        cases z with
        | ofNat m =>
            rcases orderOf_dvd_of_pow_eq_one (by simpa using h1) with ⟨t, ht⟩
            exact ⟨(t : ℤ), by exact_mod_cast ht⟩
        | negSucc m =>
            have h1' : (gen ^ (m + 1))⁻¹ = 1 := by simpa [zpow_negSucc] using h1
            rcases orderOf_dvd_of_pow_eq_one (inv_eq_one.mp h1') with ⟨t, ht⟩
            exact ⟨-(t : ℤ), by
              rw [Int.negSucc_eq, mul_neg, ← Nat.cast_mul, ← ht]; push_cast; ring⟩
      simpa [hord] using hz
    -- Since D ∣ (p^n - 1) and D ∣ (p^k - 1), we get (D : ℤ) ∣ M!
    have hD_dvd_Mz : (D : ℤ) ∣ (M : ℤ) := by
      have h1 : (D : ℤ) ∣ ((p ^ n - 1 : ℕ) : ℤ) := by exact_mod_cast hD_dvd_qn
      have h2 : (D : ℤ) ∣ ((p ^ k - 1 : ℕ) : ℤ) := by exact_mod_cast Nat.gcd_dvd_left (p ^ k - 1) (p ^ n - 1)
      rcases hdvd_z with ⟨t, ht⟩
      have hM_eq : (M : ℤ) = c * ((p ^ k - 1 : ℕ) : ℤ) - ((p ^ n - 1 : ℕ) : ℤ) * t := by linarith
      rw [hM_eq]
      exact dvd_sub (dvd_mul_of_dvd_right h2 c) (dvd_mul_of_dvd_left h1 t)
    have hD_dvd_M : D ∣ M := Int.natCast_dvd_natCast.mp hD_dvd_Mz
    rcases hD_dvd_M with ⟨s, hs⟩
    have hq_even : (p ^ n - 1) / D = 2 * s := by
      apply Nat.div_eq_of_eq_mul_right hD_pos
      calc p ^ n - 1 = 2 * M := h2M.symm
        _ = 2 * (D * s) := by rw [hs]
        _ = 2 * s * D := by ring
    rw [hq_even] at hodd_q
    rcases hodd_q with ⟨t, ht⟩
    omega

end DembowskiOstromPlanar


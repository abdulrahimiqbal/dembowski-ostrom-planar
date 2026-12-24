module

public import DembowskiOstromPlanar

/-!
# Comprehensive Axiom Audit for `DembowskiOstromPlanar`

Every headline theorem MUST depend ONLY on Lean 4's three standard axioms
`[propext, Classical.choice, Quot.sound]` — ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
ZERO custom axioms!
-/

-- Theorem 1: Full Reduction of Conjecture 5.1, Remark 5.2, and Complete n = 2
#print axioms DembowskiOstromPlanar.beierle_beyne_remark52_unique_obstruction
#print axioms DembowskiOstromPlanar.conjecture51_not_two_mod
#print axioms DembowskiOstromPlanar.conjecture51_n2

-- Theorem 2: Complete Resolution of Open Conjecture 5.1 for n = 3 (ALL Primes p > 5)
#print axioms DembowskiOstromPlanar.conjecture51_n3_canonical_p7
#print axioms DembowskiOstromPlanar.conjecture51_n3_canonical_ge11
#print axioms DembowskiOstromPlanar.conjecture51_n3

-- Theorem 4: All-k CRT Reduction, Beierle–Beyne Case A, Families 1–3, Family 4 Universal Sub-Theorems
#print axioms DembowskiOstromPlanar.bbD_violates
#print axioms DembowskiOstromPlanar.beierle_beyne_caseA_even
#print axioms DembowskiOstromPlanar.crt_reduction_3_mul_pow2
#print axioms DembowskiOstromPlanar.family1_violates
#print axioms DembowskiOstromPlanar.family2_violates
#print axioms DembowskiOstromPlanar.family3_violates
#print axioms DembowskiOstromPlanar.family4_v0_v1_zero
#print axioms DembowskiOstromPlanar.family4_op1_balanced
#print axioms DembowskiOstromPlanar.family4_op1_interior_digit

-- Theorem 3: Complete Family 4 for n = 6 & n = 12 + Arithmetic Classifications
#print axioms DembowskiOstromPlanar.family4_n6_violates
#print axioms DembowskiOstromPlanar.family4_n12_violates
#print axioms DembowskiOstromPlanar.classification_n6_n12_arithmetic

-- Self-Contained Global Cyclotomic Stickelberger Bound & End-to-End Unconditional Classifications
#print axioms DembowskiOstromPlanar.isPlanar_do_monomial_iff
#print axioms DembowskiOstromPlanar.planar_monomial_stickelberger_bound
#print axioms DembowskiOstromPlanar.planar_monomial_p1
#print axioms DembowskiOstromPlanar.planar_monomial_p2
#print axioms DembowskiOstromPlanar.planar_monomial_p3
#print axioms DembowskiOstromPlanar.planar_monomial_pow2
#print axioms DembowskiOstromPlanar.planar_monomial_p6
#print axioms DembowskiOstromPlanar.planar_monomial_p12

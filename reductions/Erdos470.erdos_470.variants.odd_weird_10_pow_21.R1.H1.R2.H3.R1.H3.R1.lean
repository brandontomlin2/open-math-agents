import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1

/-!
Eight primes, three divides n: split by the exponent of three (one, two, three, at least four).
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → n.factorization 3 = 1 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → n.factorization 3 = 2 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → n.factorization 3 = 3 → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → 4 ≤ n.factorization 3 → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H3 := by
  intro h1 h2 h3 h4 n hn ho ha hp hd hc
  have hpos : 0 < n.factorization 3 :=
    Nat.Prime.factorization_pos_of_dvd (by norm_num) (Odd.pos ho).ne' hd
  rcases (by omega : n.factorization 3 = 1 ∨ n.factorization 3 = 2 ∨ n.factorization 3 = 3 ∨
      4 ≤ n.factorization 3) with h | h | h | h
  · exact h1 n hn ho ha hp hd hc h
  · exact h2 n hn ho ha hp hd hc h
  · exact h3 n hn ho ha hp hd hc h
  · exact h4 n hn ho ha hp hd hc h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1

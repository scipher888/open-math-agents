import OMAStatements.S_oeis_a388268
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a388268.main) := by
  intro h
  have h3 : Nat.Prime 3 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h61 : Nat.Prime 61 := by norm_num
  have h97 : Nat.Prime 97 := by norm_num
  have c1 : Nat.Coprime 9 49 := by norm_num
  have c2 : Nat.Coprime 441 169 := by norm_num
  have c3 : Nat.Coprime 74529 3721 := by norm_num
  have c4 : Nat.Coprime 277322409 97 := by norm_num
  have ps {p : ℕ} (hp : p.Prime) : (∑ d ∈ (p ^ 2).divisors, d) = 1 + p + p ^ 2 := by
    rw [Nat.divisors_prime_pow hp]; simp [Finset.sum_range_succ]
  have pc {p : ℕ} (hp : p.Prime) : (p ^ 2).divisors.card = 3 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have s3 := ps h3; have s7 := ps h7; have s13 := ps h13; have s61 := ps h61
  norm_num only [Nat.reducePow, Nat.reduceAdd] at s3 s7 s13 s61
  have s97 : (∑ d ∈ (97 : ℕ).divisors, d) = 98 := by rw [h97.divisors]; norm_num
  have ws : (∑ d ∈ (26900273673 : ℕ).divisors, d) = 50272642602 := by
    have s4 := c4.sum_divisors_mul
    norm_num only [Nat.reduceMul, s3, s7, s13, s61, s97, c1.sum_divisors_mul, c2.sum_divisors_mul, c3.sum_divisors_mul] at s4
    exact s4
  have k3 := pc h3; have k7 := pc h7; have k13 := pc h13; have k61 := pc h61
  norm_num only [Nat.reducePow] at k3 k7 k13 k61
  have k97 : (97 : ℕ).divisors.card = 2 := by rw [h97.divisors]; norm_num
  have wc : (26900273673 : ℕ).divisors.card = 162 := by
    have k4 := c4.card_divisors_mul
    norm_num only [Nat.reduceMul, k3, k7, k13, k61, k97, c1.card_divisors_mul, c2.card_divisors_mul, c3.card_divisors_mul] at k4
    exact k4
  have hw := h 26900273673 (by norm_num) (by unfold OMA.S_oeis_a388268.abNum; rw [ws, wc]; norm_num)
  rw [ws] at hw; norm_num at hw

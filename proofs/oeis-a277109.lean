import OMAStatements.S_oeis_a277109
import Mathlib

open OMA.S_oeis_a277109 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277109.main := by
  have idb (i x : ℕ) : collatz^[i + 1] (2 * x) = collatz^[i] x := by
    rw [Function.iterate_succ_apply, show collatz (2 * x) = x by unfold collatz; rw [if_pos (by omega)]; omega]
  have sdb (x : ℕ) (hx : 1 ≤ x) : steps (2 * x) = steps x + 1 := by
    unfold steps
    by_cases h : ∃ i, collatz^[i] x = 1
    · have h2 : ∃ i, collatz^[i] (2 * x) = 1 := let ⟨i, hi⟩ := h; ⟨i + 1, by rw [idb]; exact hi⟩
      rw [dif_pos h, dif_pos h2]
      have key : Nat.find h2 = Nat.find h + 1 := by
        rw [Nat.find_eq_iff]
        exact ⟨by rw [idb]; exact Nat.find_spec h, fun m hm => by
          cases m with
          | zero => rw [Function.iterate_zero, id]; omega
          | succ m => rw [idb]; exact Nat.find_min h (by omega)⟩
      rw [key]; rfl
    · have h2 : ¬ ∃ i, collatz^[i] (2 * x) = 1 := fun ⟨i, hi⟩ => by
        cases i with
        | zero => rw [Function.iterate_zero, id] at hi; omega
        | succ i => rw [idb] at hi; exact h ⟨i, hi⟩
      rw [dif_neg h, dif_neg h2]; rfl
  have half (m i : ℕ) : steps (2 ^ (m + 1) + 2 * i) = steps (2 ^ m + i) + 1 := by
    rw [show 2 ^ (m + 1) + 2 * i = 2 * (2 ^ m + i) by ring]
    exact sdb _ (by have := Nat.one_le_two_pow (n := m); omega)
  have sc {a b : ℕ∞} (h : a + 1 = b + 1) : a = b := by
    cases a with
    | top => cases b with
      | top => rfl
      | coe b => exact (ENat.coe_ne_top (b + 1) (by push_cast; rw [← h]; rfl)).elim
    | coe a => cases b with
      | top => exact (ENat.coe_ne_top (a + 1) (by push_cast; rw [h]; rfl)).elim
      | coe b => have : a + 1 = b + 1 := by exact_mod_cast h
                 congr 1; omega
  intro n k hn hk hrun
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨-, hall, hend⟩ := hrun
  have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have h2j : 2 ≤ 2 ^ j := (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb : steps (2 ^ (m + 1) + 1) = steps (2 ^ m + 1) + 1 := by
    rw [← hall 2 (by omega) (by omega)]; simpa using half m 1
  simp only [Nat.add_sub_cancel]
  refine ⟨by omega, fun i hi1 hi2 => sc (by rw [← half, ← hb]; exact hall (2 * i) (by omega) (by omega)), fun heq => hend ?_⟩
  rw [show 2 ^ (m + 1) + (2 ^ (j + 1) - 1) + 1 = 2 ^ (m + 1) + 2 * 2 ^ j by omega, half, hb, ← heq,
    show 2 ^ m + (2 ^ j - 1) + 1 = 2 ^ m + 2 ^ j by omega]

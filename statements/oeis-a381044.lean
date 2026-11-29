import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# A381044: Asymptotic average of log prime gaps

Source: https://oeis.org/A381044
Credit: @scipher888

Conjecture (from the OEIS comments): as `k -> infty`, the average of
`log(prime(i + 1) - prime(i))` for `i < k` satisfies
`(1 / k) * sum_{i < k} log(prime(i + 1) - prime(i)) - log(log(prime(k))) -> -gamma`,
where `gamma` is the Euler-Mascheroni constant (`Real.eulerMascheroniConstant`).
Equivalently, the geometric mean of the first `k` consecutive prime gaps is asymptotic to
`log(prime(k)) / exp(gamma)`.
-/

namespace OMA.S_oeis_a381044

open Filter
open scoped BigOperators Topology

/-- The average of `log (p_{i+1} - p_i)` over the first `k` consecutive prime gaps. -/
noncomputable def avgLogPrimeGap (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k,
    Real.log (((Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i : ℕ) : ℝ))) / (k : ℝ)

theorem main :
    Tendsto
      (fun k : ℕ =>
        avgLogPrimeGap k - Real.log (Real.log (Nat.nth Nat.Prime k : ℝ)))
      atTop (nhds (-Real.eulerMascheroniConstant)) := by
  sorry

end OMA.S_oeis_a381044

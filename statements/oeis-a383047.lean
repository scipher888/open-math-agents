import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Squarefree.Basic

/-!
# A383047: Squarefree d such that x^3 + y^3 = z^3 has a non-trivial solution in Q(sqrt(d))

Source: https://oeis.org/A383047
Credit: @scipher888

Conjecture (from the OEIS comments, expected under the Birch and Swinnerton-Dyer conjecture):
a positive squarefree integer `d` has a non-trivial solution to `x^3 + y^3 = z^3` in `Q(sqrt(d))`
if and only if:
- when `3` does not divide `d`, `x^2 + y^2 + 7 z^2 + x z = d` and
  `x^2 + 2 y^2 + 4 z^2 + x y + y z = d` have equal numbers of integral solutions;
- when `3` divides `d`, `x^2 + 3 y^2 + 27 z^2 = d / 3` and
  `3 x^2 + 4 y^2 + 7 z^2 - 2 y z = d / 3` have equal numbers of integral solutions.
-/

namespace OMA.S_oeis_a383047

/-- `x^3 + y^3 = z^3` has a non-trivial solution in `Q(sqrt(d))`. -/
def HasNontrivialCubicSol (d : ℕ) : Prop :=
  ∃ x y z : IntermediateField.adjoin ℚ ({Real.sqrt (d : ℝ)} : Set ℝ),
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 3 + y ^ 3 = z ^ 3

/-- Number of integral solutions `(x, y, z)` to `q x y z = m`. -/
noncomputable def repCount (q : ℤ → ℤ → ℤ → ℤ) (m : ℤ) : ℕ :=
  Set.ncard {t : ℤ × ℤ × ℤ | q t.1 t.2.1 t.2.2 = m}

theorem main :
    ∀ d : ℕ, 0 < d → Squarefree d →
      (HasNontrivialCubicSol d ↔
        if ¬ 3 ∣ d then
          repCount (fun x y z => x ^ 2 + y ^ 2 + 7 * z ^ 2 + x * z) (d : ℤ) =
            repCount (fun x y z => x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + x * y + y * z) (d : ℤ)
        else
          repCount (fun x y z => x ^ 2 + 3 * y ^ 2 + 27 * z ^ 2) ((d / 3 : ℕ) : ℤ) =
            repCount (fun x y z => 3 * x ^ 2 + 4 * y ^ 2 + 7 * z ^ 2 - 2 * y * z)
              ((d / 3 : ℕ) : ℤ)) := by
  sorry

end OMA.S_oeis_a383047

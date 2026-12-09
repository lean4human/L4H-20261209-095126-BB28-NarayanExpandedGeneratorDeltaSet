import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

/-- The tuple `(a, a*h, a*h+d, ..., a*h+k*d)` retains the `a*h` coordinate. -/
def NarayanExpandedDelta.generators (a h d k : ℕ) (i : Fin (k + 2)) : ℕ :=
  if i.val = 0 then a else a * h + (i.val - 1) * d

/-- Coordinate factorizations of `n` using the displayed tuple. -/
def NarayanExpandedDelta.Z {p : ℕ} (g : Fin p → ℕ) (n : ℕ) : Set (Fin p → ℕ) :=
  {z | ∑ i, z i * g i = n}

/-- The set of distinct factorization lengths of `n`. -/
def NarayanExpandedDelta.L {p : ℕ} (g : Fin p → ℕ) (n : ℕ) : Set ℕ :=
  (fun z : Fin p → ℕ => ∑ i, z i) '' NarayanExpandedDelta.Z g n

/-- Positive gaps between successive distinct lengths over all represented values. -/
def NarayanExpandedDelta.delta {p : ℕ} (g : Fin p → ℕ) : Set ℕ :=
  {q | ∃ n l₁ l₂ : ℕ, l₁ ∈ NarayanExpandedDelta.L g n ∧
    l₂ ∈ NarayanExpandedDelta.L g n ∧ l₁ < l₂ ∧ q = l₂ - l₁ ∧
    ∀ l : ℕ, l ∈ NarayanExpandedDelta.L g n → ¬ (l₁ < l ∧ l < l₂)}

/-- Subtract the smaller coordinate from the larger one and fix the diagonal. -/
def NarayanExpandedDelta.euclidStep (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.2 < s.1 then (s.1 - s.2, s.2)
  else if s.1 < s.2 then (s.1, s.2 - s.1)
  else s

/-- The subtractive Euclidean states starting at `(e, d)`. -/
def NarayanExpandedDelta.euclidState (e d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (e, d)
  | i + 1 => NarayanExpandedDelta.euclidStep (NarayanExpandedDelta.euclidState e d i)

/-- All positive coordinates visited, including those of the initial and terminal states. -/
def NarayanExpandedDelta.E (e d : ℕ) : Set ℕ :=
  {q | 0 < q ∧ ∃ i : ℕ,
    (NarayanExpandedDelta.euclidState e d i).1 = q ∨
    (NarayanExpandedDelta.euclidState e d i).2 = q}

/-- Narayan's Conjecture 18.3 with the parameter restrictions of Section 3. -/
def wishpool_target_prop : Prop :=
  ∀ a h d k : ℕ, 0 < a → 0 < h → 0 < d → 0 < k →
    Nat.Coprime a d → 1 < k → k < a → 1 < h →
      NarayanExpandedDelta.delta (NarayanExpandedDelta.generators a h d k) =
        NarayanExpandedDelta.E (h - 1) d

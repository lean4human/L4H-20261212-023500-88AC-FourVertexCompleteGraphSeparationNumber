import Mathlib

def wishpool_target_prop : Prop :=
  let Choosable : ℕ → ℕ → ℕ → Prop := fun a b c =>
    ∀ L : Fin 4 → Finset ℤ,
      (∀ v, (L v).card = a) →
      (∀ u v, u ≠ v → (L u ∩ L v).card ≤ c) →
      ∃ colors : Fin 4 → Finset ℤ,
        (∀ v, colors v ⊆ L v ∧ (colors v).card = b) ∧
          (∀ u v, u ≠ v → Disjoint (colors u) (colors v))
  let HasSeparationNumber : ℕ → ℕ → ℕ → Prop := fun a b c =>
    c ≤ a ∧ Choosable a b c ∧
      (∀ d : ℕ, d ≤ a → Choosable a b d → d ≤ c)
  ∀ a b : ℕ, b ≤ a →
    (a < 2 * b → HasSeparationNumber a b (2 * (a - b) / 3)) ∧
    (2 * b ≤ a → a < 3 * b → HasSeparationNumber a b ((4 * a + 1 - 6 * b) / 3)) ∧
    (3 * b ≤ a → a < 4 * b → HasSeparationNumber a b (2 * a - 4 * b)) ∧
    (4 * b ≤ a → HasSeparationNumber a b a)

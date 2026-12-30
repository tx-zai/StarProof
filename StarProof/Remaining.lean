import StarProof.Group
import StarProof.Sharp

/-! The original proof obligations. Complete.lean supplies all five proofs
and derives the unconditional theorem by two routes. -/
namespace StarProof
open Set

theorem small_star_le_three {p : ℝ} (hp : 1 < p) (hp' : p ≠ 2) (ht : p ≤ 3)
    {n : ℕ} (hn : 4 ≤ n) (hn' : n ≤ 5) : Exact p n := by
  rcases ht.eq_or_lt with h|h
  · subst p
    exact (Cubic.star_three n hn).mpr (by omega)
  exact small_star hp hp' h hn hn'

/-- The five obligations from the first version, retained for auditability. -/
structure Remaining (p : ℝ) : Prop where
  splitAbove : 3 < p → ∀ m : ℕ, 3 ≤ m → ∀ y : Leaves m, Optimal p y →
    ∃ u v Z b, Split p y u v Z b
  peak : ∀ (n : ℝ) (i j k : ℕ), 1 ≤ i → i < j → j < k → start k < n →
    min (Λ p i n) (Λ p k n) < Λ p j n
  initial : ∀ j, 2 ≤ j → gap (Λ p) j (start j) < 0
  later : ∀ j, 2 ≤ j → ∃ x, start j < x ∧ 0 < gap (Λ p) j x
  rises : ∀ j, 2 ≤ j → RisesAtZeros (gap (Λ p) j) (start j)

/-- The earlier conditional implication. Its premise is discharged in Complete.lean. -/
theorem conditional_all
    (h : ∀ p : ℝ, 1 < p → p ≠ 2 → p ≠ 3 → Remaining p) : AllExponents := by
  intro p hp hp'
  by_cases he : p = 3
  · subst p; exact ⟨19,by decide,Cubic.star_three⟩
  have H := h p hp hp' he
  have hs : Shape (Λ p) := ⟨H.peak,fun _ => gap_continuous hp,H.initial,H.later,H.rises⟩
  have hr : Reduced p (Λ p) := by
    rcases lt_or_gt_of_ne he with ht|ht
    · exact reduced_below_three hp hp' ht
    exact reduced_of_split hp hp' (H.splitAbove ht)
  obtain ⟨T,_,_,_,h5,hc⟩ := general_threshold hr hs
  exact ⟨_,Nat.le_floor (by simpa using h5.le),hc⟩

end StarProof

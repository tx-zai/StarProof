import StarProof.Statement
import StarProof.Crossing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Optimality intervals for a family of branches with ordered pairwise crossings. -/
namespace StarProof
noncomputable section
open Set

def start (j : ℕ) : ℝ := 2*(j:ℝ)+1
abbrev Family := ℕ → ℝ → ℝ
def gap (L : Family) (j : ℕ) (x : ℝ) := L j x - L (j-1) x

def Feasible (n : ℝ) (k : ℕ) : Prop := 1 ≤ k ∧ start k < n
def Wins (L : Family) (n : ℝ) (k : ℕ) : Prop :=
  Feasible n k ∧ ∀ i, Feasible n i → L i n ≤ L k n

/-- Strict quasiconcavity in the branch index and sufficient conditions for adjacent crossings. -/
structure Shape (L : Family) : Prop where
  peak : ∀ (n : ℝ) (i j k : ℕ), 1 ≤ i → i < j → j < k → start k < n →
    min (L i n) (L k n) < L j n
  cont : ∀ j, 2 ≤ j → ContinuousOn (gap L j) (Ici (start j))
  initial : ∀ j, 2 ≤ j → gap L j (start j) < 0
  later : ∀ j, 2 ≤ j → ∃ x, start j < x ∧ 0 < gap L j x
  rises : ∀ j, 2 ≤ j → RisesAtZeros (gap L j) (start j)

structure Thresholds (L : Family) (T : ℕ → ℝ) : Prop where
  first : T 1 = 4
  cross : ∀ j, 2 ≤ j → Crossing (gap L j) (start j) (T j)

theorem Shape.thresholds {L : Family} (h : Shape L) :
    ∃ T, Thresholds L T := by
  have ex (j : ℕ) : ∃ t : ℝ, (j = 1 → t = 4) ∧
      (2 ≤ j → Crossing (gap L j) (start j) t) := by
    by_cases hj : 2 ≤ j
    · obtain ⟨t,ht,_⟩ := unique_crossing (h.cont j hj) (h.initial j hj)
        (h.later j hj) (h.rises j hj)
      exact ⟨t,by omega,fun _ => ht⟩
    · exact ⟨4,fun _ => rfl,fun h' => False.elim (hj h')⟩
  choose T hT using ex
  exact ⟨T,(hT 1).1 rfl,fun j => (hT j).2⟩

theorem start_mono {i j : ℕ} (h : i ≤ j) : start i ≤ start j := by
  unfold start
  linarith [show (i:ℝ) ≤ j by exact_mod_cast h]

variable {L : Family} {T : ℕ → ℝ}

theorem Thresholds.rising (h : Thresholds L T) (s : Shape L) {j : ℕ} (hj : 1 ≤ j) :
    T j < T (j+1) := by
  have hk := h.cross (j+1) (by omega)
  by_cases he : j = 1
  · subst j
    rw [h.first]
    exact lt_trans (by norm_num [start]) hk.inside
  have hz := (h.cross j (by omega)).zero
  by_contra! ht
  have hn := hk.inside.trans_le ht
  have hle : L j (T j) ≤ L (j+1) (T j) := by
    have hn' : 0 ≤ gap L (j+1) (T j) := by
      rcases ht.eq_or_lt with e|e
      · rw [← e,hk.zero]
      · exact (hk.after _ e).le
    simpa [gap] using hn'
  have hp := s.peak (T j) (j-1) j (j+1) (by omega) (by omega) (by omega) hn
  rw [← sub_eq_zero.mp hz, min_eq_left hle] at hp
  exact lt_irrefl _ hp

theorem Thresholds.prev (h : Thresholds L T) {j : ℕ} (hj : 2 ≤ j)
    {n : ℝ} (hn : start j < n) : L (j-1) n ≤ L j n ↔ T j ≤ n := by
  have e := h.cross j hj
  rw [← sub_nonneg]
  change 0 ≤ gap L j n ↔ _
  constructor
  · exact fun h0 => le_of_not_gt (fun he => not_le.mpr (e.before n hn.le he) h0)
  · intro h0
    rcases h0.eq_or_lt with h1|h1
    · rw [← h1,e.zero]
    · exact (e.after n h1).le

theorem Thresholds.next (h : Thresholds L T) {j : ℕ} (hj : 1 ≤ j)
    {n : ℝ} (hn : start (j+1) < n) : L (j+1) n ≤ L j n ↔ n ≤ T (j+1) := by
  have e := h.cross (j+1) (by omega)
  rw [← sub_nonpos]
  have eg : gap L (j+1) n = L (j+1) n - L j n := by simp [gap]
  rw [← eg]
  constructor
  · exact fun h0 => le_of_not_gt (fun he => not_le.mpr (e.after n he) h0)
  · intro h0
    rcases h0.eq_or_lt with h1|h1
    · rw [h1,e.zero]
    · exact (e.before n hn.le h1).le

/-- Optimality on a closed interval of real vertex parameters, including ties at its endpoints. -/
theorem Thresholds.wins (h : Thresholds L T) (s : Shape L)
    {n : ℝ} (hn : 4 ≤ n) {j : ℕ} (hj : 1 ≤ j) :
    Wins L n j ↔ T j ≤ n ∧ n ≤ T (j+1) := by
  constructor
  · rintro ⟨⟨_,hf⟩,hb⟩
    constructor
    · by_cases he : j = 1
      · rwa [he,h.first]
      apply (h.prev (by omega) hf).mp
      exact hb _ ⟨by omega,(start_mono (Nat.sub_le _ _)).trans_lt hf⟩
    · by_cases he : start (j+1) < n
      · exact (h.next hj he).mp (hb _ ⟨by omega,he⟩)
      exact (le_of_not_gt he).trans (h.cross (j+1) (by omega)).inside.le
  · rintro ⟨hl,hr⟩
    have hf : start j < n := by
      by_cases he : j = 1
      · subst j; unfold start; norm_num; linarith
      exact (h.cross j (by omega)).inside.trans_le hl
    refine ⟨⟨hj,hf⟩,?_⟩
    rintro i ⟨hi,hi'⟩
    rcases lt_trichotomy i j with he|he|he
    · have hprev := (h.prev (by omega) hf).mpr hl
      by_cases h1 : i = j-1
      · rwa [h1]
      by_contra! ht
      have hp := s.peak n i (j-1) j hi (by omega) (by omega) hf
      rw [min_eq_right ht.le] at hp
      exact not_le.mpr hp hprev
    · rw [he]
    · have hf' := (start_mono (show j+1 ≤ i by omega)).trans_lt hi'
      have hnext := (h.next hj hf').mpr hr
      by_cases h1 : i = j+1
      · rwa [h1]
      by_contra! ht
      have hp := s.peak n j (j+1) i hj (by omega) (by omega) hi'
      rw [min_eq_left (le_of_lt ht)] at hp
      exact not_le.mpr hp hnext

end
end StarProof

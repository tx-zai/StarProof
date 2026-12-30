import StarProof.Family

namespace StarProof
noncomputable section
open Set

/-- Enough graph input to use the crossing theorem. Each condition concerns a
fixed graph and contains no assertion about cutoffs or ordering in n. -/
structure Reduced (p : ℝ) (L : Family) : Prop where
  one : ∀ n : ℕ, 4 ≤ n → IsGreatest (oneLeaf p n '' Ioo 0 1) (L 1 n)
  bound : ∀ n : ℕ, 4 ≤ n → ∀ M, Valid p n M ↔ ∀ k, Feasible n k → L k n ≤ M

variable {L : Family} {p : ℝ}

theorem Reduced.exact_iff (r : Reduced p L) {n : ℕ} (hn : 4 ≤ n) :
    Exact p n ↔ Wins L n 1 := by
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hf : Feasible n 1 := ⟨le_rfl, by unfold start; norm_num; linarith⟩
  constructor
  · rintro ⟨M,hB,hS⟩
    refine ⟨hf,?_⟩
    rw [← hS.unique (r.one n hn)]
    exact (r.bound n hn M).mp hB.1
  · rintro ⟨_,hw⟩
    refine ⟨L 1 n,⟨(r.bound n hn _).mpr hw,?_⟩,r.one n hn⟩
    intro z hz
    exact (r.bound n hn z).mp hz 1 hf

/-- Conditional form of the paper's Theorems 1 and 2. -/
theorem general_threshold (r : Reduced p L) (s : Shape L) :
    ∃ T : ℕ → ℝ, Thresholds L T ∧
      (∀ j, 1 ≤ j → T j < T (j+1)) ∧
      (∀ n : ℝ, 4 ≤ n → ∀ j, 1 ≤ j → (Wins L n j ↔ T j ≤ n ∧ n ≤ T (j+1))) ∧
      5 < T 2 ∧ Cutoff p ⌊T 2⌋₊ := by
  obtain ⟨T,h⟩ := s.thresholds
  have h5 : 5 < T 2 := by
    have ht := (h.cross 2 le_rfl).inside
    norm_num [start] at ht
    exact ht
  refine ⟨T,h,fun _ hj => h.rising s hj,fun _ hn _ hj => h.wins s hn hj,h5,?_⟩
  intro n hn
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  rw [r.exact_iff hn,h.wins s h4 (le_refl 1),h.first,and_iff_right h4,
    Nat.le_floor_iff (by linarith : 0 ≤ T 2)]

theorem all_of_branch_facts
    (h : ∀ p : ℝ, 1 < p → p ≠ 2 → ∃ L : Family, Reduced p L ∧ Shape L) :
    AllExponents := by
  intro p hp hp'
  obtain ⟨L,r,s⟩ := h p hp hp'
  obtain ⟨T,_,_,_,h5,hc⟩ := general_threshold r s
  exact ⟨_,Nat.le_floor (by simpa using h5.le),hc⟩

end
end StarProof

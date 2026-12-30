import StarProof.Group
import StarProof.Perturb

namespace StarProof
open Set

variable {p : ℝ} {m n : ℕ} {y : Leaves m}

theorem Optimal.two_values_all (hy : Optimal p y) (hp : 1 < p) (hp' : p ≠ 2) :
    ∃ a b : ℝ, 1 < a ∧ 0 < b ∧ (∃ i, y i = a) ∧ (∃ j, y j = -b) ∧
      ∀ k, y k = a ∨ y k = -b := by
  rcases lt_or_gt_of_ne hp' with ht|ht
  · exact hy.two_values hp hp' (by linarith)
  obtain ⟨i,hi⟩ := hy.big
  obtain ⟨j,hj⟩ := hy.negative hp hp'
  refine ⟨y i,-y j,hi,neg_pos.mpr hj,⟨i,rfl⟩,⟨j,by ring⟩,?_⟩
  intro k
  rw [neg_neg]
  rcases hy.leaf_sign hp hp' k with hk|hk
  · right
    exact le_antisymm (le_of_not_gt (hy.no_negative_pair_high ht hk))
      (le_of_not_gt (hy.no_negative_pair_high ht hj))
  exact Or.inl (hy.easy_unique hp (Or.inl ⟨ht,hk,hi⟩))

theorem Optimal.split_all (hy : Optimal p y) (hp : 1 < p) (hp' : p ≠ 2) :
    ∃ u v Z b, Split p y u v Z b := split_of_two p (hy.two_values_all hp hp')

/-- Reduction of the sharp constant to the maximum over feasible branches for `1 < p`, `p ≠ 2`. -/
theorem reduced_all (hp : 1 < p) (hp' : p ≠ 2) : Reduced p (Λ p) :=
  reduced_of_split hp hp' (fun _ _ _ hy => hy.split_all hp hp')

theorem small_star_all (hp : 1 < p) (hp' : p ≠ 2)
    (hn : 4 ≤ n) (hn' : n ≤ 5) : Exact p n := by
  rw [(reduced_all hp hp').exact_iff hn]
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨⟨le_rfl,by unfold start; norm_num; linarith⟩,?_⟩
  rintro i ⟨hi,hi'⟩
  have hi'' : 2*i+1 < n := by exact_mod_cast (show 2*(i:ℝ)+1 < n from hi')
  rw [show i=1 by omega]

theorem best_group_all (hp : 1 < p) (hp' : p ≠ 2) (hn : 4 ≤ n) :
    ∃ k, Feasible n k ∧ Best p n (Λ p k n) := by
  obtain ⟨y,hy⟩ := optimal_exists hp hp' hn
  obtain ⟨u,v,Z,b,hd⟩ := hy.split_all hp hp'
  obtain ⟨k,hk,hl⟩ := hd.feasible hy (by omega) hp hp'
  have he : ((n-1:ℕ):ℝ)+1=n := by exact_mod_cast (show n-1+1=n by omega)
  rw [he] at hk hl
  have h := optimal_best (n:=n) hp hy
  rw [le_antisymm hl (envelope_lower hp hp' hn hk h.1)] at h
  exact ⟨k,hk,h⟩

end StarProof

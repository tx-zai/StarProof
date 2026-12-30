import StarProof.Interval

namespace StarProof
noncomputable section
open Finset
variable {p : ℝ} {m : ℕ} {y : Leaves m}

lemma Optimal.pair (hy : Optimal p y) (hp : 1 < p) (hp' : p ≠ 2)
    {i j : Fin m} (hij : i ≠ j) :
    0 ≤ delta p (ratio p y) (y i) + delta p (ratio p y) (y j) := by
  let w := fun k => (if i=k then (1:ℝ) else 0) - (if j=k then 1 else 0)
  have hw : ∑ k, w k = 0 := by simp [w,sum_sub_distrib]
  have he (k : Fin m) : delta p (ratio p y) (y k)*w k^2 =
      (if i=k then delta p (ratio p y) (y i) else 0) +
      (if j=k then delta p (ratio p y) (y j) else 0) := by
    by_cases e : i=k
    · subst k; simp [w,hij.symm]
    by_cases e' : j=k
    · subst k; simp [w,hij]
    simp [w,e,e']
  simpa only [he,sum_add_distrib,sum_ite_eq,mem_univ,ite_true] using hy.second hp hp' w hw

theorem Optimal.no_positive_pair (hy : Optimal p y) (hp : 1 < p) (ht : p < 2)
    {i j : Fin m} (hi : 1 < y i) (hij : y i < y j) : False := by
  have hj := hi.trans hij
  have hi0 : 0 < y i := by linarith
  have hj0 : 0 < y j := by linarith
  have he := hy.stationary hp i j
  rw [over_one hp hi,over_one hp hj] at he
  have hd := hy.pair hp ht.ne (show i ≠ j by rintro rfl; exact lt_irrefl _ hij)
  unfold delta at hd
  rw [abs_of_pos hi0,abs_of_pos (sub_pos.mpr hi),abs_of_pos hj0,abs_of_pos (sub_pos.mpr hj)] at hd
  let s := p-2
  have hq : s+1=p-1 := by unfold s; ring
  have h1 : -1 < s := by unfold s; linarith
  have h2 : s < 0 := by unfold s; linarith
  have hdiff := ratio_order h1 (by linarith) h2.ne (sub_pos.mpr hi)
    (show y i-1 < y j-1 by linarith)
  rw [sub_add_cancel,sub_add_cancel] at hdiff
  have heq : I s (y i-1) (y j-1) = ratio p y * I s (y i) (y j) := by
    unfold I; rw [hq]; linarith
  have hle : E s (y i-1) (y j-1) ≤ ratio p y * E s (y i) (y j) := by
    unfold E s; linarith
  rw [heq] at hdiff
  have hle' := mul_le_mul_of_nonneg_right hle (I_pos h1 hi0 hij).le
  have hn := mul_nonneg_of_nonpos_of_nonpos h2.le (sub_nonpos.mpr hle')
  linarith only [hn,hdiff]

theorem Optimal.no_negative_pair (hy : Optimal p y) (hp : 2 < p) (ht : p < 3)
    {i j : Fin m} (hi : y i < 0) (hij : y j < y i) : False := by
  have hp1 : 1 < p := by linarith
  have hj := hij.trans hi
  have he := hy.stationary hp1 i j
  rw [below_zero hp1 hi,below_zero hp1 hj] at he
  have hd := hy.pair hp1 hp.ne' (show i ≠ j by rintro rfl; exact lt_irrefl _ hij)
  unfold delta at hd
  rw [abs_of_neg hi,abs_of_neg (by linarith : y i-1 < 0),abs_of_neg hj,
    abs_of_neg (by linarith : y j-1 < 0),neg_sub,neg_sub] at hd
  let s := p-2
  have hq : s+1=p-1 := by unfold s; ring
  have h1 : -1 < s := by unfold s; linarith
  have h2 : 0 < s := by unfold s; linarith
  have hab : -y i < -y j := by linarith
  have hdiff := ratio_order h1 (by unfold s; linarith) h2.ne' (neg_pos.mpr hi) hab
  rw [show -y i+1 = 1-y i by ring,show -y j+1=1-y j by ring] at hdiff
  have heq : I s (1-y i) (1-y j) = ratio p y * I s (-y i) (-y j) := by
    unfold I; rw [hq]; linarith
  have hle : E s (1-y i) (1-y j) ≤ ratio p y * E s (-y i) (-y j) := by
    unfold E s; linarith
  rw [heq] at hdiff
  have hle' := mul_le_mul_of_nonneg_right hle (I_pos h1 (neg_pos.mpr hi) hab).le
  have hn := mul_nonneg h2.le (sub_nonneg.mpr hle')
  linarith only [hn,hdiff]

theorem Optimal.two_values (hy : Optimal p y) (hp : 1 < p) (hp' : p ≠ 2) (ht : p < 3) :
    ∃ a b : ℝ, 1 < a ∧ 0 < b ∧ (∃ i, y i = a) ∧ (∃ j, y j = -b) ∧
      ∀ k, y k = a ∨ y k = -b := by
  obtain ⟨i,hi⟩ := hy.big
  obtain ⟨j,hj⟩ := hy.negative hp hp'
  refine ⟨y i,-y j,hi,neg_pos.mpr hj,⟨i,rfl⟩,⟨j,by ring⟩,?_⟩
  intro k
  rw [neg_neg]
  rcases hy.leaf_sign hp hp' k with hk|hk
  · right
    rcases lt_or_gt_of_ne hp' with hl|hl
    · exact hy.easy_unique hp (Or.inr ⟨hl,hk,hj⟩)
    exact le_antisymm (le_of_not_gt (hy.no_negative_pair hl ht hk))
      (le_of_not_gt (hy.no_negative_pair hl ht hj))
  · left
    rcases lt_or_gt_of_ne hp' with hl|hl
    · exact le_antisymm (le_of_not_gt (hy.no_positive_pair hp hl hi))
        (le_of_not_gt (hy.no_positive_pair hp hl hk))
    exact hy.easy_unique hp (Or.inl ⟨hl,hk,hi⟩)

end
end StarProof

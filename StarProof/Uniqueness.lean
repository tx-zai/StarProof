import StarProof.Variation

namespace StarProof
noncomputable section
open Set Real
variable {p : ℝ} {m : ℕ} {y : Leaves m}

/-- For p>2 there is only one positive value. For p<2 there is only one
negative value. The opposite side is not covered by this argument. -/
theorem Optimal.easy_unique (hy : Optimal p y) (hp : 1 < p) {i j : Fin m}
    (hs : (2 < p ∧ 1 < y i ∧ 1 < y j) ∨ (p < 2 ∧ y i < 0 ∧ y j < 0)) :
    y i = y j := by
  have h (a b : Fin m) (hab : y a < y b)
      (hs' : (2 < p ∧ 1 < y a) ∨ (p < 2 ∧ y b < 0)) : False := by
    have hd (x : ℝ) (hx : x ∈ Icc (y a) (y b)) :
        HasDerivAt (slopeTerm p (ratio p y)) ((p-1)*delta p (ratio p y) x) x := by
      apply slope_deriv hp
      · rcases hs' with ⟨_,h⟩|⟨_,h⟩ <;> linarith [hx.1,hx.2]
      · rcases hs' with ⟨_,h⟩|⟨_,h⟩ <;> linarith [hx.1,hx.2]
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (slopeTerm p (ratio p y))
      (fun t => (p-1)*delta p (ratio p y) t) hab
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => hd x (Ioo_subset_Icc_self hx))
    rw [hy.stationary hp b a,sub_self,zero_div] at he
    have hlt : |c-1|^(p-2) < |c|^(p-2) := by
      rcases hs' with ⟨hp2,ha⟩|⟨hp2,hb⟩
      · apply Real.rpow_lt_rpow (abs_nonneg _) _ (by linarith)
        rw [abs_of_pos (by linarith [hc.1] : 0 < c-1),abs_of_pos (by linarith [hc.1] : 0 < c)]
        linarith
      · have hn := hc.2.trans hb
        apply Real.rpow_lt_rpow_of_neg (abs_pos.mpr hn.ne) _ (by linarith)
        rw [abs_of_neg hn,abs_of_neg (by linarith : c-1 < 0)]
        linarith
    have hs0 : |c|^(p-2) ≤ ratio p y * |c|^(p-2) := by
      exact le_mul_of_one_le_left (by positivity) hy.gt.le
    exact (mul_pos (sub_pos.mpr hp) (sub_pos.mpr (hlt.trans_le hs0))).ne he.symm
  rcases lt_trichotomy (y i) (y j) with h'|h'|h'
  · exact (h i j h' (by tauto)).elim
  · exact h'
  · exact (h j i h' (by tauto)).elim

end
end StarProof

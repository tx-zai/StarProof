import StarProof.Mass
namespace StarProof
noncomputable section
open Real Set

variable {p l m u v z w a b Z W : ℝ}

theorem TopPair.slope_high (h : TopPair p l m u v z w) (g : TopPair p l m a b Z W)
    (ht : 2 < p) (hab : v < b) :
    sideA p l 1 z/capacity p u v z w < sideA p l 1 Z/capacity p a b Z W := by
  obtain ⟨hz,hw⟩ := h.ordered g hab
  have ha : Active p l 1 := ⟨h.hp,h.hl,Or.inl ⟨ht,rfl⟩⟩
  have hz0 := h.hz
  have hZ0 := g.hz
  have h1 := (g.smaller_v h.toPair hab h.amount_eq.ge).1
  rw [sideT_eq] at h1
  have hl := ha.L_gt hZ0 (by positivity)
  have hm := zero_lt_one.trans h.hm
  have hA : 0 < sideA p l 1 Z := by
    apply pos_of_mul_pos_right _ hm.le
    linarith only [h1,one_lt_mul_of_lt_of_le h.hp hl.le]
  rcases lt_or_ge (sideA p l 1 z) 0 with he|he
  · exact (div_neg_of_neg_of_pos he (h.cap_pos p)).trans (div_pos hA (g.cap_pos p))
  exact ha.positive_slope hz0 (by positivity) hz he
    (by linarith [mul_pos hm (zero_lt_one.trans h.hw)] : 0 < m*w+1)
    (div_pos (sub_pos.mpr h.hw) (zero_lt_one.trans h.hl))
    (add_le_add_right (mul_le_mul_of_nonneg_left hw.le hm.le) 1)
    (div_le_div_of_nonneg_right (sub_le_sub_right hw.le 1) (zero_lt_one.trans h.hl).le)
    (h.cap_pos p) (g.cap_pos p) h.capacity_high g.capacity_high

theorem TopPair.slope_low_pos (h : TopPair p l m u v z w) (g : TopPair p l m a b Z W)
    (ht : p < 2) (hab : b < v) (hA : 0 ≤ sideA p l (-1) W) :
    sideA p l (-1) w/capacity p u v z w < sideA p l (-1) W/capacity p a b Z W := by
  obtain ⟨hz,hw⟩ := g.ordered h hab
  have ha : Active p l (-1) := ⟨h.hp,h.hl,Or.inr ⟨ht,rfl⟩⟩
  have hz0 := h.hz
  have hw0 := zero_lt_one.trans h.hw
  have hw1 : 0 < w+ -1 := by linarith [h.hw]
  have hm := zero_lt_one.trans h.hm
  have hl := zero_lt_one.trans h.hl
  rcases lt_or_ge (sideA p l (-1) w) 0 with he|he
  · exact (div_neg_of_neg_of_pos he (h.cap_pos p)).trans_le (div_nonneg hA (g.cap_pos p).le)
  exact ha.positive_slope hw0 hw1 hw he
    (pos_of_mul_pos_right h.factor_pos h.hu.le)
    (div_pos (show 0 < z+1 by positivity) hl)
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hz.le hm.le) 1)
    (div_le_div_of_nonneg_right (add_le_add_right hz.le 1) hl.le)
    (h.cap_pos p) (g.cap_pos p) h.capacity_low g.capacity_low

end
end StarProof

import StarProof.OptimalBranch

namespace StarProof
noncomputable section
open Set
variable {p l m u v z w a b Z W : ℝ}

lemma TopPair.left_side (h : TopPair p l m u v z w) : Side p l m 1 :=
  ⟨h.hp,h.hl,h.hm,Or.inl rfl⟩

lemma TopPair.right_side (h : TopPair p l m u v z w) : Side p l m (-1) :=
  ⟨h.hp,h.hl,h.hm,Or.inr rfl⟩

lemma Pair.shift (h : Pair m u v z w) (g : Pair m a b Z W) (hab : v < b) :
    v*(m*W- -1) < u*(m*Z-1) := by
  have e : a < u := by linarith only [h.total,g.total,hab]
  have hw : 0 < m*W- -1 := by
    linarith only [mul_pos (zero_lt_one.trans g.hm) (zero_lt_one.trans g.hw)]
  have hz := pos_of_mul_pos_right g.factor_pos g.hu.le
  exact (mul_lt_mul_of_pos_right hab hw).trans
    (g.line.symm.trans_lt (mul_lt_mul_of_pos_right e hz))

lemma Pair.profile_ge (g : Pair m a b Z W) (hg : l ≤ amount p a b Z W) :
    0 ≤ profile p l m 1 Z + profile p l m (-1) W := by
  apply nonneg_of_mul_nonneg_right _ g.factor_pos
  rw [g.profile_eq]
  exact mul_nonneg (zero_lt_one.trans g.hm).le ((g.ge_iff p l).mpr hg)

theorem TopPair.larger_v (h : TopPair p l m u v z w) (g : Pair m a b Z W)
    (hab : v < b) (hg : l ≤ amount p a b Z W) :
    0 < sideT p l m 1 z ∧ sideT p l m (-1) w < 0 := by
  have hs : sideT p l m 1 z ≤ 0 → 0 ≤ sideT p l m (-1) w := by
    intro ht
    apply nonneg_of_mul_nonneg_right _ h.hv
    linarith only [h.slope_balance,mul_nonpos_of_nonneg_of_nonpos h.hu.le ht]
  have ht := ray_sign h.left_side h.right_side h.hu h.hv h.startZ h.startW g.startZ g.startW
    h.line (h.shift g hab) h.profile_zero h.profile_bound hs (g.profile_ge hg)
  refine ⟨ht,?_⟩
  apply lt_of_mul_lt_mul_left _ h.hv.le
  linarith only [h.slope_balance,mul_pos h.hu ht]

theorem TopPair.smaller_v (h : TopPair p l m u v z w) (g : Pair m a b Z W)
    (hab : b < v) (hg : l ≤ amount p a b Z W) :
    sideT p l m 1 z < 0 ∧ 0 < sideT p l m (-1) w := by
  have hs : sideT p l m (-1) w ≤ 0 → 0 ≤ sideT p l m 1 z := by
    intro ht
    apply nonneg_of_mul_nonneg_right _ h.hu
    linarith only [h.slope_balance,mul_nonpos_of_nonneg_of_nonpos h.hv.le ht]
  have hw : 0 < m*W- -1 := by
    linarith only [mul_pos (zero_lt_one.trans g.hm) (zero_lt_one.trans g.hw)]
  have hz := pos_of_mul_pos_right g.factor_pos g.hu.le
  have hu : u < a := by linarith only [h.total,g.total,hab]
  have hlt : u*(m*Z-1) < v*(m*W- -1) :=
    (mul_lt_mul_of_pos_right hu hz).trans (g.line.trans_lt (mul_lt_mul_of_pos_right hab hw))
  have ht := ray_sign h.right_side h.left_side h.hv h.hu h.startW h.startZ g.startW g.startZ
    h.line.symm hlt (by rw [add_comm,h.profile_zero])
    (fun x y hx hy he => by rw [add_comm]; exact h.profile_bound y x hy hx he.symm)
    hs (by rw [add_comm]; exact g.profile_ge hg)
  refine ⟨?_,ht⟩
  apply lt_of_mul_lt_mul_left _ h.hu.le
  linarith only [h.slope_balance,mul_pos h.hv ht]

theorem TopPair.amount_eq (h : TopPair p l m u v z w) : amount p u v z w = l :=
  (h.zero_iff p l).mp h.eq

theorem TopPair.ordered (h : TopPair p l m u v z w) (g : TopPair p l m a b Z W)
    (hab : v < b) : z < Z ∧ W < w := by
  obtain ⟨hz,hw⟩ := h.larger_v g.toPair hab g.amount_eq.ge
  obtain ⟨hZ,hW⟩ := g.smaller_v h.toPair hab h.amount_eq.ge
  constructor
  · by_contra! hle
    rcases hle.eq_or_lt with e|e
    · rw [e] at hZ; linarith
    exact not_le.mpr (h.left_side.down g.startZ e hZ.le) hz.le
  · by_contra! hle
    rcases hle.eq_or_lt with e|e
    · rw [e] at hw; linarith
    exact not_le.mpr (h.right_side.down h.startW e hw.le) hW.le

theorem TopPair.between {a' b' Z' W' : ℝ} (h : TopPair p l m u v z w)
    (g : Pair m a b Z W) (g' : Pair m a' b' Z' W') (h1 : b < v) (h2 : v < b') :
    min (amount p a b Z W) (amount p a' b' Z' W') < l := by
  by_contra! hh
  obtain ⟨hg,hg'⟩ := le_min_iff.mp hh
  exact (h.smaller_v g h1 hg).1.asymm (h.larger_v g' h2 hg').1

end
end StarProof

import StarProof.Euler
import Mathlib.Analysis.MeanInequalitiesPow

namespace StarProof
noncomputable section
open Finset Real
variable {p l t : ℝ} {m : ℕ} {y : Leaves m}

lemma phi_pos (hp : 1 < p) (ht : 0 ≤ t) : phi p t = t^(p-1) := by
  rcases ht.eq_or_lt with h|h
  · simp [← h,phi,Real.zero_rpow (by linarith : p-1 ≠ 0)]
  rw [phi,abs_of_pos h,← Real.rpow_add_one h.ne',show p-2+1=p-1 by ring]

lemma phi_neg (hp : 1 < p) (ht : t ≤ 0) : phi p t = -(-t)^(p-1) := by
  rw [← phi_pos hp (neg_nonneg.mpr ht)]
  simp [phi]

lemma over_one (hp : 1 < p) (ht : 1 < t) (l : ℝ) :
    slopeTerm p l t = l*t^(p-1)-(t-1)^(p-1) := by
  rw [slopeTerm,phi_pos hp (by linarith : 0 ≤ t),phi_pos hp (by linarith : 0 ≤ t-1)]

lemma below_zero (hp : 1 < p) (ht : t < 0) (l : ℝ) :
    slopeTerm p l t = (1-t)^(p-1)-l*(-t)^(p-1) := by
  rw [slopeTerm,phi_neg hp ht.le,phi_neg hp (by linarith : t-1 ≤ 0),
    show -(t-1)=1-t by ring]
  ring

lemma middle (hp : 1 < p) (ht : 0 ≤ t) (ht' : t ≤ 1) (l : ℝ) :
    slopeTerm p l t = l*t^(p-1)+(1-t)^(p-1) := by
  rw [slopeTerm,phi_pos hp ht,phi_neg hp (by linarith : t-1 ≤ 0),
    show -(t-1)=1-t by ring,sub_neg_eq_add]

theorem Optimal.big (hy : Optimal p y) : ∃ i, 1 < y i :=
  Cubic.large_positive ((Cubic.mean_one_iff y).mpr ((avg_iff y).mp hy.norm))

theorem Optimal.low (hy : Optimal p y) (hp : 1 < p) (hp2 : p < 2) (j : Fin m) :
    slopeTerm p (ratio p y) (y j) < 1 := by
  obtain ⟨L,he,hL⟩ := hy.euler hp
  rw [he]
  have hq : 0 < p-1 := by linarith
  by_contra! h
  have hall (i : Fin m) : 0 ≤ y i := by
    by_contra! hi
    have heq := he i
    rw [below_zero hp hi] at heq
    have ht := Real.rpow_add_le_add_rpow (p:=p-1) zero_le_one
      (neg_nonneg.mpr hi.le) hq.le (by linarith)
    rw [Real.one_rpow,← sub_eq_add_neg] at ht
    linarith [mul_lt_mul_of_pos_right hy.gt (rpow_pos_of_pos (neg_pos.mpr hi) (p-1))]
  obtain ⟨i,hi⟩ := hy.big
  have hs : ∑ _j : Fin m, (-1:ℝ) < ∑ j, phi p (y j-1) := by
    apply Finset.sum_lt_sum
    · intro k _
      rcases le_total (y k) 1 with hk|hk
      · rw [phi_neg hp (by linarith : y k-1 ≤ 0)]
        have h0 : 0 ≤ -(y k-1) := by linarith
        have hh := Real.rpow_le_rpow h0 (by linarith [hall k] : -(y k-1) ≤ 1) hq.le
        rw [one_rpow] at hh
        linarith
      · rw [phi_pos hp (by linarith : 0 ≤ y k-1)]
        linarith [Real.rpow_nonneg (sub_nonneg.mpr hk) (p-1)]
    · refine ⟨i,mem_univ _,?_⟩
      rw [phi_pos hp (sub_pos.mpr hi).le]
      linarith [Real.rpow_pos_of_pos (sub_pos.mpr hi) (p-1)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  nlinarith [Nat.cast_nonneg (α:=ℝ) m]

theorem Optimal.high (hy : Optimal p y) (hp2 : 2 < p) (j : Fin m) :
    ratio p y < slopeTerm p (ratio p y) (y j) := by
  have hp : 1 < p := by linarith
  obtain ⟨i,hi⟩ := hy.big
  rw [hy.stationary hp j i,over_one hp hi]
  have h := Real.add_rpow_le_rpow_add (p:=p-1) (sub_pos.mpr hi).le zero_le_one (by linarith)
  rw [sub_add_cancel,one_rpow] at h
  have hpos : 0 < ratio p y := by linarith [hy.gt]
  linarith [mul_le_mul_of_nonneg_left h hpos.le,
    mul_lt_mul_of_pos_right hy.gt (Real.rpow_pos_of_pos (sub_pos.mpr hi) (p-1))]

theorem Optimal.leaf_sign (hy : Optimal p y) (hp : 1 < p) (hp' : p ≠ 2) (j : Fin m) :
    y j < 0 ∨ 1 < y j := by
  by_contra! h
  have h0 := h.1
  have h1 := h.2
  have hr := sub_nonneg.mpr h1
  have h' : 1-y j ≤ 1 := by linarith
  have hpos : 0 < ratio p y := by linarith [hy.gt]
  rcases lt_or_gt_of_ne hp' with ht|ht
  · have H := hy.low hp ht j
    rw [middle hp h0 h1] at H
    have q : p-1 ≤ 1 := by linarith
    linarith [mul_le_mul_of_nonneg_left (self_le_rpow_of_le_one h0 h1 q) hpos.le,
      self_le_rpow_of_le_one hr h' q,mul_le_mul_of_nonneg_right hy.gt.le h0]
  · have H := hy.high ht j
    rw [middle hp h0 h1] at H
    have q : 1 ≤ p-1 := by linarith
    linarith [mul_le_mul_of_nonneg_left (rpow_le_self_of_le_one h0 h1 q) hpos.le,
      rpow_le_self_of_le_one hr h' q,mul_le_mul_of_nonneg_right hy.gt.le hr]

theorem Optimal.negative (hy : Optimal p y) (hp : 1 < p) (hp' : p ≠ 2) :
    ∃ j, y j < 0 := by
  by_contra! h
  have hall (j : Fin m) : 1 < y j := (hy.leaf_sign hp hp' j).resolve_left (not_lt.mpr (h j))
  obtain ⟨i,hi⟩ := hy.big
  have hs : ∑ j, term p (ratio p y) (y j) < ∑ _j : Fin m, (-1:ℝ) := by
    have hstep (j : Fin m) : term p (ratio p y) (y j) < -1 := by
      have hj := hall j
      have ha : 0 < y j := by linarith
      rw [term,abs_of_pos (sub_pos.mpr hj),abs_of_pos ha]
      have he := Real.add_rpow_le_rpow_add (sub_pos.mpr hj).le zero_le_one hp.le
      rw [sub_add_cancel,one_rpow] at he
      linarith [mul_lt_mul_of_pos_right hy.gt (rpow_pos_of_pos ha p)]
    exact sum_lt_sum (fun j _ => (hstep j).le) ⟨i,mem_univ _,hstep i⟩
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from Fin.pos i)
  linarith [hy.eq]

end
end StarProof

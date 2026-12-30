import StarProof.HighSlope
import StarProof.Negative

namespace StarProof
noncomputable section
open Real

variable {q l L W p m u v z w : ℝ}

theorem negative_B_size (hq : 0 < q) (hq' : q < 1) (hl : 1 < l)
    (hw : 1 < W) (hL : L=W^q-l*(W-1)^q) (hpos : 0 < L) (hB : W^q < (q*W+1)*L) :
    1-(1+q)*L ≤ q*(1-q)*(W-1)*L ∧ 1-(1+q)*L < L := by
  have hw0 := zero_lt_one.trans hw
  have hb := sub_pos.mpr hw
  have hq1 := sub_pos.mpr hq'
  have hp := rpow_pos_of_pos hw0 q
  have hwp := rpow_pos_of_pos hb q
  have hn : (q*W+1) ≤ (1+q+q*(1-q)*(W-1))*W^q := by
    have ht := tangent hq1 (by linarith) zero_lt_one hw0
    rw [one_rpow,one_rpow] at ht
    have he : W^(1-q)*W^q=W := by rw [← rpow_add hw0,sub_add_cancel,rpow_one]
    have h1 := mul_le_mul_of_nonneg_right ht (mul_pos hq hp).le
    rw [← mul_assoc,mul_comm (W^(1-q)) q,mul_assoc q,he] at h1
    linarith only [h1,one_lt_rpow hw hq]
  have hs : 1-(1+q)*L < q*(1-q)*(W-1)*L := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hB,mul_le_mul_of_nonneg_right hn hpos.le]
  have h0 : 0 < q*W+1 := by positivity
  have htemp : (q*W+1)*(W-1)^q < q*W*W^q := by
    have h1 := mul_lt_mul_of_pos_right hl hwp
    have h2 : L < W^q-(W-1)^q := by linarith
    linarith only [hB,mul_lt_mul_of_pos_left h2 h0]
  have ht := tangent hq hq' hb hw0
  rw [show W-(W-1)=1 by ring,mul_one] at ht
  have hr : W-1 < q^2*W := by
    apply lt_of_mul_lt_mul_right _ (rpow_pos_of_pos hb (q-1)).le
    have e : (W-1)^(q-1)*(W-1)=(W-1)^q := by rw [← rpow_add_one hb.ne',sub_add_cancel]
    linarith only [e,htemp,mul_le_mul_of_nonneg_left ht (mul_pos hq hw0).le]
  have hh : (1-q)*(W-1) < 1 := by
    have h3 : q^2*W < q*W := by nlinarith [mul_pos (mul_pos hq hq1) hw0]
    linarith
  have h4 : q*(1-q)*(W-1)<1 := by
    rw [mul_assoc]; exact mul_lt_one_of_nonneg_of_lt_one_left hq.le hq' hh.le
  exact ⟨hs.le,hs.trans (mul_lt_of_lt_one_left hpos h4)⟩

lemma TopPair.B_eq (h : TopPair p l m u v z w) :
    sideA p l (-1) w = w^(p-1)-((p-1)*w+1)*sideL p l 1 z := by
  rw [sideA_eq p l (zero_lt_one.trans h.hw) (by linarith [h.hw] : 0 < w+ -1),h.flip]
  ring

theorem TopPair.B_small (h : TopPair p l m u v z w) (ht : p < 2)
    (hB : sideA p l (-1) w < 0) :
    1-p*sideL p l 1 z ≤ (p-1)*(1-(p-1))*(w-1)*sideL p l 1 z ∧
      1-p*sideL p l 1 z < sideL p l 1 z := by
  have e : sideL p l 1 z = w^(p-1)-l*(w-1)^(p-1) := by
    have hh := h.flip
    rw [sideL,← sub_eq_add_neg] at hh
    linarith only [hh]
  rw [h.B_eq,sub_neg] at hB
  have hh := negative_B_size (sub_pos.mpr h.hp) (by linarith) h.hl h.hw e h.Lpos hB
  rwa [show 1+(p-1)=p by ring] at hh

theorem TopPair.A_add (h : TopPair p l m u v z w) (ht : p < 2)
    (hB : sideA p l (-1) w < 0) (hu : 1 ≤ u) :
    0 < sideA p l 1 z+sideL p l 1 z := by
  apply pos_of_mul_pos_right _ h.hu.le
  linarith only [h.AB, (h.B_small ht hB).2,
    mul_neg_of_pos_of_neg h.hv hB,mul_le_mul_of_nonneg_right hu h.Lpos.le]

end
end StarProof

import StarProof.Initial

namespace StarProof
noncomputable section
open Real Set
variable {p l m u v z w : ℝ} {k : ℕ}

lemma bounded_side (hp : 1 < p) (hl : 1 < l) :
    ∃ C : ℝ, ∀ w : ℝ, 1 < w → sideF p l (-1) w ≤ C := by
  have hp0 : 0 < p := by linarith
  let a := l^p⁻¹
  have ha : 1 < a := one_lt_rpow hl (inv_pos.mpr hp0)
  have ha0 := zero_lt_one.trans ha
  let t := a/(a-1)
  have ht : 0 < t := div_pos ha0 (sub_pos.mpr ha)
  refine ⟨t^p,?_⟩
  intro w hw
  have hw0 := zero_lt_one.trans hw
  have hw1 : 0 < w+ -1 := by linarith
  have hl0 := zero_lt_one.trans hl
  unfold sideF
  rcases le_total w t with h|h
  · exact (sub_le_self _ (by positivity)).trans (rpow_le_rpow hw0.le h hp0.le)
  have hwa : w ≤ a*(w+ -1) := by
    linarith only [(div_le_iff₀ (sub_pos.mpr ha)).mp h]
  have hh := rpow_le_rpow hw0.le hwa hp0.le
  rw [mul_rpow ha0.le hw1.le,show a^p=l from rpow_inv_rpow hl0.le hp0.ne'] at hh
  exact (sub_nonpos.mpr hh).trans (by positivity)

theorem fixed_positive_weight (hp : 1 < p) (hl : 1 < l)
    (h : Pair m u v z w) (hv : 1 < v)
    (hbig : u*(2/(l-1))^((p-1)⁻¹) < v) :
    amount p u v z w ≤ l := by
  have hu := h.hu
  have hz := h.hz
  have hw := h.hw
  have hv0 := h.hv
  have hp0 := zero_lt_one.trans hp
  have hq := sub_pos.mpr hp
  have hl' := sub_pos.mpr hl
  have hw0 := zero_lt_one.trans hw
  have hw1 : 0 < w+ -1 := by linarith
  have hl0 := zero_lt_one.trans hl
  let r := v/u
  have hr : 0 < r := div_pos hv0 hu
  have hrq : 2/(l-1) < r^(p-1) := by
    have hpos : 0 < 2/(l-1) := by positivity
    have e : (2/(l-1))^((p-1)⁻¹) < r := (lt_div_iff₀ hu).mpr (by linarith)
    have h1 := rpow_lt_rpow (by positivity) e hq
    rwa [rpow_inv_rpow hpos.le hq.ne'] at h1
  have hev : r*u = v := div_mul_cancel₀ _ hu.ne'
  have he : r*w < z := by
    apply lt_of_mul_lt_mul_right _ hu.le
    rw [mul_right_comm,hev]
    linarith only [h.balance]
  have hmul := mul_lt_mul_of_pos_left (rpow_lt_rpow (mul_pos hr hw0).le he hp0)
    (mul_pos hu hl')
  rw [mul_rpow hr.le hw0.le,show r^p=r^(p-1)*r by rw [← rpow_add_one hr.ne',sub_add_cancel]] at hmul
  have h3 : 2*v*w^p < u*(l-1)*z^p := by
    have h1 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hl').mp hrq)
      (show 0 < r*u*w^p by positivity)
    rw [← hev]
    linarith only [h1,hmul]
  have hf : sideF p l 1 z ≤ -(l-1)*z^p := by
    unfold sideF
    linarith only [mul_le_mul_of_nonneg_left
      (rpow_le_rpow hz.le (show z ≤ z+1 by linarith) hp0.le) hl0.le]
  have hg : sideF p l (-1) w ≤ w^p := sub_le_self _ (by positivity)
  apply (h.le_iff p l).mp
  unfold level
  linarith only [h3,mul_le_mul_of_nonneg_left hf hu.le,mul_le_mul_of_nonneg_left hg hv0.le,
    one_lt_mul_of_lt_of_le hv (one_lt_rpow hw hp0).le]

theorem fixed_tail (hp : 1 < p) (hp' : p ≠ 2) (hl : 1 < l) (hk : 1 ≤ k) :
    ∃ N : ℝ, ∀ n : ℝ, N < n → Λ p k n ≤ l := by
  obtain ⟨C,hC⟩ := bounded_side hp hl
  let N := max (start k) (max (3+k+k*C) (3+k+k*(2/(l-1))^((p-1)⁻¹)))
  refine ⟨N,?_⟩
  intro n hn
  have hn' := (max_lt_iff.mp hn)
  have hf : Feasible n k := ⟨hk,hn'.1⟩
  obtain ⟨z,w,h⟩ := top_exists hp hp' hf
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn'.2
  rw [← h.amount_eq]
  rcases lt_or_gt_of_ne hp' with ht|ht
  · apply fixed_positive_weight hp hl h.toPair
    · simp only [V,if_pos ht]
      have hs := hf.2
      unfold start at hs
      linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
    · simp only [U,V,if_pos ht]
      linarith
  · apply (h.le_iff p l).mp
    have hz := h.hz
    have hz1 : sideF p l 1 z ≤ -1 := by
      have hh := add_rpow_le_rpow_add hz.le zero_le_one hp.le
      rw [one_rpow] at hh
      unfold sideF
      linarith [mul_lt_mul_of_pos_right hl (rpow_pos_of_pos (by positivity : 0 < z+1) p)]
    have hh := mul_le_mul_of_nonneg_left hz1 h.hu.le
    have hh' := mul_le_mul_of_nonneg_left (hC w h.hw) h.hv.le
    simp only [level,U,V,if_neg (not_lt.mpr ht.le)] at hh hh' ⊢
    linarith only [hh,hh',h₁]

end
end StarProof

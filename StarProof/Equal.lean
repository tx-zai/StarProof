import StarProof.Direction

namespace StarProof
noncomputable section
open Real Set

lemma increment {p b Z : ℝ} (hp : 1 < p) (hb : 0 < b) (h : b+1 < Z) :
    (b+1)^p-b^p < (Z+1)^p-Z^p := by
  have hz : 0 < Z := by linarith
  have aux (x : ℝ) (hx : 0 < x) :
      ∃ c ∈ Ioo x (x+1), p*c^(p-1) = (x+1)^p-x^p := by
    have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun r : ℝ => r^p) (p*t^(p-1)) t := by
      rw [rpow_sub_one ht.ne',← mul_div_assoc]
      exact rpow_diff p ht
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun r => r^p) (fun r => p*r^(p-1))
      (show x < x+1 by linarith)
      (fun r hr => (hd r (hx.trans_le hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => hd r (hx.trans hr.1))
    exact ⟨c,hc,by simpa using he⟩
  obtain ⟨c,hc,he⟩ := aux b hb
  obtain ⟨d,hd,he'⟩ := aux Z hz
  rw [← he,← he']
  exact mul_lt_mul_of_pos_left (rpow_lt_rpow (hb.trans hc.1).le
    (hc.2.trans (h.trans hd.1)) (by linarith)) (by linarith)

variable {p Z b : ℝ} {m u : ℕ} {y : Leaves m}

theorem Split.gain (h : Split p y u u Z b) (hy : Optimal p y)
    (hp : 1 < p) (hz' : b+1 < Z) :
    (u:ℝ)*(ratio p y-1)*(Z+1)^p < 1 := by
  have he := hy.eq
  have hb := h.hb
  have hz := h.hz
  have hu : (0:ℝ) < u := by exact_mod_cast h.hu
  rw [h.sum,term,term,add_sub_cancel_right,abs_of_pos hz,abs_of_pos (by positivity : 0 < Z+1),
    abs_of_neg (by linarith : -b-1 < 0),abs_neg,abs_of_pos hb,show -(-b-1)=b+1 by ring] at he
  have h1 := mul_lt_mul_of_pos_left (increment hp hb hz') hu
  have h2 : 0 < (u:ℝ)*(ratio p y-1)*b^p :=
    mul_pos (mul_pos hu (sub_pos.mpr hy.gt)) (Real.rpow_pos_of_pos hb _)
  linarith only [he,h1,h2]

/-- Exclusion of equal multiplicities for `1 < p < 2` by the tangent inequality at `Z`. -/
theorem Split.not_equal (h : Split p y u u Z b) (hy : Optimal p y)
    (hm : 3 ≤ m) (hp : 1 < p) (hp2 : p < 2) : False := by
  have hu : 2 ≤ u := by have := h.count; omega
  have hu2 : (2:ℝ) ≤ u := by exact_mod_cast hu
  have hu0 : (0:ℝ) < u := by linarith
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hz := h.hz
  have hb := h.hb
  have hz' : b+1 < Z := by
    apply lt_of_mul_lt_mul_left _ hu0.le
    linarith [h.balance hy]
  obtain ⟨L,hl,_,he,he',hδ⟩ := h.euler hy hp hp2.ne
  let q := p-1
  have hq : 0 < q := by unfold q; linarith
  have hq1 : q < 1 := by unfold q; linarith
  have hd := hδ hu
  rw [show p-2=q-1 by unfold q; ring] at hd
  change L = ratio p y * (Z+1)^q-Z^q at he
  change ((m:ℝ)+1)*L = 1-((u:ℝ)*Z^q-u*(b+1)^q) at he'
  have hs := mul_lt_mul_of_pos_left (rpow_lt_rpow (by positivity : 0 ≤ b+1) hz' hq) hu0
  have hsmall : Z^(q-1) < 1/2 := by nlinarith
  have ht := tangent hq hq1 hz zero_lt_one
  rw [one_rpow] at ht
  have hz0 := Real.rpow_pos_of_pos hz (q-1)
  have hzq : Z^(q-1)*Z=Z^q := by rw [← Real.rpow_add_one hz.ne',sub_add_cancel]
  rw [← hzq] at ht
  have hbig : 1/2 < (1-q)*Z^(q-1)*Z := by
    have hmid : q*Z^(q-1) < 1/2 := (mul_lt_of_lt_one_left hz0 hq1).trans hsmall
    have hid : (1-q)*Z^(q-1)*Z = Z^(q-1)*Z + q*Z^(q-1)*(1-Z) - q*Z^(q-1) := by ring
    rw [hid]
    exact lt_sub_iff_add_lt.mpr ((add_lt_add_left hmid (1/2)).trans_le ((show (1:ℝ)/2+1/2 ≤ 1 by norm_num).trans ht))
  have ht' := tangent hq hq1 hz (show 0 < Z+1 by positivity)
  have hg : (1-q)*Z^(q-1) ≤ (ratio p y-1)*(Z+1)^q := by linarith
  have h1 : 1/2 < (ratio p y-1)*(Z+1)^p := by
    rw [show (Z+1)^p = (Z+1)^q*(Z+1) by
      rw [← Real.rpow_add_one (by positivity : Z+1 ≠ 0)]; simp [q],← mul_assoc]
    exact hbig.trans_le ((mul_le_mul_of_nonneg_left
      (show Z ≤ Z+1 by linarith) (mul_nonneg (sub_nonneg.mpr hq1.le) hz0.le)).trans
      (mul_le_mul_of_nonneg_right hg (by positivity)))
  have hupp := h.gain hy hp hz'
  linarith [mul_lt_mul_of_pos_left h1 hu0]

end
end StarProof

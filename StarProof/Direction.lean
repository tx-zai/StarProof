import StarProof.Counts

namespace StarProof
noncomputable section
open Real Set

lemma tangent {q z t : ℝ} (hq : 0 < q) (hq1 : q < 1) (hz : 0 < z) (ht : 0 < t) :
    t^q ≤ z^q+q*z^(q-1)*(t-z) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun r : ℝ => r^q) (q*x^(q-1)) x := by
    rw [rpow_sub_one hx.ne',← mul_div_assoc]
    exact rpow_diff q hx
  rcases lt_trichotomy z t with h|h|h
  · obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x => x^q) (fun x => q*x^(q-1)) h
      (fun x hx => (hd x (hz.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (hz.trans hx.1))
    have hle := mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg hz hc.1 (by linarith : q-1<0)) hq
    rw [he,div_lt_iff₀ (sub_pos.mpr h)] at hle
    linarith
  · simp [h]
  · obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x => x^q) (fun x => q*x^(q-1)) h
      (fun x hx => (hd x (ht.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (ht.trans hx.1))
    have hle := mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg (ht.trans hc.1) hc.2
      (by linarith : q-1<0)) hq
    rw [he,lt_div_iff₀ (sub_pos.mpr h)] at hle
    linarith

variable {p Z b : ℝ} {m u v : ℕ} {y : Leaves m}

/-- For small exponents the tangent inequality at Z and at 1 replaces the
argument about the concavity of finite differences in the manuscript. -/
theorem Split.direction_low (h : Split p y u v Z b) (hy : Optimal p y)
    (hp : 1 < p) (hp2 : p < 2) : u ≤ v := by
  by_contra! hlt
  obtain ⟨L,hL,_,_,he,_⟩ := h.euler hy hp hp2.ne
  have hb := h.hb
  have hz := h.hz
  have hs := h.balance hy
  let q := p-1
  have hq : 0 < q := by unfold q; linarith
  have hq1 : q < 1 := by unfold q; linarith
  have h₁ := tangent hq hq1 hz (show 0 < b+1 by positivity)
  have h₂ := tangent hq hq1 hz zero_lt_one
  rw [one_rpow] at h₂
  have hoff : (v:ℝ)+1 ≤ u := by exact_mod_cast hlt
  have ht : 0 ≤ Z^q-q*Z^(q-1)*Z := by
    rw [mul_assoc q,← rpow_add_one hz.ne',sub_add_cancel]
    nlinarith [rpow_pos_of_pos hz q]
  have h3 := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) v)
  have h4 := mul_le_mul_of_nonneg_right hoff ht
  have h5 := congrArg (fun x => q*Z^(q-1)*x) hs
  dsimp only at h5
  have h6 : 0 < ((m:ℝ)+1)*L := by positivity
  change ((m:ℝ)+1)*L = 1-((u:ℝ)*Z^q-v*(b+1)^q) at he
  linarith only [he,h₂,h3,h4,h5,h6]

theorem Split.direction_high (h : Split p y u v Z b) (hy : Optimal p y)
    (hp2 : 2 < p) : v < u := by
  by_contra! hle
  obtain ⟨L,hL,_,_,he,_⟩ := h.euler hy (by linarith) hp2.ne'
  have hb := h.hb
  have hz := h.hz
  have hs := h.balance hy
  have hu : (0:ℝ) < u := by exact_mod_cast h.hu
  have hv : (0:ℝ) < v := by exact_mod_cast h.hv
  have hle' : (u:ℝ) ≤ v := by exact_mod_cast hle
  have hw : 1 < b+1 := by linarith
  have hb1 : 0 < b+1 := by linarith
  have hz' : b+1 < Z := by
    apply lt_of_mul_lt_mul_left _ hu.le
    linarith [mul_le_mul_of_nonneg_right hle' hb1.le]
  have h2 : 0 < p-2 := by linarith
  have hm := mul_le_mul_of_nonneg_left (Real.rpow_lt_rpow hb1.le hz' h2).le
    (show 0 ≤ (u:ℝ)*Z by positivity)
  have h3 := congrArg (fun x => x*(b+1)^(p-2)) hs
  dsimp only at h3
  have ha (t : ℝ) (ht : 0 < t) : t^(p-1)=t^(p-2)*t := by
    rw [← Real.rpow_add_one ht.ne',show p-2+1=p-1 by ring]
  rw [ha _ hz,ha _ hb1] at he
  linarith only [he,hm,h3,one_lt_rpow hw h2,show 0 < ((m:ℝ)+1)*L by positivity]

end
end StarProof

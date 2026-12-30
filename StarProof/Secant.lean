import StarProof.Ratio

/-! Comparison of distinct negative stationary roots for `q > 1`.
On `r > 1`, the function `g(r) = (r^q-r)/(r^q-1)` increases and `g(r)/(r+1)` decreases. -/
namespace StarProof
noncomputable section
open Real Set
variable {q x A B : ℝ}

def secG (q x : ℝ) := (x^q-x)/(x^q-1)

lemma auxH_neg (hq : 1 < q) (hx : 1 < x) : auxH q x < 0 := by
  have hm : StrictAntiOn (auxH q) (Ici 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 1)
    · intro t ht
      exact (auxH_deriv q (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    have ht0 : 0 < t := by linarith
    have hq0 : 0 < q := by linarith
    have htz : t < t^q := by simpa using rpow_lt_rpow_of_exponent_lt ht hq
    rw [(auxH_deriv q ht0).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr htz))
      (xpow_gt (by linarith) ht)) (by positivity)
  have hh := hm (show (1:ℝ) ∈ Ici 1 from le_refl (1:ℝ)) hx.le hx
  simpa [auxH] using hh

theorem tangent_high {z t : ℝ} (hq : 1 < q) (hz : 0 < z) (ht : 0 < t) (hne : z ≠ t) :
    z^q + q*z^(q-1)*(t-z) < t^q := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun r : ℝ => r^q) (q*x^(q-1)) x := by
    rw [rpow_sub_one hx.ne',← mul_div_assoc]
    exact rpow_diff q hx
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x => x^q) (fun x => q*x^(q-1)) h
      (fun x hx => (hd x (hz.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (hz.trans hx.1))
    have hle := mul_lt_mul_of_pos_left (rpow_lt_rpow hz.le hc.1 (sub_pos.mpr hq))
      (show 0 < q by linarith)
    rw [he,lt_div_iff₀ (sub_pos.mpr h)] at hle
    linarith
  · obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x => x^q) (fun x => q*x^(q-1)) h
      (fun x hx => (hd x (ht.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (ht.trans hx.1))
    have hle := mul_lt_mul_of_pos_left (rpow_lt_rpow (ht.trans hc.1).le hc.2 (sub_pos.mpr hq))
      (show 0 < q by linarith)
    rw [he,div_lt_iff₀ (sub_pos.mpr h)] at hle
    linarith

lemma secG_deriv (hq : 1 < q) (hx : 1 < x) :
    HasDerivAt (secG q) ((q*x^q/x*(x-1)-(x^q-1))/(x^q-1)^2) x := by
  have hd := rpow_diff q (show 0 < x by linarith)
  have hz := sub_pos.mpr (Real.one_lt_rpow hx (show 0 < q by linarith))
  have h := (hd.sub (hasDerivAt_id' x)).div (hd.sub_const 1) hz.ne'
  convert h using 1
  congr 1
  ring

lemma secG_pos (hq : 1 < q) (hx : 1 < x) : 0 < secG q x := by
  have h : x < x^q := by simpa using rpow_lt_rpow_of_exponent_lt hx hq
  exact div_pos (sub_pos.mpr h) (sub_pos.mpr (hx.trans h))

theorem secG_inc (hq : 1 < q) : StrictMonoOn (secG q) (Ioi 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 1)
  · exact fun _ hx => (secG_deriv hq hx).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Ioi,mem_Ioi] at ht
  have ht0 := zero_lt_one.trans ht
  have hz := sub_pos.mpr (Real.one_lt_rpow ht (show 0 < q by linarith))
  rw [(secG_deriv hq ht).deriv]
  apply div_pos _ (by positivity)
  have h := tangent_high hq ht0 zero_lt_one ht.ne'
  rw [rpow_sub_one ht0.ne',one_rpow,← mul_div_assoc] at h
  linarith

theorem secG_dec (hq : 1 < q) : StrictAntiOn (fun t => secG q t/(t+1)) (Ioi 1) := by
  have hd (t : ℝ) (ht : 1 < t) := (secG_deriv hq ht).div
    ((hasDerivAt_id' t).add_const 1) (by dsimp; linarith)
  apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
  · exact fun _ hx => (hd _ hx).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Ioi,mem_Ioi] at ht
  have ht0 := zero_lt_one.trans ht
  have hq0 : 0 < q := by linarith
  have hz := sub_pos.mpr (Real.one_lt_rpow ht hq0)
  have hp := Real.rpow_pos_of_pos ht0 q
  rw [(hd t ht).deriv]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have hid : (q*t^q/t*(t-1)-(t^q-1))/(t^q-1)^2*(t+1)-secG q t*1 =
      t^q*auxH q t/(q*(t^q-1)^2) := by
    unfold secG auxH
    field_simp
    ring
  rw [hid]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (auxH_neg hq ht)) (by positivity)

theorem secG_bound (hq : 1 < q) (ha : 1 < A) (hb : 1 < B) (hc : 2*A < A*B+1) :
    2*A*secG q B < (A*B+1)*secG q A := by
  have ha0 : 0 < A := by linarith
  have hb0 : 0 < B := by linarith
  rcases le_or_gt B A with h|h
  · exact (mul_le_mul_of_nonneg_left ((secG_inc hq).monotoneOn hb ha h)
      (by positivity : 0 ≤ 2*A)).trans_lt (mul_lt_mul_of_pos_right hc (secG_pos hq ha))
  have hh := secG_dec hq ha hb h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hh
  have h₁ : 2*A*(B+1) < (A*B+1)*(A+1) := by
    linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr (one_lt_mul_of_lt_of_le ha hb.le))]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ A+1)
  linarith only [mul_lt_mul_of_pos_left hh (by positivity : 0 < 2*A),
    mul_lt_mul_of_pos_right h₁ (secG_pos hq ha)]

end
end StarProof

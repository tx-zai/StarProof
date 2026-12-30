import StarProof.Secant

namespace StarProof
noncomputable section
open Real

theorem secant_algebra {q A B : ℝ} (hq : 1 < q) (ha : 1 < A) (hb : 1 < B)
    (hc : 2*A < A*B+1) :
    (A-1)*(A^q*B^q-1)*(A*B+1) < (A^q-1)*(A*B-1)*(A*B^q+1) := by
  have h := secG_bound hq ha hb hc
  have hq0 : 0 < q := by linarith
  unfold secG at h
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff₀
    (sub_pos.mpr (one_lt_rpow hb hq0)) (sub_pos.mpr (one_lt_rpow ha hq0))] at h
  linarith only [h]

lemma root_polynomial {A B U V b c l H K : ℝ}
    (ha : 1 < A) (hb : 0 < b) (hu : 1 < U) (hv : 1 < V)
    (hH : 0 < H) (hK : 0 < K)
    (hab : A*b*(1+c)=c*(1+b)) (he : A*B*b=c)

    (hl : (U*V-1)*l = (U-1)*K*(1+c)) (hk : K*(1+c)=V*H*(1+b))
    (hsec : (A-1)*(U*V-1)*(A*B+1) < (U-1)*(A*B-1)*(A*V+1)) :
    (b+c)*H*K < l*(c*K+b*H) := by
  have h1 : (A-1)*(1+c) = A*B-1 := by
    apply mul_right_cancel₀ hb.ne'
    linarith only [hab,he]
  rw [← h1] at hsec
  have h2 : (U*V-1)*(A*B+1) < (U-1)*(1+c)*(A*V+1) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ha).le
    linarith only [hsec]
  have h3 : (U*V-1)*(b+c) < (U-1)*(c*V*(1+b)+b*(1+c)) := by
    have he' := mul_lt_mul_of_pos_right h2 hb
    have e : (A*B+1)*b=b+c := by linarith
    have e' : (1+c)*(A*V+1)*b=c*V*(1+b)+b*(1+c) := by
      have h := congrArg (fun t => t*V) hab
      dsimp only at h
      linarith only [h]
    rw [mul_assoc (U*V-1),e,mul_assoc (U-1),mul_assoc (U-1),e'] at he'
    exact he'
  have hi : (U*V-1)*l = (U-1)*V*H*(1+b) := by
    rw [hl,mul_assoc (U-1),hk]
    ring
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (one_lt_mul_of_lt_of_le hu hv.le)).le
  have hi' := congrArg (fun t => t*c*K) hi
  have hl' := congrArg (fun t => t*b*H) hl
  dsimp only at hi' hl'
  linarith only [hi',hl',mul_lt_mul_of_pos_right h3 (mul_pos hH hK)]

/-- Strict inequality for two distinct negative roots of the stationary equation. -/
theorem roots_bound {q b c l R : ℝ} (hq : 1 < q) (hb : 0 < b) (hbc : b < c)
    (hc : 1 < c)
    (h1 : l = (1+b)^q-R*b^q) (h2 : l = (1+c)^q-R*c^q) :
    (b+c)*(1+b)^(q-1)*(1+c)^(q-1) <
      l*(c*(1+c)^(q-1)+b*(1+b)^(q-1)) := by
  let A := c*(1+b)/(b*(1+c))
  let B := (1+c)/(1+b)
  have hc0 := hb.trans hbc
  have ha : 1 < A := (one_lt_div (by positivity : 0 < b*(1+c))).mpr (by linarith)
  have hB : 1 < B := (one_lt_div (by positivity : 0 < 1+b)).mpr (by linarith)
  have ha0 := zero_lt_one.trans ha
  have hB0 := zero_lt_one.trans hB
  have hv : A*B*b=c := by unfold A B; field_simp; ring
  have hab : A*b*(1+c)=c*(1+b) := by unfold A; field_simp; ring
  have hBB : B*(1+b)=1+c := div_mul_cancel₀ _ (by positivity)
  have hlt : 2*A < A*B+1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ b*(1+c))
    have e := congrArg (fun t => t*(1+c)) hv
    dsimp only at e
    linarith only [hab,e,mul_pos (sub_pos.mpr hbc) (sub_pos.mpr hc)]
  have hq0 : 0 < q := by linarith
  have hx := congrArg (fun t : ℝ => t^q) hv
  have hy := congrArg (fun t : ℝ => t^q) hBB
  dsimp only at hx hy
  rw [mul_rpow (mul_nonneg ha0.le hB0.le) hb.le,mul_rpow ha0.le hB0.le] at hx
  rw [mul_rpow hB0.le (by positivity)] at hy
  have he (x : ℝ) (ht : 0 < x) : x^(q-1)*x=x^q := by
    rw [← rpow_add_one ht.ne',sub_add_cancel]
  apply root_polynomial ha hb (one_lt_rpow ha hq0) (one_lt_rpow hB hq0)
    (by positivity) (by positivity) hab hv _ _ (secant_algebra hq ha hB hlt)
  · rw [mul_assoc (A^q-1),he _ (by positivity)]
    have h := congrArg (fun t => t*(A^q*B^q)) h1
    have h' := congrArg (fun t => t*R) hx
    have h'' := congrArg (fun t => t*A^q) hy
    dsimp only at h h' h''
    linarith only [h,h2,h',h'']
  · rw [he _ (by positivity),mul_assoc,he _ (by positivity),hy]

end
end StarProof

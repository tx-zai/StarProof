import StarProof.Uniqueness

/-! A direct calculus substitute for the hyperbolic comparison, valid on both
sides of 2 up to (but not including) 3. -/
namespace StarProof
noncomputable section
open Set Real

def auxH (s x : ℝ) := s * (s*(x-x⁻¹) - (x^s-(x^s)⁻¹))
def auxG (s x : ℝ) := (-s) * ((x-1)*(x^s+1)/(x*x^s-1))
variable {s x : ℝ}

lemma rpow_diff (s : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t^s) (s*x^s/x) x := by
  have h := (hasDerivAt_id' x).rpow_const (p:=s) (Or.inl hx.ne')
  rwa [one_mul,rpow_sub_one hx.ne',← mul_div_assoc] at h

lemma auxH_deriv (s : ℝ) (hx : 0 < x) :
    HasDerivAt (auxH s) (s^2*(x-x^s)*(x*x^s-1)/(x^2*x^s)) x := by
  have hz := rpow_pos_of_pos hx s
  have dx := hasDerivAt_id' x
  have dz := rpow_diff s hx
  have hd := ((((dx.sub (dx.inv hx.ne')).const_mul s).sub
    (dz.sub (dz.inv hz.ne'))).const_mul s)
  convert hd using 1
  field_simp
  ring

lemma xpow_gt (hs : -1 < s) (hx : 1 < x) : 0 < x*x^s-1 := by
  have hx0 : 0 < x := by linarith
  rw [mul_comm,← rpow_add_one hx0.ne']
  exact sub_pos.mpr (one_lt_rpow hx (by linarith))

lemma auxH_pos (hs : -1 < s) (hs' : s < 1) (hs0 : s ≠ 0) (hx : 1 < x) :
    0 < auxH s x := by
  have hm : StrictMonoOn (auxH s) (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    · intro t ht
      exact (auxH_deriv s (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    have ht0 : 0 < t := by linarith
    have htz : t^s < t := by simpa using rpow_lt_rpow_of_exponent_lt ht hs'
    rw [(auxH_deriv s ht0).deriv]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hs0) (sub_pos.mpr htz))
      (xpow_gt hs ht)) (by positivity)
  have hh := hm (show (1:ℝ) ∈ Ici 1 from le_refl (1:ℝ)) hx.le hx
  simpa [auxH] using hh

lemma auxG_deriv (hs : -1 < s) (hx : 1 < x) :
    HasDerivAt (auxG s) (x^s*auxH s x/(x*x^s-1)^2) x := by
  have hx0 : 0 < x := by linarith
  have hz := rpow_pos_of_pos hx0 s
  have dx := hasDerivAt_id' x
  have dz := rpow_diff s hx0
  have hd := ((((dx.sub_const 1).mul (dz.add_const 1)).div
    ((dx.mul dz).sub_const 1) (xpow_gt hs hx).ne').const_mul (-s))
  convert hd using 1
  unfold auxH
  rw [← mul_div_assoc]
  congr 1
  field_simp
  ring

theorem auxG_mono (hs : -1 < s) (hs' : s < 1) (hs0 : s ≠ 0) :
    StrictMonoOn (auxG s) (Ioi 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 1)
  · exact fun _ hx => (auxG_deriv hs hx).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Ioi,mem_Ioi] at ht
  rw [(auxG_deriv hs ht).deriv]
  exact div_pos (mul_pos (rpow_pos_of_pos (by linarith) _) (auxH_pos hs hs' hs0 ht))
    (pow_pos (xpow_gt hs ht) _)

end
end StarProof

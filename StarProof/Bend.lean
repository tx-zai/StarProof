import StarProof.Later
namespace StarProof
noncomputable section
open Real Set

/-- Affine factor in the normalized stationarity equation after the substitution `x = 1/W`. -/
def linA (r a x : ℝ) := a+r*x
def bend (q l r a x : ℝ) :=
  1+(linA r a x)^q-l*(linA (r+1) a x)^q-l*(1-x)^q
def bendD (q l r a x : ℝ) :=
  q*(r*(linA r a x)^(q-1)-l*(r+1)*(linA (r+1) a x)^(q-1)+l*(1-x)^(q-1))
def bendDD (q l r a x : ℝ) :=
  q*(q-1)*(r^2*(linA r a x)^(q-2)-l*(r+1)^2*(linA (r+1) a x)^(q-2)-l*(1-x)^(q-2))

variable {r a q l x : ℝ}

lemma lin_deriv (q : ℝ) (h : 0 < linA r a x) :
    HasDerivAt (fun t => (linA r a t)^q) (q*r*(linA r a x)^(q-1)) x := by
  have H := (((hasDerivAt_id' x).const_mul r).const_add a).rpow_const (p:=q) (Or.inl h.ne')
  convert H using 1
  unfold linA; ring

lemma rev_deriv (q : ℝ) (h : x < 1) :
    HasDerivAt (fun t => (1-t)^q) (-q*(1-x)^(q-1)) x := by
  have H := ((hasDerivAt_id' x).const_sub 1).rpow_const (p:=q) (Or.inl (sub_pos.mpr h).ne')
  convert H using 1
  ring

lemma bend_deriv (q l : ℝ) (hr : 0 < r) (ha : 0 < a) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (bend q l r a) (bendD q l r a x) x := by
  have hx0 := hx.1
  have h := lin_deriv q (by unfold linA; positivity : 0 < linA r a x)
  have h' := lin_deriv q (by unfold linA; positivity : 0 < linA (r+1) a x)
  have hd := ((h.const_add 1).sub (h'.const_mul l)).sub ((rev_deriv q hx.2).const_mul l)
  convert hd using 1
  unfold bendD
  ring

lemma bendD_deriv (q l : ℝ) (hr : 0 < r) (ha : 0 < a) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (bendD q l r a) (bendDD q l r a x) x := by
  have hx0 := hx.1
  have h := lin_deriv (q-1) (by unfold linA; positivity : 0 < linA r a x)
  have h' := lin_deriv (q-1) (by unfold linA; positivity : 0 < linA (r+1) a x)
  have hd := (((h.const_mul r).sub (h'.const_mul (l*(r+1)))).add
    ((rev_deriv (q-1) hx.2).const_mul l)).const_mul q
  convert hd using 1
  rw [show q-1-1=q-2 by ring]
  unfold bendDD
  ring

lemma bendDD_ne (hq : 0 < q) (hq' : q ≠ 1) (hl : 1 < l)
    (hr : 0 < r) (ha : 0 < a) (hx : x ∈ Ioo (0:ℝ) 1) : bendDD q l r a x ≠ 0 := by
  let s := linA r a x
  let t := linA (r+1) a x
  have hx0 := hx.1
  have ht : s < t := by unfold s t linA; linarith
  have hs : 0 < s := by unfold s linA; positivity
  have ht0 := hs.trans ht
  have h1 : r*t < (r+1)*s := by unfold s t linA; linarith
  have h2 : (r*t)^2 < ((r+1)*s)^2 := by
    nlinarith only [h1,mul_pos (sub_pos.mpr h1) (show 0 < (r+1)*s+r*t by positivity)]
  rw [mul_pow,mul_pow] at h2
  have h3 : r^2*s^(q-2) < (r+1)^2*t^(q-2) := by
    rw [rpow_sub hs,rpow_sub ht0,rpow_two,rpow_two,← mul_div_assoc,← mul_div_assoc,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have hh := mul_lt_mul_of_pos_right h2 (rpow_pos_of_pos hs q)
    have hh' := mul_lt_mul_of_pos_left (rpow_lt_rpow hs.le ht hq) (by positivity : 0 < (r+1)^2*s^2)
    linarith only [hh,hh']
  unfold bendDD
  apply mul_ne_zero (mul_ne_zero hq.ne' (sub_ne_zero.mpr hq'))
  change r^2*s^(q-2)-l*(r+1)^2*t^(q-2)-l*(1-x)^(q-2) ≠ 0
  have h4 := mul_lt_mul_of_pos_right hl (show 0 < (r+1)^2*t^(q-2) by positivity)
  have h5 := mul_pos (zero_lt_one.trans hl) (rpow_pos_of_pos (sub_pos.mpr hx.2) (q-2))
  linarith only [h3,h4,h5]

lemma rolle_inside {f g : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (g t) t)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (he : f a = f b) :
    ∃ t ∈ Ioo a b, g t = 0 := by
  obtain ⟨t,ht,he'⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun z hz => (h z ⟨ha.trans_le hz.1,hz.2.trans_lt hb⟩).continuousAt.continuousWithinAt)
    (fun z hz => h z ⟨ha.trans hz.1,hz.2.trans hb⟩)
  exact ⟨t,ht,by rwa [he,sub_self,zero_div] at he'⟩

theorem bend_no_three (hq : 0 < q) (hq' : q ≠ 1) (hl : 1 < l)
    (hr : 0 < r) (ha : 0 < a) {x y z : ℝ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hz : z < 1)
    (e1 : bend q l r a x = 0) (e2 : bend q l r a y = 0) (e3 : bend q l r a z = 0) :
    False := by
  have hd := fun t => bend_deriv (x:=t) q l hr ha
  obtain ⟨u,hu,eu⟩ := rolle_inside hd hx hxy (hyz.trans hz) (e1.trans e2.symm)
  obtain ⟨v,hv,ev⟩ := rolle_inside hd (hx.trans hxy) hyz hz (e2.trans e3.symm)
  obtain ⟨w,hw,ew⟩ := rolle_inside (fun t => bendD_deriv (x:=t) q l hr ha)
    (hx.trans hu.1) (hu.2.trans hv.1) (hv.2.trans hz) (eu.trans ev.symm)
  exact bendDD_ne hq hq' hl hr ha ⟨(hx.trans hu.1).trans hw.1,hw.2.trans (hv.2.trans hz)⟩ ew

end
end StarProof

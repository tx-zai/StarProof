import StarProof.Active
namespace StarProof
noncomputable section
open Set Real

lemma strict_ratio {f g df dg : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (h : ∀ t ∈ Icc x y, HasDerivAt f (df t) t ∧ HasDerivAt g (dg t) t ∧
       0 < g t ∧ 0 < df t*g t-f t*dg t) :
    f x*g y < f y*g x := by
  have hd (t : ℝ) (ht : t ∈ Icc x y) := (h t ht).1.div (h t ht).2.1 (h t ht).2.2.1.ne'
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun t => f t/g t)
    (fun t => (df t*g t-f t*dg t)/(g t)^2) hxy
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  obtain ⟨hp,hpos⟩ := (h c (Ioo_subset_Icc_self hc)).2.2
  have hh := div_pos hpos (pow_pos hp 2)
  rw [he] at hh
  exact (div_lt_div_iff₀ (h x (left_mem_Icc.mpr hxy.le)).2.2.1
    (h y (right_mem_Icc.mpr hxy.le)).2.2.1).mp
    (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hh))

variable {p l d x y : ℝ}

lemma Active.pow_compare (h : Active p l d) (hx : 0 < x) (ha : 0 < x+d) (hxy : x < y) :
    sideA p l d x*(y+d)^(p-1) < sideA p l d y*(x+d)^(p-1) := by
  apply strict_ratio (f:=sideA p l d) (g:=fun t => (t+d)^(p-1))
    (df:=fun t => p*t*(p-1)*sideD p l d t)
    (dg:=fun t => (p-1)*(t+d)^(p-2)) hxy
  intro t ht
  have ht0 := hx.trans_le ht.1
  have ht1 : 0 < t+d := by linarith [ht.1]
  refine ⟨sideA_deriv h.hp l ht0 ht1,?_,rpow_pos_of_pos ht1 _,?_⟩
  · have H := ((hasDerivAt_id' t).add_const d).rpow_const (p:=p-1) (Or.inl ht1.ne')
    rwa [one_mul,show p-1-1=p-2 by ring] at H
  have he : (t+d)^(p-1)=(t+d)^(p-2)*(t+d) := by
    rw [← rpow_add_one ht1.ne',show p-2+1=p-1 by ring]
  rw [he]
  linarith only [mul_pos (mul_pos (sub_pos.mpr h.hp) (rpow_pos_of_pos ht1 (p-2)))
    (h.pow_gap ht0 ht1)]

lemma Active.L_compare (h : Active p l d) (hx : 0 < x) (ha : 0 < x+d) (hxy : x < y) :
    sideA p l d x*(sideL p l d y-d) < sideA p l d y*(sideL p l d x-d) := by
  apply strict_ratio (f:=sideA p l d) (g:=fun t => sideL p l d t-d)
    (df:=fun t => p*t*(p-1)*sideD p l d t)
    (dg:=fun t => (p-1)*sideD p l d t) hxy
  intro t ht
  have ht0 := hx.trans_le ht.1
  have ht1 : 0 < t+d := by linarith [ht.1]
  refine ⟨sideA_deriv h.hp l ht0 ht1,(sideL_deriv l ht0 ht1 p).sub_const d,
    sub_pos.mpr (h.L_gt ht0 ht1),?_⟩
  unfold sideA
  linarith only [mul_pos (mul_pos (sub_pos.mpr h.hp) (h.D_pos ht0 ht1)) (h.tangent_gap ht0 ht1)]

lemma Active.positive_slope (h : Active p l d) (hx : 0 < x) (ha : 0 < x+d) (hxy : x < y)
    (hA : 0 ≤ sideA p l d x) {P Q P' Q' D D' : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hp : P' ≤ P) (hq : Q' ≤ Q)
    (hd : 0 < D) (hd' : 0 < D')
    (he : D = P*(x+d)^(p-1)+Q*(sideL p l d x-d))
    (he' : D' = P'*(y+d)^(p-1)+Q'*(sideL p l d y-d)) :
    sideA p l d x/D < sideA p l d y/D' := by
  have hb : 0 < y+d := by linarith
  apply (div_lt_div_iff₀ hd hd').mpr
  rw [he,he']
  have h1 := mul_lt_mul_of_pos_left (h.pow_compare hx ha hxy) hP
  have h2 := mul_lt_mul_of_pos_left (h.L_compare hx ha hxy) hQ
  have h3 := mul_le_mul_of_nonneg_left hp
    (mul_nonneg hA (rpow_pos_of_pos hb (p-1)).le)
  have h4 := mul_le_mul_of_nonneg_left hq
    (mul_nonneg hA (sub_pos.mpr (h.L_gt (hx.trans hxy) hb)).le)
  linarith only [h1,h2,h3,h4]

end
end StarProof

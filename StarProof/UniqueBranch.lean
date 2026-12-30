import StarProof.Bend
namespace StarProof
noncomputable section
open Real Set

variable {p l m u v z w Z W : ℝ}

theorem Pair.bend_zero (h : Pair m u v z w)
    (he : sideL p l 1 z + sideL p l (-1) w = 0) :
    bend (p-1) l (1/u) (v/u) (1/w) = 0 := by
  have hw1 := h.hw
  have hw := zero_lt_one.trans hw1
  have hu := h.hu
  have hz := h.hz
  have e1 : linA (1/u) (v/u) (1/w) = z/w := by
    unfold linA
    apply mul_left_cancel₀ (mul_pos hu hw).ne'
    rw [mul_add,show u*w*(v/u)=v*w by field_simp; ring, show u*w*(1/u*(1/w))=1 by field_simp,
      show u*w*(z/w)=u*z by field_simp; ring]
    linarith only [h.balance]
  have e2 : linA (1/u+1) (v/u) (1/w) = (z+1)/w := by
    unfold linA at *
    rw [add_mul,← add_assoc,e1,one_mul,add_div]
  have e3 : 1-1/w=(w+ -1)/w := by field_simp; ring
  rw [bend,e1,e2,e3,div_rpow hz.le hw.le,div_rpow (by positivity) hw.le,
    div_rpow (by linarith) hw.le]
  apply mul_right_cancel₀ (rpow_pos_of_pos hw (p-1)).ne'
  simp only [sub_mul,add_mul,one_mul,zero_mul,mul_assoc,div_mul_cancel₀ _ (rpow_pos_of_pos hw (p-1)).ne']
  unfold sideL at he
  linarith only [he]

theorem zAt_deriv (u v w : ℝ) : HasDerivAt (zAt u v) (v/u) w := by
  simpa [zAt] using ((((hasDerivAt_id' w).const_mul v).const_add 1).div_const u)

lemma level_line_deriv (hp : 1 < p) (l v w : ℝ) (hu : 0 < u) :
    HasDerivAt (fun t => level p l u v (zAt u v t) t)
      (-p*v*(sideL p l 1 (zAt u v w)+sideL p l (-1) w)) w := by
  have dz := (sideF_deriv hp l 1 (zAt u v w)).comp w (zAt_deriv u v w)
  have hd := ((dz.const_mul u).const_add 1).add ((sideF_deriv hp l (-1) w).const_mul v)
  convert hd using 1
  field_simp
  ring

theorem TopPair.not_two (h : TopPair p l m u v z w) (g : TopPair p l m u v Z W)
    (hp' : p ≠ 2) (hlt : w < W) : False := by
  have hu := h.hu
  have hv := h.hv
  have hp := h.hp
  have hw := zero_lt_one.trans h.hw
  have hW := hw.trans hlt
  let f := fun t => level p l u v (zAt u v t) t
  let df := fun t => -p*v*(sideL p l 1 (zAt u v t)+sideL p l (-1) t)
  have hd (t : ℝ) : HasDerivAt f (df t) t := level_line_deriv hp l v t hu
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f df hlt
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hc0 := hw.trans hc.1
  dsimp only [f,df] at he
  rw [g.zEq,h.zEq,g.eq,h.eq,sub_zero,zero_div] at he
  have hc' := (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (zero_lt_one.trans hp).ne') hv.ne')
  have hm := pair_at h.hm hu hv h.total (h.hw.trans hc.1)
  exact bend_no_three (sub_pos.mpr hp) (by intro e; apply hp'; linarith : p-1 ≠ 1) h.hl
    (one_div_pos.mpr hu) (div_pos hv hu) (one_div_pos.mpr hW)
    (one_div_lt_one_div_of_lt hc0 hc.2) (one_div_lt_one_div_of_lt hw hc.1)
    ((div_lt_one hw).mpr h.hw) (g.bend_zero g.stationary) (hm.bend_zero hc')
    (h.bend_zero h.stationary)

/-- Uniqueness of the maximizing pair for positive real multiplicities. -/
theorem TopPair.unique (h : TopPair p l m u v z w) (g : TopPair p l m u v Z W)
    (hp' : p ≠ 2) : z = Z ∧ w = W := by
  have he := le_antisymm (le_of_not_gt (g.not_two h hp')) (le_of_not_gt (h.not_two g hp'))
  exact ⟨by rw [← h.zEq,← g.zEq,he],he⟩

end
end StarProof

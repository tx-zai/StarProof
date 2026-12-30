import StarProof.SmallIntercept
namespace StarProof
noncomputable section
open Real Set
variable {p l m z w u v Z W a b : ℝ}

lemma sideD_identity (p l : ℝ) (hz : 0 < z) :
    sideD p l 1 z * (z+1) = sideL p l 1 z - z^(p-2) := by
  have he (t : ℝ) (ht : 0 < t) : t^(p-2)*t=t^(p-1) := by
    rw [← rpow_add_one ht.ne',show p-2+1=p-1 by ring]
  unfold sideD sideL
  rw [sub_mul,mul_assoc,he _ (by positivity),← he z hz]
  ring

lemma TopPair.power_at (h : TopPair p l m u v z w) (ht : p < 2)
    (hB : sideA p l (-1) w < 0) (hu : 1 ≤ u) :
    z^(p-2) < (p-1)*sideL p l 1 z := by
  have hz := h.hz
  have ha := h.A_add ht hB hu
  rw [sideA_eq p l hz (by positivity : 0 < z+1),
    show z^(p-1)=z^(p-2)*z by rw [← rpow_add_one hz.ne',show p-2+1=p-1 by ring]] at ha
  apply lt_of_mul_lt_mul_right _ hz.le
  linarith only [ha]

lemma TopPair.L_increase (h : TopPair p l m u v z w)
    (hT : 0 < sideD p l 1 z) (hZ : z < Z) :
    sideL p l 1 z < sideL p l 1 Z := by
  have hz := h.hz
  have hd (t : ℝ) (ht : z ≤ t) :=
    sideL_deriv l (hz.trans_le ht) (show 0 < t+1 by linarith) p
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (sideL p l 1)
    (fun t => (p-1)*sideD p l 1 t) hZ
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => hd t ht.1.le)
  have hh := mul_pos (sub_pos.mpr h.hp) (h.left_side.delta_later h.startZ hc.1 hT.le)
  rw [he] at hh
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hZ)).mp hh)

theorem TopPair.log_gain (h : TopPair p l m u v z w) (ht : p < 2)
    (hB : sideA p l (-1) w < 0) (hu : 1 ≤ u)
    (hT : 0 < sideD p l 1 z) (hZ : z < Z) :
    (p-1)*(1-(p-1))*sideL p l 1 z*log ((Z+1)/(z+1)) ≤ sideL p l 1 Z-sideL p l 1 z := by
  let C := (p-1)*(1-(p-1))*sideL p l 1 z
  let f := fun t => sideL p l 1 t-C*log (t+1)
  let df := fun t => (p-1)*sideD p l 1 t-C/(t+1)
  have hz := h.hz
  have hd (t : ℝ) (hh : z ≤ t) : HasDerivAt f (df t) t := by
    have ht0 := hz.trans_le hh
    have ht1 : 0 < t+1 := by positivity
    have H := (sideL_deriv l ht0 ht1 p).sub
      ((((hasDerivAt_id' t).add_const 1).log ht1.ne').const_mul C)
    convert H using 1
    dsimp [df]
    ring
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f df hZ
    (fun t hh => (hd t hh.1).continuousAt.continuousWithinAt) (fun t hh => hd t hh.1.le)
  have hc0 := hz.trans hc.1
  have hpow := rpow_lt_rpow_of_neg hz hc.1 (sub_neg.mpr ht)
  have hpow' := hpow.trans (h.power_at ht hB hu)
  have hℓ := h.L_increase hT hc.1
  have hstep : (1-(p-1))*sideL p l 1 z < sideD p l 1 c*(c+1) := by
    rw [sideD_identity p l hc0]
    linarith only [hpow',hℓ]
  have hpos : 0 < df c := by
    unfold df
    rw [sub_pos,div_lt_iff₀ (by positivity : 0 < c+1)]
    dsimp [C]
    linarith only [mul_lt_mul_of_pos_left hstep (sub_pos.mpr h.hp)]
  rw [he] at hpos
  have hh := sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hZ)).mp hpos)
  have hZ0 := hz.trans hZ
  rw [log_div (by positivity) (by positivity)]
  dsimp [f,C] at hh
  linarith only [hh]

theorem TopPair.B_gain (h : TopPair p l m u v z w) (g : TopPair p l m a b Z W)
    (ht : p < 2) (hw : w < W) :
    p*w*(sideL p l 1 z-sideL p l 1 Z) ≤ sideA p l (-1) W-sideA p l (-1) w := by
  have ha : Active p l (-1) := ⟨h.hp,h.hl,Or.inr ⟨ht,rfl⟩⟩
  let f := fun t => sideA p l (-1) t-p*w*sideL p l (-1) t
  let df := fun t => p*(t-w)*(p-1)*sideD p l (-1) t
  have hd (t : ℝ) (hh : w ≤ t) : HasDerivAt f (df t) t := by
    have ht0 := (zero_lt_one.trans h.hw).trans_le hh
    have ht1 : 0 < t+ -1 := by linarith [h.hw]
    have H := (sideA_deriv h.hp l ht0 ht1).sub ((sideL_deriv l ht0 ht1 p).const_mul (p*w))
    convert H using 1
    dsimp [df]
    ring
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f df hw
    (fun t hh => (hd t hh.1).continuousAt.continuousWithinAt) (fun t hh => hd t hh.1.le)
  have hpos : 0 < df c := mul_pos (mul_pos (mul_pos (zero_lt_one.trans h.hp)
    (sub_pos.mpr hc.1)) (sub_pos.mpr h.hp)) (ha.D_pos ((zero_lt_one.trans h.hw).trans hc.1)
      (by linarith [hc.1,h.hw]))
  rw [he] at hpos
  have hh := sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hw)).mp hpos)
  dsimp [f] at hh
  rw [h.flip,g.flip] at hh
  linarith only [hh]

end
end StarProof

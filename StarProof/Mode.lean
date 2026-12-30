import StarProof.Profiles

namespace StarProof
noncomputable section
open Set Real
variable {p l m d x y : ℝ}

theorem sideT_cont (hp : 1 < p) (l m d : ℝ) : Continuous (sideT p l m d) := by
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ p-1 := by linarith
  unfold sideT sideL sideF
  fun_prop (disch := first | right; assumption | assumption)

theorem Side.delta_pos (h : Side p l m d) (hx : origin m d < x)
    (ht : sideT p l m d x ≤ 0) : 0 < sideD p l d x := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (sideT p l m d)
    (fun t => -(m*t-d)*p*(p-1)*sideD p l d t) hx
    (sideT_cont h.hp l m d).continuousOn
    (fun z hz => sideT_deriv h.hp l m (h.domain hz.1).1 (h.domain hz.1).2.1)
  apply h.delta_later hc.1 hc.2
  have hneg := div_neg_of_neg_of_pos (sub_neg.mpr (ht.trans_lt h.start_pos)) (sub_pos.mpr hx)
  rw [← he] at hneg
  have hp := h.hp
  have hp0 : 0 < p := by linarith
  have ha := (h.domain hc.1).2.2
  by_contra! hbad
  have hnon := mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ha.le) hp0.le) (sub_nonneg.mpr hp.le)) hbad.le
  exact not_le.mpr hneg hnon

theorem Side.down (h : Side p l m d) (hx : origin m d < x) (hxy : x < y)
    (ht : sideT p l m d x ≤ 0) : sideT p l m d y < 0 := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (sideT p l m d)
    (fun t => -(m*t-d)*p*(p-1)*sideD p l d t) hxy
    (sideT_cont h.hp l m d).continuousOn
    (fun z hz => sideT_deriv h.hp l m (h.domain (hx.trans hz.1)).1
      (h.domain (hx.trans hz.1)).2.1)
  have hδ := h.delta_later hx hc.1 (h.delta_pos hx ht).le
  have h0 := (h.domain (hx.trans hc.1)).2.2
  have hh := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos h0) (zero_lt_one.trans h.hp))
    (sub_pos.mpr h.hp)) hδ
  rw [he,div_lt_iff₀ (sub_pos.mpr hxy)] at hh
  linarith

theorem Side.before (h : Side p l m d) (hx : origin m d < x) (hxy : x < y)
    (ht : 0 ≤ sideT p l m d y) : 0 < sideT p l m d x :=
  lt_of_not_ge (fun hh => not_le.mpr (h.down hx hxy hh) ht)

theorem Side.profile_mvt (h : Side p l m d) (hx : origin m d < x) (hxy : x < y) :
    ∃ c ∈ Ioo x y, m*sideT p l m d c/(m*c-d)^2 =
      (profile p l m d y - profile p l m d x)/(y-x) :=
  exists_hasDerivAt_eq_slope (profile p l m d)
    (fun t => m*sideT p l m d t/(m*t-d)^2) hxy
    (fun _ hz => (profile_deriv h.hp l (h.domain (hx.trans_le hz.1)).2.2).continuousAt.continuousWithinAt)
    (fun _ hz => profile_deriv h.hp l (h.domain (hx.trans hz.1)).2.2)

theorem Side.inc (h : Side p l m d) (hx : origin m d < x) (hxy : x < y)
    (ht : 0 ≤ sideT p l m d y) : profile p l m d x < profile p l m d y := by
  obtain ⟨c,hc,he⟩ := h.profile_mvt hx hxy
  have h0 := (h.domain (hx.trans hc.1)).2.2
  have hh := div_pos (mul_pos (zero_lt_one.trans h.hm)
    (h.before (hx.trans hc.1) hc.2 ht)) (pow_pos h0 2)
  rw [he] at hh
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hh)

theorem Side.dec (h : Side p l m d) (hx : origin m d < x) (hxy : x < y)
    (ht : sideT p l m d x ≤ 0) : profile p l m d y < profile p l m d x := by
  obtain ⟨c,hc,he⟩ := h.profile_mvt hx hxy
  have h0 := (h.domain (hx.trans hc.1)).2.2
  have hh := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (zero_lt_one.trans h.hm)
    (h.down hx hc.1 ht)) (pow_pos h0 2)
  rw [he,div_lt_iff₀ (sub_pos.mpr hxy)] at hh
  linarith

end
end StarProof

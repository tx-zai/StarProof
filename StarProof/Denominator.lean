import StarProof.LogGain
namespace StarProof
noncomputable section
open Real Set
variable {p m j u v z w a b Z W : ℝ}

lemma Pair.weighted (h : Pair m u v z w) :
    u*(z+1) = m+1+v*(w-1) := by linarith only [h.balance,h.total]

lemma Pair.w_le (h : Pair m u v z w) (hle : u ≤ v) : w-1 < z+1 := by
  apply lt_of_mul_lt_mul_left _ h.hu.le
  linarith only [h.balance,h.hu,mul_le_mul_of_nonneg_right hle (zero_lt_one.trans h.hw).le]

lemma Pair.ratio (h : Pair m u v z w) (g : Pair m a b Z W) (hw : w < W)
    (hu : u=a-1) (hb : a ≤ b) :
    (z+1)/(Z+1) ≤ (a+1)/(a-1) := by
  have hZ := g.hz
  have hu0 : 0 < a-1 := hu ▸ h.hu
  rw [div_le_div_iff₀ (by positivity) hu0,← hu]
  have he : v=b+1 := by linarith only [h.total,g.total,hu]
  have h1 := mul_lt_mul_of_pos_left (sub_lt_sub_right hw 1) h.hv
  rw [he] at h1
  have h2 := h.weighted
  rw [he] at h2
  linarith only [h2,h1,g.weighted,g.w_le hb]

theorem capacity_bounds (h : Pair m u v z w) (g : Pair m a b Z W)
    (hp : 1 < p) (ht : p < 2) (hz : Z < z) (hw : w < W)
    (hu : u=a-1) (hj : a=2 ∨ 3 ≤ a) (hm : 2*a ≤ m) :
    capacity p u v z w / capacity p a b Z W ≤ ((z+1)/(Z+1))^p ∧
    capacity p u v z w / capacity p a b Z W ≤ 9/2 := by
  let r := (z+1)/(Z+1)
  have hz0 := h.hz
  have hZ := g.hz
  have h1 := sub_pos.mpr h.hw
  have h2 := sub_pos.mpr g.hw
  have h3 : 0 < Z+1 := by positivity
  have hle : a ≤ b := by linarith only [g.total,hm]
  have hr : 1 < r := (one_lt_div h3).mpr (by linarith)
  have hrp := one_lt_rpow hr (zero_lt_one.trans hp)
  have hA := rpow_pos_of_pos h3 p
  have hB := rpow_pos_of_pos h2 p
  have hp0 := zero_lt_one.trans hp
  have he : (z+1)^p = r^p*(Z+1)^p := by
    rw [← mul_rpow (zero_lt_one.trans hr).le h3.le,show r*(Z+1)=z+1 by
      exact div_mul_cancel₀ _ h3.ne']
  have he' : v=b+1 := by linarith only [h.total,g.total,hu]
  have hbw := rpow_lt_rpow h1.le (sub_lt_sub_right hw 1) hp0
  have hbb := rpow_lt_rpow h2.le (g.w_le hle) hp0
  have hd := g.cap_pos p
  constructor
  · apply (div_le_iff₀ hd).mpr
    have he1 := mul_lt_mul_of_pos_left
      (hbw.trans (lt_mul_of_one_lt_left hB hrp)) h.hv
    rw [he'] at he1
    unfold capacity
    rw [he,hu,he']
    change _ ≤ r^p*_
    linarith only [he1,mul_lt_mul_of_pos_left hbb (zero_lt_one.trans hrp)]
  · apply ratio_bound hr.le ht.le hj hm (h.ratio g hw hu hle)
    rw [show m-a=b by linarith only [g.total],← he',← hu]
    let M := max (u*r^p/a) (v/b)
    have ha := g.hu
    have hb := g.hv
    have h4 := (div_le_iff₀ ha).mp (show u*r^p/a ≤ M from le_max_left _ _)
    have h5 := (div_le_iff₀ hb).mp (show v/b ≤ M from le_max_right _ _)
    apply (div_le_iff₀ hd).mpr
    change _ ≤ M*_
    unfold capacity
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right h4 hA.le,mul_le_mul_of_nonneg_right h5 hB.le,
      mul_lt_mul_of_pos_left hbw h.hv]

end
end StarProof

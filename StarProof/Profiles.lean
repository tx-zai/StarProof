import StarProof.AllGroups

/-! Separation of the two leaf values into scalar profiles.
The pairs `(d, t) = (1, Z)` and `(-1, W)` correspond to positive and negative leaves. -/
namespace StarProof
noncomputable section
open Real Set

def sideF (p l d t : ℝ) := t^p-l*(t+d)^p
def sideL (p l d t : ℝ) := l*(t+d)^(p-1)-t^(p-1)
def sideD (p l d t : ℝ) := l*(t+d)^(p-2)-t^(p-2)
def sideA (p l d t : ℝ) := sideF p l d t + p*t*sideL p l d t
def sideT (p l m d t : ℝ) := -(m*t-d)*p*sideL p l d t-m*sideF p l d t-1
def profile (p l m d t : ℝ) := (m*sideF p l d t+1)/(m*t-d)
def origin (m d : ℝ) := if d = 1 then 1/m else 1

structure Side (p l m d : ℝ) : Prop where
  hp : 1 < p
  hl : 1 < l
  hm : 1 < m
  hd : d = 1 ∨ d = -1

variable {p l m d x y : ℝ}

theorem sideF_deriv (hp : 1 < p) (l d x : ℝ) :
    HasDerivAt (sideF p l d) (-p*sideL p l d x) x := by
  have h := hasDerivAt_id' x
  have H := (h.rpow_const (Or.inr hp.le)).sub
    (((h.add_const d).rpow_const (Or.inr hp.le)).const_mul l)
  convert H using 1
  unfold sideL
  ring

theorem sideL_deriv (l : ℝ) (hx : 0 < x) (hx' : 0 < x+d) (p : ℝ) :
    HasDerivAt (sideL p l d) ((p-1)*sideD p l d x) x := by
  have h := hasDerivAt_id' x
  have H := (((h.add_const d).rpow_const (p:=p-1) (Or.inl hx'.ne')).const_mul l).sub
    (h.rpow_const (p:=p-1) (Or.inl hx.ne'))
  convert H using 1
  rw [show p-1-1=p-2 by ring]
  unfold sideD
  ring

theorem sideT_deriv (hp : 1 < p) (l m : ℝ) (hx : 0 < x) (hx' : 0 < x+d) :
    HasDerivAt (sideT p l m d) (-(m*x-d)*p*(p-1)*sideD p l d x) x := by
  have h := hasDerivAt_id' x
  have H := ((((((h.const_mul m).sub_const d).neg.mul_const p).mul
    (sideL_deriv l hx hx' p)).sub ((sideF_deriv hp l d x).const_mul m)).sub_const 1)
  convert H using 1
  ring

theorem profile_deriv (hp : 1 < p) (l : ℝ) (hx : 0 < m*x-d) :
    HasDerivAt (profile p l m d) (m*sideT p l m d x/(m*x-d)^2) x := by
  have h := hasDerivAt_id' x
  have H := (((sideF_deriv hp l d x).const_mul m).add_const 1).div
    ((h.const_mul m).sub_const d) hx.ne'
  convert H using 1
  congr 1
  unfold sideT
  ring

theorem Side.domain (h : Side p l m d) (hx : origin m d < x) :
    0 < x ∧ 0 < x+d ∧ 0 < m*x-d := by
  have hm : 0 < m := by linarith [h.hm]
  rcases h.hd with e|e
  · subst d
    simp only [origin,ite_true] at hx
    have hx0 : 0 < x := (by positivity : 0 < 1/m).trans hx
    exact ⟨hx0,by linarith,by linarith [(div_lt_iff₀ hm).mp hx]⟩
  · subst d
    norm_num [origin] at hx
    have hx0 : 0 < x := by linarith
    exact ⟨hx0,by linarith,by linarith [mul_pos hm hx0]⟩

theorem Side.start_pos (h : Side p l m d) : 0 < sideT p l m d (origin m d) := by
  have hp := h.hp
  have hl := h.hl
  have hm := h.hm
  have hm0 : 0 < m := by linarith
  rcases h.hd with e|e
  · subst d
    have ht : 0 < 1/m := by positivity
    have hh := Real.add_rpow_le_rpow_add ht.le zero_le_one hp.le
    rw [one_rpow] at hh
    have hf : sideF p l 1 (1/m) < -1 := by
      unfold sideF
      linarith [mul_lt_mul_of_pos_right hl (rpow_pos_of_pos (by positivity : 0 < 1/m+1) p)]
    simp only [sideT,origin,ite_true,mul_one_div,div_self hm0.ne',sub_self,neg_zero,zero_mul]
    linarith [mul_lt_mul_of_pos_left hf hm0]
  · subst d
    norm_num [origin,sideT,sideL,sideF,Real.zero_rpow (by linarith : p ≠ 0),
      Real.zero_rpow (by linarith : p-1 ≠ 0)]
    nlinarith

lemma Side.delta_later (h : Side p l m d) (hx : origin m d < x) (hxy : x < y)
    (hδ : 0 ≤ sideD p l d x) : 0 < sideD p l d y := by
  obtain ⟨hx0,hx1,_⟩ := h.domain hx
  obtain ⟨hy0,hy1,_⟩ := h.domain (hx.trans hxy)
  have hgt : (y/(y+d))^(p-2) < l := by
    have hlt : (x/(x+d))^(p-2) ≤ l := by
      rw [div_rpow hx0.le hx1.le,div_le_iff₀ (rpow_pos_of_pos hx1 _)]
      exact sub_nonneg.mp hδ
    have h1 := h.hl
    rcases h.hd with e|e
    · subst d
      rcases lt_or_ge p 2 with hp|hp
      · exact (rpow_lt_rpow_of_neg (div_pos hx0 hx1)
          ((div_lt_div_iff₀ hx1 hy1).mpr (by linarith)) (sub_neg.mpr hp)).trans_le hlt
      exact (rpow_le_one (div_pos hy0 hy1).le ((div_le_one hy1).mpr (by linarith))
        (sub_nonneg.mpr hp)).trans_lt h1
    · subst d
      rcases lt_or_ge 2 p with hp|hp
      · exact (rpow_lt_rpow (div_pos hy0 hy1).le
          ((div_lt_div_iff₀ hy1 hx1).mpr (by linarith)) (sub_pos.mpr hp)).trans_le hlt
      exact (rpow_le_one_of_one_le_of_nonpos ((one_le_div hy1).mpr (by linarith))
        (sub_nonpos.mpr hp)).trans_lt h1
  rw [div_rpow hy0.le hy1.le,div_lt_iff₀ (rpow_pos_of_pos hy1 _)] at hgt
  exact sub_pos.mpr hgt

end
end StarProof

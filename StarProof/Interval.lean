import StarProof.Ratio

namespace StarProof
noncomputable section
open Real Set
variable {s a b : ℝ}

def E (s a b : ℝ) := a^s + b^s
def I (s a b : ℝ) := b^(s+1) - a^(s+1)

theorem I_pos (hs : -1 < s) (ha : 0 < a) (hab : a < b) : 0 < I s a b :=
  sub_pos.mpr (rpow_lt_rpow ha.le hab (by linarith))

lemma auxG_eq (s : ℝ) (ha : 0 < a) (hab : a < b) :
    auxG s (b/a) = (-s)*(b-a)*E s a b / I s a b := by
  have hb := ha.trans hab
  have hz := rpow_pos_of_pos ha s
  unfold auxG E I
  rw [Real.div_rpow hb.le ha.le,Real.rpow_add_one ha.ne',Real.rpow_add_one hb.ne']
  have he : b/a*(b^s/a^s)-1 = (b^s*b-a^s*a)/(a*a^s) := by field_simp; ring
  rw [he,div_div_eq_mul_div,← mul_div_assoc]
  congr 1
  field_simp
  ring

theorem ratio_order (hs : -1 < s) (hs' : s < 1) (hs0 : s ≠ 0)
    (ha : 0 < a) (hab : a < b) :
    s*(E s a b * I s (a+1) (b+1) - E s (a+1) (b+1) * I s a b) < 0 := by
  have ha1 : 0 < a+1 := by linarith
  have hab1 : a+1 < b+1 := by linarith
  have h := auxG_mono hs hs' hs0
    (show (b+1)/(a+1) ∈ Ioi (1:ℝ) from (one_lt_div ha1).mpr hab1)
    (show b/a ∈ Ioi (1:ℝ) from (one_lt_div ha).mpr hab)
    ((div_lt_div_iff₀ ha1 ha).mpr (by linarith))
  rw [auxG_eq s ha1 hab1,auxG_eq s ha hab,
    div_lt_div_iff₀ (I_pos hs ha1 hab1) (I_pos hs ha hab)] at h
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hab).le
  linarith only [h]

end
end StarProof

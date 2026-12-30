import StarProof.Positive
namespace StarProof
noncomputable section
open Real Set

variable {p l d m u v z w t : ℝ}

lemma step_pow (p : ℝ) (ht : 0 < t) : t^p=t^(p-1)*t := by
  rw [← rpow_add_one ht.ne',sub_add_cancel]

lemma sideF_eq (p l : ℝ) (ht : 0 < t) (ht' : 0 < t+d) :
    sideF p l d t = -(t+d)*sideL p l d t-d*t^(p-1) := by
  unfold sideF sideL
  rw [step_pow p ht,step_pow p ht']
  ring

lemma sideA_eq (p l : ℝ) (ht : 0 < t) (ht' : 0 < t+d) :
    sideA p l d t = ((p-1)*t-d)*sideL p l d t-d*t^(p-1) := by
  rw [sideA,sideF_eq p l ht ht']
  ring

lemma sideT_eq (p l m d t : ℝ) :
    sideT p l m d t = p*d*sideL p l d t - m*sideA p l d t-1 := by
  unfold sideA sideT; ring

theorem TopPair.flip (h : TopPair p l m u v z w) :
    sideL p l (-1) w = -sideL p l 1 z := by linarith only [h.stationary]

theorem TopPair.Lpos (h : TopPair p l m u v z w) : 0 < sideL p l 1 z := by
  have hz := h.hz
  have ht : z < z+1 := by linarith
  have hh := rpow_lt_rpow hz.le ht (sub_pos.mpr h.hp)
  exact sub_pos.mpr (hh.trans_le (le_mul_of_one_le_left (by positivity) h.hl.le))

theorem TopPair.euler_L (h : TopPair p l m u v z w) :
    (m+1)*sideL p l 1 z = 1-u*z^(p-1)+v*w^(p-1) := by
  have hz := h.hz
  have hw := h.hw
  have he := h.eq
  rw [level,sideF_eq p l hz (by positivity : 0 < z+1),
    sideF_eq p l (zero_lt_one.trans hw) (by linarith : 0 < w+ -1),h.flip] at he
  have e : u*(z+1)-v*(w-1) = m+1 := by linarith only [h.total,h.balance]
  rw [← e]
  linarith only [he]

theorem TopPair.mass_L (h : TopPair p l m u v z w) :
    l*(u*(z+1)^(p-1)-v*(w-1)^(p-1)) = 1-sideL p l 1 z := by
  have he : l*(z+1)^(p-1)=sideL p l 1 z+z^(p-1) := by unfold sideL; ring
  have he' : l*(w-1)^(p-1)= -sideL p l 1 z+w^(p-1) := by
    rw [← h.flip,sideL,sub_eq_add_neg w 1]; ring
  have hz := congrArg (fun t => u*t) he
  have hw := congrArg (fun t => v*t) he'
  have ht := congrArg (fun t => t*sideL p l 1 z) h.total
  dsimp only at hz hw ht
  linarith only [h.euler_L,hz,hw,ht]

theorem TopPair.capacity_high (h : TopPair p l m u v z w) :
    capacity p u v z w = (m*w+1)*(z+1)^(p-1) +
      ((w-1)/l)*(sideL p l 1 z-1) := by
  have hz := h.hz
  have hl := zero_lt_one.trans h.hl
  have h1 : u*(z+w)=m*w+1 := by rw [← h.total]; linarith only [h.balance]
  rw [capacity,step_pow p (by positivity : 0 < z+1),step_pow p (sub_pos.mpr h.hw),← h1]
  have he := congrArg (fun t => t*(w-1)) h.mass_L
  dsimp only at he
  field_simp
  linarith only [he]

theorem TopPair.capacity_low (h : TopPair p l m u v z w) :
    capacity p u v z w = (m*z-1)*(w+ -1)^(p-1) +
      ((z+1)/l)*(sideL p l (-1) w- -1) := by
  have hz := h.hz
  have hl := zero_lt_one.trans h.hl
  have h1 : v*(z+w)=m*z-1 := by rw [← h.total]; linarith only [h.balance]
  rw [capacity,step_pow p (by positivity : 0 < z+1),step_pow p (sub_pos.mpr h.hw),
    ← h1,h.flip,← sub_eq_add_neg w 1]
  have he := congrArg (fun t => t*(z+1)) h.mass_L
  dsimp only at he
  field_simp
  linarith only [he]

theorem TopPair.AB (h : TopPair p l m u v z w) :
    u*sideA p l 1 z + v*sideA p l (-1) w=p*sideL p l 1 z-1 := by
  have hh := congrArg (fun t => p*t*sideL p l 1 z) h.balance
  dsimp only at hh
  have he := h.eq
  unfold level at he
  rw [sideA,sideA,h.flip]
  linarith only [hh,he]

end
end StarProof

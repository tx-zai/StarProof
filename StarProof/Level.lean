import StarProof.Ray

/-! The substitution `x = 1/W` for positive real multiplicities. -/
namespace StarProof
noncomputable section
open Real Set

def capacity (p u v z w : ℝ) := u*(z+1)^p+v*(w-1)^p
def level (p l u v z w : ℝ) := 1+u*sideF p l 1 z+v*sideF p l (-1) w
def amount (p u v z w : ℝ) := (1+u*z^p+v*w^p)/capacity p u v z w
def height (p u v : ℝ) := sSup (branch p u v '' Icc 0 1)
def zAt (u v w : ℝ) := (1+v*w)/u

structure Pair (m u v z w : ℝ) : Prop where
  hm : 1 < m
  hu : 0 < u
  hv : 0 < v
  total : u+v=m
  hw : 1 < w
  balance : u*z-v*w=1

variable {p l m u v z w x : ℝ}

theorem Pair.hz (h : Pair m u v z w) : 0 < z := by
  apply pos_of_mul_pos_right _ h.hu.le
  linarith [h.balance, mul_pos h.hv (zero_lt_one.trans h.hw)]

theorem Pair.line (h : Pair m u v z w) : u*(m*z-1)=v*(m*w- -1) := by
  have a := congrArg (fun t => m*t) h.balance
  dsimp only at a
  linarith only [a,h.total]

theorem Pair.startZ (h : Pair m u v z w) : origin m 1 < z := by
  simp only [origin,ite_true]
  rw [div_lt_iff₀ (zero_lt_one.trans h.hm)]
  have h1 : 0 < v*(m*w- -1) := by
    have hw := zero_lt_one.trans h.hw
    have hm := zero_lt_one.trans h.hm
    exact mul_pos h.hv (by linarith [mul_pos hm hw])
  linarith [pos_of_mul_pos_right (h.line.symm ▸ h1 : 0 < u*(m*z-1)) h.hu.le]

theorem Pair.startW (h : Pair m u v z w) : origin m (-1) < w := by
  norm_num [origin]; exact h.hw

theorem Pair.cap_pos (h : Pair m u v z w) (p : ℝ) : 0 < capacity p u v z w := by
  have hu := h.hu
  have hv := h.hv
  have hz := h.hz
  have hw := sub_pos.mpr h.hw
  unfold capacity
  positivity

lemma level_expand (p l u v z w : ℝ) :
    level p l u v z w = (1+u*z^p+v*w^p) - l*capacity p u v z w := by
  unfold level capacity sideF
  rw [← sub_eq_add_neg]
  ring

theorem Pair.zero_iff (h : Pair m u v z w) (p l : ℝ) :
    level p l u v z w = 0 ↔ amount p u v z w = l := by
  rw [level_expand,amount,div_eq_iff (h.cap_pos p).ne',sub_eq_zero]

theorem Pair.le_iff (h : Pair m u v z w) (p l : ℝ) :
    level p l u v z w ≤ 0 ↔ amount p u v z w ≤ l := by
  rw [level_expand,amount,div_le_iff₀ (h.cap_pos p),sub_nonpos]

theorem Pair.ge_iff (h : Pair m u v z w) (p l : ℝ) :
    0 ≤ level p l u v z w ↔ l ≤ amount p u v z w := by
  rw [level_expand,amount,le_div_iff₀ (h.cap_pos p),sub_nonneg]

theorem Pair.change (h : Pair m u v z w) (p : ℝ) (hx : 0 < x) (he : x*w=1) :
    amount p u v z w = branch p u v x := by
  have hu := h.hu
  have hv := h.hv
  have hz := h.hz
  have hw := sub_pos.mpr h.hw
  have hx1 : x < 1 := by linarith [mul_lt_mul_of_pos_left h.hw hx]
  have hc := mul_pos hu hx
  have hez : u*x*z = v+x := by
    have he1 := congrArg (fun t => x*t) h.balance
    have he2 := congrArg (fun t => v*t) he
    dsimp only at he1 he2
    linarith only [he1,he2]
  have hea : u*x*(z+1) = v+(u+1)*x := by linarith only [hez]
  have hew : u*x*w=u := by rw [mul_assoc,he,mul_one]
  have heb : u*x*(w-1)=u*(1-x) := by linarith only [hew]
  have huq : u^p=u^(p-1)*u := by rw [← rpow_add_one hu.ne',sub_add_cancel]
  have hnum : (u*x)^p*(1+u*z^p+v*w^p)=u*top p u v x := by
    have e1 := Real.mul_rpow (z:=p) hc.le hz.le
    have e2 := Real.mul_rpow (z:=p) hc.le (zero_lt_one.trans h.hw).le
    rw [hez] at e1
    rw [hew] at e2
    rw [top,e1]
    have e3 := congrArg (fun t => v*t) e2
    dsimp only at e3
    have e4 := mul_rpow (z:=p) hu.le hx.le
    rw [huq] at e3 e4
    linarith only [e3,e4]
  have hden : (u*x)^p*capacity p u v z w = u*bot p u v x := by
    have e1 := Real.mul_rpow (z:=p) hc.le (by positivity : 0 ≤ z+1)
    have e2 := Real.mul_rpow (z:=p) hc.le hw.le
    rw [hea] at e1
    rw [heb,mul_rpow hu.le (sub_pos.mpr hx1).le,huq] at e2
    unfold capacity bot
    rw [e1]
    have h2 := congrArg (fun t => v*t) e2
    dsimp only at h2
    linarith only [h2]
  rw [amount,← mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc p).ne',
    hnum,hden,mul_div_mul_left _ _ hu.ne']
  rfl

theorem Pair.normalized (h : Pair m u v z w) (p : ℝ) :
    amount p u v z w = branch p u v (1/w) :=
  h.change p (one_div_pos.mpr (zero_lt_one.trans h.hw))
    (one_div_mul_cancel (zero_lt_one.trans h.hw).ne')

theorem Pair.to_height (h : Pair m u v z w) (hp : 1 < p) :
    amount p u v z w ≤ height p u v := by
  have hw := zero_lt_one.trans h.hw
  have hx : 1/w ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hw).mpr h.hw.le⟩
  have hc : ContinuousOn (branch p u v) (Icc 0 1) :=
    fun _ ht => (branch_deriv hp h.hu h.hv ht).continuousAt.continuousWithinAt
  rw [h.normalized p]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove ⟨_,hx,rfl⟩

theorem pair_at (hm : 1 < m) (hu : 0 < u) (hv : 0 < v) (ht : u+v=m)
    (hw : 1 < w) : Pair m u v (zAt u v w) w := by
  refine ⟨hm,hu,hv,ht,hw,?_⟩
  rw [zAt,mul_div_cancel₀ _ hu.ne']
  ring

theorem Pair.zEq (h : Pair m u v z w) : zAt u v w = z := by
  rw [zAt,div_eq_iff h.hu.ne']
  linarith only [h.balance]

end
end StarProof

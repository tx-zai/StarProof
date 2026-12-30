import StarProof.Denominator
namespace StarProof
noncomputable section
open Real Set
variable {p l m u v z w a b Z W : ℝ}

theorem TopPair.slope_low (h : TopPair p l m u v z w) (g : TopPair p l m a b Z W)
    (ht : p < 2) (hu : u=a-1) (hj : a=2 ∨ 3 ≤ a) (hm : 2*a ≤ m) :
    sideA p l (-1) w/capacity p u v z w < sideA p l (-1) W/capacity p a b Z W := by
  have hab : b < v := by linarith only [h.total,g.total,hu]
  by_cases he : 0 ≤ sideA p l (-1) W
  · exact h.slope_low_pos g ht hab he
  have hB := not_le.mp he
  obtain ⟨hz,hw⟩ := g.ordered h hab
  have ha : 2 ≤ a := by rcases hj with hj|hj <;> linarith
  have ht' : 0 < sideD p l 1 Z := by
    have hh := g.power_at ht hB (by linarith)
    apply pos_of_mul_pos_left _ (by linarith [g.hz] : 0 ≤ Z+1)
    rw [sideD_identity p l g.hz]
    linarith only [hh,mul_lt_mul_of_pos_right (show p-1 < 1 by linarith) g.Lpos]
  have ht'' := (g.larger_v h.toPair hab h.amount_eq.ge).2
  have h1 : -sideA p l (-1) W*m < 1-p*sideL p l 1 Z := by
    rw [sideT_eq,g.flip] at ht''
    linarith only [ht'']
  have h2 := g.log_gain ht hB (by linarith) ht' hz
  have h3 := h.B_gain g ht hw
  have ha' : Active p l (-1) := ⟨h.hp,h.hl,Or.inr ⟨ht,rfl⟩⟩
  have hB' := (ha'.A_inc (zero_lt_one.trans h.hw)
    (by linarith [h.hw] : 0 < w+ -1) hw).trans hB
  have hsmall := (h.B_small ht hB').1
  have hL := g.L_increase ht' hz
  have hZ0 := g.hz
  have hr : 1 < (z+1)/(Z+1) := (one_lt_div (by positivity : 0 < Z+1)).mpr (by linarith)
  obtain ⟨hd,hd'⟩ := capacity_bounds h.toPair g.toPair h.hp ht hz hw hu hj hm
  exact negative_slope (sub_pos.mpr h.hp) (by linarith) (by ring : p = 1+(p-1))
    (sub_pos.mpr h.hw) (by linarith) hr g.Lpos hL (h.cap_pos p) (g.cap_pos p)
    hB h1 hsmall h2 (by rwa [show 1+(w-1)=w by ring]) hd hd'

/-- Each zero of every adjacent gap is simple, with strictly positive derivative. -/
theorem rises_all (hp : 1 < p) (hp' : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) :
    RisesAtZeros (gap (Λ p) j) (start j) := by
  intro n hn he
  have hf : Feasible n j := ⟨by omega,hn⟩
  have hf' := hf.lower (show 1 ≤ j-1 by omega) (Nat.sub_le j 1)
  obtain ⟨z,w,h⟩ := top_exists hp hp' hf'
  obtain ⟨Z,W,g⟩ := top_exists hp hp' hf
  have heq : Λ p j n = Λ p (j-1) n := sub_eq_zero.mp he
  rcases lt_or_gt_of_ne hp' with ht|ht
  · have hg := derivative_low ht hf g
    have hh := derivative_low ht hf' h
    rw [heq] at g hg
    refine ⟨_,?_,hg.sub hh⟩
    apply sub_pos.mpr
    apply h.slope_low g ht
    · simp [U,ht,Nat.cast_sub (show 1 ≤ j by omega)]
    · simp only [U,if_pos ht]
      by_cases he : j = 2
      · left; norm_num [he]
      right; exact_mod_cast (show 3 ≤ j by omega)
    · simp only [U,if_pos ht]
      unfold start at hn
      linarith
  · have hg := derivative_high ht hf g
    have hh := derivative_high ht hf' h
    rw [heq] at g hg
    exact ⟨_,sub_pos.mpr (h.slope_high g ht (V_inc ht (by omega) n)),hg.sub hh⟩

end
end StarProof

import StarProof.Curvature

namespace StarProof
noncomputable section
open Finset

variable {m : ℕ} {y : Leaves m} {p L : ℝ} {i j : Fin m}

/-- A zero-sum direction using every positive coordinate. No counting of
other negative roots, and no division by a Hessian entry, is needed. -/
lemma Optimal.perturb (hy : Optimal p y) (hp : 2 < p)
    (hi : y i < 0) (hj : y j < 0) (hne : i ≠ j) (hL : 0 < L)
    (he : ∀ k, slopeTerm p (ratio p y) (y k) = L)
    (hd : 0 < delta p (ratio p y) (y j)) :
    let d := fun k => delta p (ratio p y) (y k)
    ∃ H : ℝ, -y i + -y j ≤ H ∧ 0 ≤ L*d j+d i*(H*d j+L) := by
  let d := fun k => delta p (ratio p y) (y k)
  let P := fun k => Max.max (y k) 0
  let H := ∑ k, P k
  have hi0 : P i = 0 := max_eq_right hi.le
  have hj0 : P j = 0 := max_eq_right hj.le
  have hlow : -y i + -y j ≤ H := by
    have ha (k : Fin m) : y k + (if i=k then -y i else 0) +
        (if j=k then -y j else 0) ≤ P k := by
      by_cases h : i=k
      · subst k; simp [hi0,hne.symm]
      by_cases h' : j=k
      · subst k; simp [hj0,hne]
      simp [P,h,h']
    have hh := sum_le_sum (s:=univ) (fun k _ => ha k)
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,(avg_iff y).mp hy.norm] at hh
    dsimp only [H]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hH : 0 < H := by linarith
  change 0 < d j at hd
  let T := H*d j+L
  have hT : 0 < T := by unfold T; positivity
  let w := fun k => P k*d j + (if i=k then -T else 0) + (if j=k then L else 0)
  have hw : ∑ k, w k = 0 := by
    simp only [w,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← sum_mul]
    unfold T H
    ring
  have hquad (k : Fin m) : d k*(P k*d j)^2 ≤ P k*(L*(d j)^2) := by
    have hz : 0 ≤ |y k-1|^(p-2) := by positivity
    have e : d k*y k ≤ L := by
      unfold d; rw [delta_identity,he]; linarith
    rcases le_total (y k) 0 with h|h
    · simp [P,max_eq_right h]
    · rw [show P k=y k from max_eq_left h]
      linarith only [mul_le_mul_of_nonneg_right e (mul_nonneg h (sq_nonneg (d j)))]
  have hstep (k : Fin m) : d k*(w k)^2 ≤ P k*(L*(d j)^2) +
      (if i=k then d i*T^2 else 0) + (if j=k then d j*L^2 else 0) := by
    by_cases h : i=k
    · subst k; simp [w,hi0,hne.symm]
    by_cases h' : j=k
    · subst k; simp [w,hj0,hne]
    simpa [w,h,h'] using hquad k
  have hsum := sum_le_sum (s:=univ) (fun k _ => hstep k)
  have hpos := (hy.second (by linarith : 1 < p) hp.ne' w hw).trans hsum
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← sum_mul] at hpos
  change 0 ≤ H*(L*(d j)^2) + d i*T^2 + d j*L^2 at hpos
  refine ⟨H,hlow,?_⟩
  change 0 ≤ L*d j+d i*T
  apply nonneg_of_mul_nonneg_left _ hT
  unfold T at *
  linarith only [hpos]

theorem Optimal.no_negative_pair_high (hy : Optimal p y) (hp : 2 < p)
    (hi : y i < 0) (hij : y j < y i) : False := by
  have hp1 : 1 < p := by linarith
  have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
  obtain ⟨L,he,_⟩ := hy.euler hp1
  have hL := (hy.high hp i).trans_eq (he i)
  have hL0 := zero_lt_one.trans (hy.gt.trans hL)
  have hb := neg_pos.mpr hi
  have hbc : -y i < -y j := neg_lt_neg hij
  have hc := curvature_bound hp hy.gt hL hb hbc
    (by simpa only [neg_neg] using he i) (by simpa only [neg_neg] using he j)
    (by simpa only [neg_neg] using hy.pair hp1 hp.ne' hne)
  simp only [neg_neg] at hc
  obtain ⟨hdi,hdj,hbad⟩ := hc
  obtain ⟨H,hH,hw⟩ := hy.perturb hp hi (hij.trans hi) hne hL0 he hdj
  have hd := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right hH hdj.le) hdi.le
  linarith only [hd,hw,hbad]

end
end StarProof

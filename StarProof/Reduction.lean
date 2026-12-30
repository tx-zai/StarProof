import StarProof.Stationary
namespace StarProof.Cubic
noncomputable section
open Finset
variable {m : ℕ}

lemma both_signs {l : ℝ} {y : Leaf m} (hy : Peak l y) : ∃ j, y j < 0 := by
  obtain ⟨i,hi⟩ := large_positive hy.mn
  by_contra! h
  have hall : ∀ j, y j = y i := fun j => (leaf_alt hy hi j).resolve_left (not_lt.mpr (h j))
  have ha : 0 < y i := by linarith
  have hm : (1:ℝ) ≤ m := by
    exact_mod_cast (show 1 ≤ m from Nat.succ_le_of_lt (Fin.pos i))
  have hf : F l (y i) < -1 := by
    rw [F,abs_of_pos (by linarith : 0 < y i - 1),abs_of_pos ha]
    have hpow := mul_lt_mul_of_pos_right hy.gt (pow_pos ha 3)
    nlinarith [mul_pos ha (sub_pos.mpr hi)]
  have eq1 := hy.eq
  have hs : ∑ j, F l (y j) = (m:ℝ)*F l (y i) := by
    calc
      _ = ∑ _j : Fin m, F l (y i) := Finset.sum_congr rfl (fun j _ => by rw [hall j])
      _ = _ := by simp
  linarith [mul_le_mul_of_nonpos_right hm (show F l (y i) ≤ 0 by linarith)]

lemma minority {u k a b : ℝ} (hu : 0 < u) (hk : 0 < k) (ha : 1 < a)
    (hb : 0 < b) (hmean : u*(a-1) = k*(b+1)+1)
    (hv : u*a^3+k*b^3 < 1+(u*(a-1)^3+k*(1+b)^3)) : k < u := by
  by_contra! huh
  have hab : b+1 < a-1 := by
    apply lt_of_mul_lt_mul_left _ hu.le
    nlinarith
  have big : k < k*(b+1)*(a-b) := by
    nlinarith [mul_lt_mul_of_pos_left (show 1 < a-b by linarith)
      (show 0 < k*(b+1) by positivity)]
  linarith only [hv, big, ha, hu, hk, congrArg (fun z => 3*a*z) hmean]

/-- Every nonzero extremizer of value greater than one has a strict minority
of negative leaves. No reduction theorem about finite graphs is imported. -/
theorem reduction {y : Leaf m} (hm : mean y = 1) (hg : 1 < score y)
    (h : ∀ w : Leaf m, score w ≤ score y) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k < m ∧ ∃ b : ℝ, 0 < b ∧ score y = R (m+1) k b := by
  have hy := make_peak hm hg h
  obtain ⟨i,hi⟩ := large_positive hm
  obtain ⟨j,hj⟩ := both_signs hy
  let s := Finset.univ.filter (fun k => y k < 0)
  let a := y i
  let b := -y j
  have ha : 1 < a := hi
  have hb : 0 < b := neg_pos.mpr hj
  have hval : ∀ k, y k = if k ∈ s then -b else a := by
    intro k
    split
    · next he =>
      have hv : y k < 0 := (Finset.mem_filter.mp he).2
      simpa only [b,neg_neg] using negative_unique hy hv hj
    · next he =>
      exact (leaf_alt hy hi k).resolve_left
        (fun hk => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hlt : s.card < m := by
    have hh : s ⊂ (univ : Finset (Fin m)) := by
      refine ⟨subset_univ _,?_⟩
      intro H
      have bad : y i < 0 := (Finset.mem_filter.mp (H (mem_univ i))).2
      linarith
    simpa using card_lt_card hh
  have hsc : (s.card:ℝ) < m := by exact_mod_cast hlt
  have hu := sub_pos.mpr hsc
  have hk : (0:ℝ) < s.card := by exact_mod_cast hpos
  have hbals : ((m:ℝ)-s.card)*(a-1) = s.card*(b+1)+1 := by
    have H := two_sum hval (fun x => x)
    have H' := (mean_one_iff y).mp hm
    linarith
  have hg' := hg
  rw [score,output,energy,hm,two_sum hval (fun x => |x-1|^3),two_sum hval (fun x => |x|^3)] at hg'
  simp only [abs_one,one_pow,abs_of_pos (by linarith : 0<a),abs_of_pos (by linarith : 0<a-1),
    abs_of_neg (by linarith : -b-1<0),abs_of_neg (by linarith : -b<0),neg_neg,
    show -(-b-1)=1+b by ring] at hg'
  have ha' : 0 < a := by linarith
  rw [lt_div_iff₀ (by positivity),one_mul] at hg'
  have hs := minority hu hk ha hb hbals hg'
  have hk2 : 2*(s.card:ℝ) < m := by linarith
  refine ⟨s.card, hpos, ?_, b,hb,two_score hval hm ha hb hsc⟩
  exact_mod_cast hk2
end
end StarProof.Cubic

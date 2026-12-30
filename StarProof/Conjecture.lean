import StarProof.Complete

/-! Norm and supremum formulations of the star-graph inequality in Xiang–Zhao,
arXiv:2611.31854v1, pp. 3 and 38. The variation counts both orientations of each edge. -/
namespace StarProof
noncomputable section
open Set Real Finset
variable {m n : ℕ} {p M S : ℝ}

def centeredNorm (p c : ℝ) (y : Leaves m) :=
  (|c-average c y|^p + ∑ i, |y i-average c y|^p)^(1/p)
def variation (p c : ℝ) (y : Leaves m) :=
  (((∑ i, |y i-c|^p) + ∑ i, |c-y i|^p)/2)^(1/p)
def starRatios (p : ℝ) (n : ℕ) : Set ℝ :=
  {r | ∃ (c : ℝ) (y : Leaves (n-1)), 0 < variation p c y ∧
    centeredNorm p c y / variation p c y = r}
def starConstant (p : ℝ) (n : ℕ) := sSup (starRatios p n)
def candidateNorm (p : ℝ) (n : ℕ) (x : ℝ) := (oneLeaf p n x)^(1/p)
def candidateValues (p : ℝ) (n : ℕ) := candidateNorm p n '' Ioo 0 1

lemma var_eq (p c : ℝ) (y : Leaves m) :
    variation p c y = (∑ i, |y i-c|^p)^(1/p) := by
  have he : ∑ i, |c-y i|^p = ∑ i, |y i-c|^p :=
    sum_congr rfl (fun i _ => by rw [abs_sub_comm])
  unfold variation
  rw [he,show ((∑ i, |y i-c|^p)+(∑ i, |y i-c|^p))/2 = ∑ i, |y i-c|^p by ring]

theorem graph_norm_max (hp : 1 < p) (hp' : p ≠ 2) (hn : 4 ≤ n) (h : Best p n M) :
    IsGreatest (starRatios p n) (M^(1/p)) := by
  have hp0 := zero_lt_one.trans hp
  have hM := zero_lt_one.trans (valid_gt_one hp hp' hn h.1)
  constructor
  · obtain ⟨y,hy⟩ := optimal_exists hp hp' hn
    have he := (optimal_best (n:=n) hp hy).unique h
    have hin := input_pos p (norm_ne hy.norm)
    refine ⟨0,y,?_,?_⟩
    · rw [var_eq]
      simp only [sub_zero]
      exact rpow_pos_of_pos hin _
    · rw [← he,centeredNorm,var_eq,ratio,div_rpow (by unfold deviation; positivity) hin.le]
      simp only [zero_sub,abs_neg,sub_zero,deviation,input]
  · rintro r ⟨c,y,hv,rfl⟩
    apply (div_le_iff₀ hv).mpr
    rw [centeredNorm,var_eq,← mul_rpow hM.le (by positivity)]
    exact rpow_le_rpow (by positivity) (h.1 c y) (by positivity)

theorem candidate_pos (_hp : 1 < p) (hn : 4 ≤ n) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < oneLeaf p n x := by
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hf : Feasible n 1 := ⟨le_rfl,by unfold start; norm_num; linarith⟩
  obtain ⟨hu,hv⟩ := weights p hf.1 hf.2.le
  have hx0 := hx.1
  rw [← value_one,value,branch]
  apply div_pos _ (bot_pos hu hv (Ioo_subset_Icc_self hx) _)
  unfold top
  positivity

theorem candidate_norm_max (hp : 1 < p) (hn : 4 ≤ n)
    (h : IsGreatest (oneLeaf p n '' Ioo 0 1) S) :
    IsGreatest (candidateValues p n) (S^(1/p)) := by
  have hp0 := zero_lt_one.trans hp
  constructor
  · obtain ⟨x,hx,he⟩ := h.1
    exact ⟨x,hx,by rw [candidateNorm,he]⟩
  rintro _ ⟨x,hx,rfl⟩
  exact rpow_le_rpow (candidate_pos hp hn hx).le (h.2 ⟨x,hx,rfl⟩) (by positivity)

/-- The first branch intersection determines the exact integer cutoff. The graph quotient
and the single-leaf quotient both attain their suprema for every `n ≥ 4`. -/
theorem sharp_norm (hp : 1 < p) (hp' : p ≠ 2) :
    ∃! t : ℝ, 5 < t ∧ Λ p 1 t = Λ p 2 t ∧
      ∀ n : ℕ, 4 ≤ n → IsGreatest (starRatios p n) (starConstant p n) ∧
        ∃ S : ℝ, IsGreatest (candidateValues p n) S ∧
          (S = starConstant p n ↔ n ≤ ⌊t⌋₊) ∧
          (⌊t⌋₊ < n → S < starConstant p n) := by
  obtain ⟨T,h,_,_,_,h5,_,hall⟩ := sharp_threshold hp hp'
  have hz : Λ p 1 (T 2) = Λ p 2 (T 2) := (sub_eq_zero.mp (h.cross 2 le_rfl).zero).symm
  refine ⟨T 2,⟨h5,hz,?_⟩,?_⟩
  · intro n hn
    obtain ⟨M,S,hM,hS,he,hl⟩ := hall n hn
    have hg := graph_norm_max hp hp' hn hM
    have hc : starConstant p n = M^(1/p) := hg.csSup_eq
    have hs : 0 < S := by
      obtain ⟨x,hx,hx'⟩ := hS.1
      exact (candidate_pos hp hn hx).trans_eq hx'
    have hlt (hN : ⌊T 2⌋₊ < n) : S^(1/p) < M^(1/p) :=
      Real.rpow_lt_rpow hs.le (hl hN) (one_div_pos.mpr (zero_lt_one.trans hp))
    rw [hc]
    refine ⟨hg,_,candidate_norm_max hp hn hS,⟨?_,?_⟩,hlt⟩
    · exact fun eq => le_of_not_gt (fun hh => (hlt hh).ne eq)
    · intro hN; rw [he hN]
  · rintro t ⟨ht,het,_⟩
    have huniq := unique_crossing_all hp hp' (show 2 ≤ 2 by decide)
    exact huniq.unique ⟨by norm_num [start]; exact ht,het⟩ ⟨(h.cross 2 le_rfl).inside,hz⟩

/-- Xiang–Zhao Conjecture 3.1 with a necessary and sufficient condition for equality. -/
theorem conjecture_3_1 (p : ℝ) (hp : 1 < p) (hp' : p ≠ 2) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ n : ℕ, 4 ≤ n →
      (IsGreatest (candidateNorm p n '' Ioo 0 1) (starConstant p n) ↔ n ≤ N) := by
  obtain ⟨t,⟨h5,_,h⟩,_⟩ := sharp_norm hp hp'
  refine ⟨⌊t⌋₊,Nat.le_floor (by simpa using h5.le),?_⟩
  intro n hn
  obtain ⟨_,S,hS,he,_⟩ := h n hn
  exact ⟨fun hg => he.mp (hS.unique hg),fun hN => (he.mpr hN) ▸ hS⟩

end
end StarProof

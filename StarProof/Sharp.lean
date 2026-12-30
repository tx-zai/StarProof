import StarProof.Threshold
import StarProof.Statement

/-! The sharp cubic inequality for an arbitrary center value and all real leaf values. -/
namespace StarProof.Cubic
noncomputable section
open Set

lemma pow3 (x : ℝ) : x^(3:ℝ) = x^3 := by simpa using Real.rpow_natCast x 3
lemma pow2 (x : ℝ) : x^(2:ℝ) = x^2 := by simp

theorem valid_three (n : ℕ) (M : ℝ) : Valid 3 n M ↔
    ∀ y : Leaf (n-1), output y ≤ M * energy y := by
  constructor
  · intro h y
    simpa [output,energy,mean,average,pow3] using h 0 y
  · intro h c y
    let w : Leaf (n-1) := fun i => y i - c
    have havg : average c y = mean w + c := by
      unfold average mean
      simp only [w,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      field_simp
      ring
    have he (i : Fin (n-1)) : y i - (mean w + c) = w i - mean w := by dsimp [w]; ring
    rw [havg,show c - (mean w + c) = -mean w by ring]
    simp only [he,abs_neg,pow3,pow2]
    exact h w

theorem best_of_max {n : ℕ} {M : ℝ} (hM : 1 < M)
    (h : IsGreatest (Set.range (@score (n-1))) M) : Best 3 n M := by
  constructor
  · apply (valid_three n M).mpr
    intro y
    by_cases hy : y = 0
    · simp [hy,output,mean,energy]
    exact (div_le_iff₀ (energy_pos hy)).mp (h.2 ⟨y,rfl⟩)
  · intro z hz
    obtain ⟨y,hy⟩ := h.1
    have hn : y ≠ 0 := by
      intro e
      simp [e,score,energy] at hy
      linarith
    rw [← hy]
    exact (div_le_iff₀ (energy_pos hn)).mpr ((valid_three n z).mp hz y)

theorem graph_peak {n : ℕ} (hn : 4 ≤ n) :
    ∃ M : ℝ, 1 < M ∧ IsGreatest (Set.range (@score (n-1))) M := by
  have he : ((n-1 : ℕ):ℝ)+1 = n := by exact_mod_cast (show n-1+1 = n by omega)
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨k,_,_,b,_,hg⟩ := extremizer (m:=n-1) (by omega)
  obtain ⟨y,hy⟩ := realize (show 1 < n-1 by omega) (show 0 < 2*(n:ℝ) by positivity)
  rw [he,Nat.cast_one] at hy
  exact ⟨_,(trial h4).trans_le (hg.2 ⟨y,hy⟩),hg⟩

theorem oneLeaf_three (n : ℝ) : oneLeaf 3 n = candidate n := by
  funext x
  simp only [oneLeaf,candidate,if_neg (by norm_num : ¬ (3:ℝ)<2),
    show (3:ℝ)-1=2 by norm_num,pow3,pow2]

theorem exact_iff_formula {n : ℕ} (hn : 4 ≤ n) : Exact 3 n ↔ Formula n := by
  obtain ⟨M,hM,hg⟩ := graph_peak hn
  have hB := best_of_max hM hg
  unfold Exact Formula
  rw [oneLeaf_three]
  constructor
  · rintro ⟨z,hz,hs⟩
    exact ⟨M,hg,hz.unique hB ▸ hs⟩
  · rintro ⟨z,hz,hs⟩
    exact ⟨M,hB,hz.unique hg ▸ hs⟩

/-- The single-leaf formula for `p = 3` holds precisely for `4 ≤ n ≤ 19`. -/
theorem star_three : Cutoff 3 19 :=
  fun n hn => (exact_iff_formula hn).trans (threshold_three n hn)

theorem candidate_peak {n : ℝ} (hn : 4 ≤ n) :
    ∃ S : ℝ, IsGreatest (candidate n '' Ioo 0 1) S := by
  have hn2 : 0 < n-2 := by linarith
  have hn1 : 0 < n-1 := by linarith
  have hc : ContinuousOn (candidate n) (Icc 0 1) := by
    unfold candidate
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    intro x hx
    have hx0 := hx.1
    have hx1 := sub_nonneg.mpr hx.2
    positivity
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  let t := 1/(1+2*n)
  have hn0 : 0 < n := by linarith
  have ht : t ∈ Ioo (0:ℝ) 1 :=
    ⟨by dsimp [t]; positivity, (div_lt_one (by positivity : 0 < 1+2*n)).mpr (by linarith)⟩
  have hgt : 1 < candidate n x := by
    have h : candidate n t ≤ candidate n x := hmax (show t ∈ Icc (0:ℝ) 1 from Ioo_subset_Icc_self ht)
    rw [← change_variable ht.1,show (1-t)/t=2*n by dsimp [t]; field_simp] at h
    exact (trial hn).trans_le h
  have h0 : candidate n 0 = 1 := by
    simp only [candidate,add_zero,mul_zero,sub_zero,zero_pow (by decide : 3 ≠ 0),one_pow]
    apply div_self
    positivity
  have h1 : candidate n 1 ≤ 1 := by
    rw [candidate]
    simp only [mul_one,sub_self,zero_pow (by decide : 3 ≠ 0),mul_zero,add_zero,
      show 1+(n-1)=n by ring,one_pow]
    apply (div_le_one (by positivity : 0 < n^3)).mpr
    nlinarith [mul_nonneg (show 0 ≤ n-4 by linarith) (sq_nonneg n)]
  have hxi : x ∈ Ioo (0:ℝ) 1 := by
    exact ⟨hx.1.lt_of_ne (by intro e; rw [← e,h0] at hgt; exact lt_irrefl _ hgt),
      hx.2.lt_of_ne (by intro e; rw [e] at hgt; linarith)⟩
  refine ⟨_,⟨x,hxi,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hmax (Ioo_subset_Icc_self hy)

/-- Attainment of the cubic maxima and strict separation for `n ≥ 20`. -/
theorem sharp_three (n : ℕ) (hn : 4 ≤ n) :
    ∃ M S, Best 3 n M ∧ IsGreatest (oneLeaf 3 n '' Ioo 0 1) S ∧
      (n ≤ 19 → S = M) ∧ (20 ≤ n → S < M) := by
  obtain ⟨M,hm,hg⟩ := graph_peak hn
  obtain ⟨S,hs⟩ := candidate_peak (show (4:ℝ) ≤ n by exact_mod_cast hn)
  have hb := best_of_max hm hg
  rw [oneLeaf_three]
  refine ⟨M,S,hb,hs,?_,?_⟩
  · intro h
    obtain ⟨z,hz,hw⟩ := (threshold_three n hn).mpr h
    exact (hs.unique hw).trans (hz.unique hg)
  · intro h
    obtain ⟨x,hx,hS⟩ := hs.1
    have h20 : (20:ℝ) ≤ n := by exact_mod_cast h
    have he : ((n-1 : ℕ):ℝ)+1 = n := by exact_mod_cast (show n-1+1 = n by omega)
    obtain ⟨y,hy⟩ := realize (show 2 < n-1 by omega)
      (show 0 < Real.sqrt ((n:ℝ)-20)+5 by positivity)
    rw [he, Nat.cast_ofNat] at hy
    rw [← hS,← change_variable hx.1]
    exact (large_domination h20 (div_pos (sub_pos.mpr hx.2) hx.1).le).trans_le (hg.2 ⟨y,hy⟩)

end
end StarProof.Cubic

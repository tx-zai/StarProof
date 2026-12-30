import StarProof.Slope
import StarProof.Remaining

/-! Unconditional all-exponent threshold theorem for real-valued stars. -/
namespace StarProof
open Set Filter

variable {p : ℝ} {n j : ℕ}

/-- Discharge every obligation in the first proof, even at p=3. -/
theorem remaining_proved (hp : 1 < p) (hp' : p ≠ 2) : Remaining p :=
  ⟨fun _ _ _ _ hy => hy.split_all hp hp', peak_all hp hp', initial_all hp hp',
    later_all hp hp', rises_all hp hp'⟩

theorem shape_all (hp : 1 < p) (hp' : p ≠ 2) : Shape (Λ p) :=
  ⟨peak_all hp hp',fun _ => gap_continuous hp,initial_all hp hp',later_all hp hp',rises_all hp hp'⟩

/-- The full graph result. This proof uses the continuous branch theorem uniformly
for ALL p>1 with p≠2, without invoking any numerical classification. -/
theorem all_exponents : AllExponents :=
  all_of_branch_facts (fun _ hp hp' => ⟨Λ _,reduced_all hp hp',shape_all hp hp'⟩)

theorem via_original_obligations : AllExponents :=
  conditional_all (fun _ hp hp' _ => remaining_proved hp hp')

theorem unique_parameter (hp : 1 < p) (hp' : p ≠ 2) {r : ℝ} (h : Feasible r j) :
    ∃! x : ℝ, x ∈ Ioo 0 1 ∧ value p j r x = Λ p j r := by
  obtain ⟨z,w,ht⟩ := top_exists hp hp' h
  have hw := zero_lt_one.trans ht.hw
  refine ⟨1/w,⟨⟨one_div_pos.mpr hw,(div_lt_one hw).mpr ht.hw⟩,
    (ht.normalized p).symm.trans ht.amount_eq⟩,?_⟩
  rintro x ⟨hx,he⟩
  exact unique_value hp hp' h ht (Ioo_subset_Icc_self hx) he

theorem wins_iff_best (hp : 1 < p) (hp' : p ≠ 2) (hn : 4 ≤ n) :
    Wins (Λ p) n j ↔ Feasible n j ∧ Best p n (Λ p j n) := by
  have hr := reduced_all hp hp'
  constructor
  · rintro ⟨hf,hmax⟩
    refine ⟨hf,(hr.bound n hn _).mpr hmax,?_⟩
    intro z hz
    exact (hr.bound n hn z).mp hz j hf
  rintro ⟨hf,hb⟩
  exact ⟨hf,(hr.bound n hn _).mp hb.1⟩

theorem unique_crossing_all (hp : 1 < p) (hp' : p ≠ 2) (hj : 2 ≤ j) :
    ∃! t : ℝ, start j < t ∧ Λ p (j-1) t = Λ p j t := by
  obtain ⟨T,h⟩ := (shape_all hp hp').thresholds
  have hc := h.cross j hj
  refine ⟨T j,⟨hc.inside,(sub_eq_zero.mp hc.zero).symm⟩,?_⟩
  rintro t ⟨ht,he⟩
  have hz : gap (Λ p) j t = 0 := sub_eq_zero.mpr he.symm
  rcases lt_trichotomy t (T j) with h1|h1|h1
  · exact ((hc.before _ ht.le h1).ne hz).elim
  · exact h1
  · exact ((hc.after _ h1).ne' hz).elim

theorem Thresholds.unbounded {T : ℕ → ℝ} (h : Thresholds (Λ p) T) : Tendsto T atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop (max k 2)] with j hj
  have h1 : (k:ℝ) ≤ j := by exact_mod_cast (le_max_left k 2).trans hj
  have h2 := (h.cross j ((le_max_right k 2).trans hj)).inside
  unfold start at h2
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem cutoff_unique {N N' : ℕ} (h : Cutoff p N) (h' : Cutoff p N')
    (hn : 5 ≤ N) (hn' : 5 ≤ N') : N = N' := by
  exact le_antisymm ((h' N (by omega)).mp ((h N (by omega)).mpr le_rfl))
    ((h N' (by omega)).mp ((h' N' (by omega)).mpr le_rfl))

theorem exact_threshold (hp : 1 < p) (hp' : p ≠ 2) :
    ∃! N : ℕ, 5 ≤ N ∧ ∀ n : ℕ, 4 ≤ n → (Exact p n ↔ n ≤ N) := by
  obtain ⟨N,hN,h⟩ := all_exponents p hp hp'
  exact ⟨N,⟨hN,h⟩,fun _ h' => cutoff_unique h'.2 h h'.1 hN⟩

/-- The continuous thresholds, the exact range of every optimal group, the
integer cutoff, and strict failure beyond the cutoff, in one theorem. -/
theorem sharp_threshold (hp : 1 < p) (hp' : p ≠ 2) :
    ∃ T : ℕ → ℝ, Thresholds (Λ p) T ∧
      (∀ j, 1 ≤ j → T j < T (j+1)) ∧ Tendsto T atTop atTop ∧
      (∀ n : ℕ, 4 ≤ n → ∀ j, 1 ≤ j →
        (Feasible n j ∧ Best p n (Λ p j n) ↔ T j ≤ n ∧ (n:ℝ) ≤ T (j+1))) ∧
      5 < T 2 ∧ Cutoff p ⌊T 2⌋₊ ∧
      ∀ n : ℕ, 4 ≤ n → ∃ M S : ℝ, Best p n M ∧ IsGreatest (oneLeaf p n '' Ioo 0 1) S ∧
        (n ≤ ⌊T 2⌋₊ → S = M) ∧ (⌊T 2⌋₊ < n → S < M) := by
  obtain ⟨T,h,hinc,hw,h5,hc⟩ := general_threshold (reduced_all hp hp') (shape_all hp hp')
  refine ⟨T,h,hinc,h.unbounded,?_,h5,hc,?_⟩
  · intro n hn j hj
    exact (wins_iff_best hp hp' hn).symm.trans
      (hw n (by exact_mod_cast hn) j hj)
  intro n hn
  obtain ⟨M,hB,_,hM⟩ := best_exists hp hp' hn
  have hs := (reduced_all hp hp').one n hn
  refine ⟨M,Λ p 1 n,hB,hs,?_,?_⟩
  · intro ht
    obtain ⟨z,hz,he⟩ := (hc n hn).mpr ht
    exact (hs.unique he).trans (hz.unique hB)
  intro ht
  exact hM.lt_of_ne (fun e => not_le.mpr ht ((hc n hn).mp ⟨M,hB,e ▸ hs⟩))

end StarProof

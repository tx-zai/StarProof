import StarProof.Reduction
import StarProof.Small
import StarProof.Large

/-! Exact, unconditional p=3 threshold on all real-valued stars. -/
namespace StarProof.Cubic
noncomputable section
open Set

lemma trial {n : ℝ} (hn : 4 ≤ n) : 1 < R n 1 (2*n) := by
  unfold R
  rw [lt_div_iff₀ (den_pos (by linarith) (by norm_num) (by linarith)),one_mul]
  apply sub_pos.mp
  obtain ⟨t,ht,he⟩ : ∃ t : ℝ, 0 ≤ t ∧ n = 4+t := ⟨n-4, by linarith, by ring⟩
  rw [he]
  unfold num den
  ring_nf
  positivity

/-- No assumption on the shape or multiplicity of the input leaves. -/
theorem extremizer {m : ℕ} (hm : 3 ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k < m ∧ ∃ b : ℝ, 0 < b ∧
      IsGreatest (Set.range (@score m)) (R (m+1) k b) := by
  have h4 : 4 ≤ (m:ℝ)+1 := by exact_mod_cast (show 4 ≤ m+1 by omega)
  obtain ⟨z,hz⟩ := realize (show 1 < m by omega) (show 0 < 2*((m:ℝ)+1) by positivity)
  have hz1 : 1 < score z := by rw [hz,Nat.cast_one]; exact trial h4
  obtain ⟨y,hm',hg,hmax⟩ := normalize_exists hz1
  obtain ⟨k,hk,hkm,b,hb,he⟩ := reduction hm' hg hmax
  refine ⟨k,hk,hkm,b,hb,⟨⟨y,he⟩,?_⟩⟩
  rintro _ ⟨w,rfl⟩
  rw [← he]
  exact hmax w

/-- m counts only the leaves. This is the sharpness of one exceptional leaf. -/
def Single (m : ℕ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ IsGreatest (Set.range (@score m)) (R (m+1) 1 b)

theorem single_iff {m : ℕ} (hm : 3 ≤ m) : Single m ↔ m+1 ≤ 19 := by
  constructor
  · rintro ⟨b,hb,hmax⟩
    by_contra! hn
    have h20 : 20 ≤ (m:ℝ)+1 := by exact_mod_cast (show 20 ≤ m+1 by omega)
    obtain ⟨y,hy⟩ := realize (show 2 < m by omega)
      (show 0 < Real.sqrt ((m:ℝ)+1-20)+5 by positivity)
    norm_num only [Nat.cast_ofNat] at hy
    have hle := hmax.2 (show score y ∈ Set.range (@score m) from ⟨y,rfl⟩)
    rw [hy] at hle
    exact not_le.mpr (large_domination h20 hb.le) hle
  · intro hn
    obtain ⟨k,hk,hkm,b,hb,hmax⟩ := extremizer hm
    by_cases he : k=1
    · subst k
      rw [Nat.cast_one] at hmax
      exact ⟨b,hb,hmax⟩
    have ht := small_domination (show 2 ≤ k by omega) (show 2*k+1 < m+1 by omega) hn hb.le
    rw [Nat.cast_add,Nat.cast_one] at ht
    obtain ⟨y,hy⟩ := realize (show 1 < m by omega) (show (0:ℝ) < 19/3 by norm_num)
    rw [Nat.cast_one] at hy
    exact False.elim (not_le.mpr ht (hmax.2 ⟨y,hy⟩))

/-- The p-th power of the exact candidate in Xiang–Zhao 3.1, p=3. -/
def candidate (n x : ℝ) :=
  ((1+x)^3+(n-2)^2*(1+x^3))/((1+(n-1)*x)^3+(n-2)^2*(1-x)^3)

theorem change_variable {x : ℝ} (hx : 0 < x) (n : ℝ) :
    R n 1 ((1-x)/x) = candidate n x := by
  unfold R candidate num den
  rw [← mul_div_mul_left _ _ (pow_ne_zero 3 hx.ne')]
  congr 1 <;> field_simp <;> ring

/-- Exactly the claimed maximum of the single-leaf candidate, not just existence
of a lower bound. Both maxima are attained. -/
def Formula (n : ℕ) : Prop :=
  ∃ M : ℝ, IsGreatest (Set.range (@score (n-1))) M ∧
    IsGreatest (candidate n '' Ioo 0 1) M

theorem threshold_three (n : ℕ) (hn : 4 ≤ n) : Formula n ↔ n ≤ 19 := by
  have he : ((n-1 : ℕ):ℝ)+1 = n := by
    exact_mod_cast (show n-1+1 = n by omega)
  have h := single_iff (m:=n-1) (by omega)
  rw [show n-1+1 = n by omega] at h
  rw [← h]
  constructor
  · rintro ⟨M,hG,⟨⟨x,hx,hM⟩,_⟩⟩
    refine ⟨(1-x)/x, div_pos (sub_pos.mpr hx.2) hx.1, ?_⟩
    rw [he,change_variable hx.1,hM]
    exact hG
  · rintro ⟨b,hb,hG⟩
    rw [he] at hG
    refine ⟨R n 1 b,hG,?_,?_⟩
    · let x := 1/(1+b)
      have hx : x ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [x]; positivity,
        (div_lt_one (by positivity : 0 < 1+b)).mpr (by linarith)⟩
      refine ⟨x,hx,?_⟩
      rw [← change_variable hx.1,show (1-x)/x = b by dsimp [x]; field_simp]
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy⟩ := realize (show 1 < n-1 by omega) (div_pos (sub_pos.mpr hx.2) hx.1)
      rw [he,Nat.cast_one,change_variable hx.1] at hy
      exact hG.2 ⟨y,hy⟩
end
end StarProof.Cubic

import StarProof.Realization
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.NormedSpace.RCLike

namespace StarProof
noncomputable section
open Set Finset
variable {p M : ℝ} {m n : ℕ}
abbrev Leaves (m : ℕ) := Fin m → ℝ
def input (p : ℝ) (y : Leaves m) : ℝ := ∑ i, |y i|^p
def deviation (p : ℝ) (y : Leaves m) : ℝ :=
  |average 0 y|^p + ∑ i, |y i - average 0 y|^p
def ratio (p : ℝ) (y : Leaves m) := deviation p y / input p y

theorem input_pos (p : ℝ) {y : Leaves m} (hy : y ≠ 0) : 0 < input p y := by
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  exact sum_pos' (fun _ _ => by positivity) ⟨i,mem_univ _,Real.rpow_pos_of_pos (abs_pos.mpr hi) p⟩

theorem valid_iff (p : ℝ) (n : ℕ) (M : ℝ) :
    Valid p n M ↔ ∀ y : Leaves (n-1), deviation p y ≤ M * input p y := by
  constructor
  · intro h y
    simpa only [deviation,input,zero_sub,abs_neg,sub_zero] using h 0 y
  · intro h c y
    let w : Leaves (n-1) := fun i => y i - c
    have havg : average c y = average 0 w + c := by
      unfold average
      simp only [w,zero_add,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      ring
    have he (i : Fin (n-1)) : y i - (average 0 w + c) = w i - average 0 w := by dsimp [w]; ring
    rw [havg,show c - (average 0 w + c) = -average 0 w by ring]
    simp only [he,abs_neg]
    exact h w

theorem avg_scale (y : Leaves m) (c : ℝ) : average 0 (c • y) = c * average 0 y := by
  simp only [average,zero_add,Pi.smul_apply,smul_eq_mul,← mul_sum,mul_div_assoc]

theorem ratio_scale (p : ℝ) (y : Leaves m) {c : ℝ} (hc : c ≠ 0) :
    ratio p (c • y) = ratio p y := by
  have e : input p (c • y) = |c|^p * input p y := by
    simp only [input,Pi.smul_apply,smul_eq_mul,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      mul_sum]
  have o : deviation p (c • y) = |c|^p * deviation p y := by
    simp only [deviation,avg_scale,Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _),mul_add,mul_sum]
  unfold ratio
  rw [o,e,mul_div_mul_left _ _ (Real.rpow_pos_of_pos (abs_pos.mpr hc) p).ne']

structure Optimal (p : ℝ) (y : Leaves m) : Prop where
  norm : average 0 y = 1
  gt : 1 < ratio p y
  max : ∀ w : Leaves m, ratio p w ≤ ratio p y

theorem upper_valid (hp : 1 < p) (h : ∀ y : Leaves (n-1), ratio p y ≤ M) : Valid p n M := by
  apply (valid_iff p n M).mpr
  intro y
  by_cases hy : y = 0
  · simp [hy,deviation,average,input,Real.zero_rpow (by linarith : p ≠ 0)]
  exact (div_le_iff₀ (input_pos p hy)).mp (h y)

theorem optimal_best {y : Leaves (n-1)} (hp : 1 < p) (hy : Optimal p y) :
    Best p n (ratio p y) := by
  refine ⟨upper_valid hp hy.max,?_⟩
  intro z hz
  have hn : y ≠ 0 := by
    intro h
    have ha := hy.norm
    simp [h,average] at ha
  exact (div_le_iff₀ (input_pos p hn)).mpr ((valid_iff p n z).mp hz y)

/-- Existence of a normalized extremizer by compactness of the finite-dimensional unit sphere. -/
theorem optimal_exists (hp : 1 < p) (hp' : p ≠ 2) (hn : 4 ≤ n) :
    ∃ y : Leaves (n-1), Optimal p y := by
  have hp0 : 0 ≤ p := by linarith
  have hp0' : p ≠ 0 := by linarith
  obtain ⟨z,hz⟩ : ∃ z : Leaves (n-1), 1 < ratio p z := by
    by_contra! h
    exact lt_irrefl _ (valid_gt_one hp hp' hn (upper_valid hp h))
  let S := Metric.sphere (0 : Leaves (n-1)) 1
  have hnorm {w : Leaves (n-1)} (hw : w ≠ 0) : (‖w‖⁻¹ : ℝ) • w ∈ S := by
    change dist _ (0 : Leaves (n-1)) = 1
    rw [dist_zero_right,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hz0 : z ≠ 0 := by
    intro h
    norm_num [h,ratio,input,Real.zero_rpow hp0'] at hz
  have hc : ContinuousOn (ratio p) S := by
    have hmean : Continuous (average (m:=n-1) 0) := by unfold average; fun_prop
    have he : Continuous (input (m:=n-1) p) := by
      unfold input; fun_prop (disch := first | right; assumption | assumption)
    have ho : Continuous (deviation (m:=n-1) p) := by
      unfold deviation; fun_prop (disch := first | right; assumption | assumption)
    apply ho.continuousOn.div he.continuousOn
    intro w hw
    apply (input_pos p _).ne'
    rintro rfl
    simp [S] at hw
  obtain ⟨x,_,hx⟩ := (isCompact_sphere (0 : Leaves (n-1)) 1).exists_isMaxOn
    (show S.Nonempty from ⟨_,hnorm hz0⟩) hc
  have maximum (w : Leaves (n-1)) (hw : w ≠ 0) : ratio p w ≤ ratio p x := by
    have h : ratio p ((‖w‖⁻¹ : ℝ) • w) ≤ ratio p x := hx (hnorm hw)
    rwa [ratio_scale p w (inv_ne_zero (norm_ne_zero_iff.mpr hw))] at h
  have hx1 := hz.trans_le (maximum z hz0)
  have hx0 : average 0 x ≠ 0 := by
    intro h
    have : deviation p x = input p x := by simp [deviation,h,input,Real.zero_rpow hp0']
    rw [ratio,this] at hx1
    by_cases he : input p x = 0 <;> norm_num [he] at hx1
  refine ⟨(average 0 x)⁻¹ • x,?_,?_,?_⟩
  · rw [avg_scale,inv_mul_cancel₀ hx0]
  · rwa [ratio_scale p x (inv_ne_zero hx0)]
  · intro w
    rw [ratio_scale p x (inv_ne_zero hx0)]
    by_cases hw : w = 0
    · have : ratio p w = 0 := by simp [hw,ratio,input,Real.zero_rpow hp0']
      linarith
    exact maximum w hw

theorem best_exists (hp : 1 < p) (hp' : p ≠ 2) (hn : 4 ≤ n) :
    ∃ M, Best p n M ∧ 1 < M ∧ Λ p 1 n ≤ M := by
  obtain ⟨y,hy⟩ := optimal_exists hp hp' hn
  have hB := optimal_best (n:=n) hp hy
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨_,hB,hy.gt,envelope_lower hp hp' hn ⟨le_rfl,by unfold start; norm_num; linarith⟩ hB.1⟩

end
end StarProof

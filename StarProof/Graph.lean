import StarProof.Cubic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.NormedSpace.RCLike

/-! The actual finite star, without a two-level hypothesis. The center is
translated to zero. score is the cube of the norm ratio. -/
namespace StarProof.Cubic
noncomputable section
open Finset Set
variable {m : ℕ}
abbrev Leaf (m : ℕ) := Fin m → ℝ
def mean (y : Leaf m) : ℝ := (∑ i, y i) / ((m:ℝ)+1)
def energy (y : Leaf m) : ℝ := ∑ i, |y i|^3
def output (y : Leaf m) : ℝ := |mean y|^3 + ∑ i, |y i - mean y|^3
def score (y : Leaf m) := output y / energy y

theorem energy_pos {y : Leaf m} (hy : y ≠ 0) : 0 < energy y := by
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨i, mem_univ _, pow_pos (abs_pos.mpr hi) _⟩

theorem mean_scale (y : Leaf m) (c : ℝ) : mean (c • y) = c * mean y := by
  simp only [mean,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_div_assoc]

theorem score_scale (y : Leaf m) {c : ℝ} (hc : c ≠ 0) :
    score (c • y) = score y := by
  have e : energy (c • y) = |c|^3 * energy y := by
    simp [energy,Finset.mul_sum,abs_mul,mul_pow]
  have o : output (c • y) = |c|^3 * output y := by
    simp only [output,mean_scale,Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,mul_pow,
      mul_add,Finset.mul_sum]
  unfold score
  rw [o,e,mul_div_mul_left _ _ (by positivity)]

theorem normalize_exists {z : Leaf m} (hz : 1 < score z) :
    ∃ y : Leaf m, mean y = 1 ∧ 1 < score y ∧ ∀ w : Leaf m, score w ≤ score y := by
  let S := Metric.sphere (0 : Leaf m) 1
  have hnorm {w : Leaf m} (hw : w ≠ 0) : (‖w‖⁻¹ : ℝ) • w ∈ S := by
    change dist _ (0 : Leaf m) = 1
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hz0 : z ≠ 0 := by
    intro h
    norm_num [h,score,energy] at hz
  have hc : ContinuousOn score S := by
    have hmean : Continuous (mean (m:=m)) := by unfold mean; fun_prop
    have henergy : Continuous (energy (m:=m)) := by unfold energy; fun_prop
    have hout : Continuous (output (m:=m)) := by unfold output; fun_prop
    apply hout.continuousOn.div henergy.continuousOn
    intro w hw
    apply (energy_pos _).ne'
    rintro rfl
    simp [S] at hw
  obtain ⟨x,_,hx⟩ := (isCompact_sphere (0 : Leaf m) 1).exists_isMaxOn
    (show S.Nonempty from ⟨_,hnorm hz0⟩) hc
  have maximum (w : Leaf m) (hw : w ≠ 0) : score w ≤ score x := by
    have h : score ((‖w‖⁻¹ : ℝ) • w) ≤ score x := hx (hnorm hw)
    rwa [score_scale w (inv_ne_zero (norm_ne_zero_iff.mpr hw))] at h
  have hx1 := hz.trans_le (maximum z hz0)
  have hx0 : mean x ≠ 0 := by
    intro h
    have : output x = energy x := by simp [output,h,energy]
    rw [score,this] at hx1
    by_cases he : energy x = 0
    · norm_num [he] at hx1
    · norm_num [he] at hx1
  refine ⟨(mean x)⁻¹ • x, ?_, ?_, ?_⟩
  · rw [mean_scale,inv_mul_cancel₀ hx0]
  · rwa [score_scale x (inv_ne_zero hx0)]
  · intro w
    rw [score_scale x (inv_ne_zero hx0)]
    by_cases hw : w = 0
    · have h : score w = 0 := by simp [hw,score,energy]
      linarith
    · exact maximum w hw

theorem mean_one_iff (y : Leaf m) : mean y = 1 ↔ ∑ i, y i = (m:ℝ)+1 := by
  rw [mean,div_eq_iff (by positivity : (m:ℝ)+1 ≠ 0), one_mul]

theorem two_sum {s : Finset (Fin m)} {a b : ℝ} {y : Leaf m}
    (h : ∀ i, y i = if i ∈ s then -b else a) (g : ℝ → ℝ) :
    ∑ i, g (y i) = ((m:ℝ)-s.card)*g a + (s.card:ℝ)*g (-b) := by
  have hh (i : Fin m) : g (y i) = g a + if i ∈ s then g (-b)-g a else 0 := by
    rw [h]; split <;> ring
  simp only [hh,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,Finset.filter_mem_eq_inter,Finset.univ_inter,nsmul_eq_mul]
  ring

theorem two_score {s : Finset (Fin m)} {a b : ℝ} {y : Leaf m}
    (h : ∀ i, y i = if i ∈ s then -b else a) (hm : mean y = 1)
    (ha : 1 < a) (hb : 0 < b) (hu : (s.card:ℝ) < m) :
    score y = R (m+1) s.card b := by
  have hy := two_sum h (fun x => x)
  simp only [id_eq] at hy
  have he := (mean_one_iff y).mp hm
  have hu' : 0 < (m:ℝ)+1-1-s.card := by linarith
  have ha' : ((m:ℝ)+1-1-s.card)*a = m+1+(s.card:ℝ)*b := by linarith
  rw [score,output,energy,hm,two_sum h (fun x => |x-1|^3),two_sum h (fun x => |x|^3)]
  simp only [abs_one,one_pow,abs_of_pos (by linarith : 0<a),abs_of_pos (by linarith : 0<a-1),
    abs_of_neg (by linarith : -b-1<0),abs_of_neg (by linarith : -b<0),neg_neg]
  rw [show -(-b-1)=1+b by ring,← quotient hu' ha']
  simp [add_assoc]

theorem realize {k : ℕ} (hk : k < m) {b : ℝ} (hb : 0 < b) :
    ∃ y : Leaf m, score y = R (m+1) k b := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s:=Finset.univ (α:=Fin m)) (n:=k) (by simpa using hk.le)
  let a := ((m:ℝ)+1+k*b)/(m-k)
  let y : Leaf m := fun i => if i ∈ s then -b else a
  have hm : (k:ℝ)<m := by exact_mod_cast hk
  have hu : 0 < (m:ℝ)-k := sub_pos.mpr hm
  have ha : 1<a := (lt_div_iff₀ hu).mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])
  have hh : ∀ i, y i = if i ∈ s then -b else a := fun _ => rfl
  have hmean : mean y = 1 := by
    rw [mean_one_iff]
    have H := two_sum hh (fun x => x)
    rw [hs] at H
    have hA : ((m:ℝ)-k)*a=m+1+k*b := mul_div_cancel₀ _ hu.ne'
    linarith
  refine ⟨y,?_⟩
  rw [two_score hh hmean ha hb (by simpa [hs] using hm),hs]
end
end StarProof.Cubic

import StarProof.General
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-! Interior maximizers of the branch quotient for positive real weights.
The admissible weight inequality gives a positive derivative at zero, where the quotient equals one. -/
namespace StarProof
noncomputable section
open Real Set Filter
open scoped Topology

def top (p u v x : ℝ) := (v+x)^p + u^(p-1)*(v+x^p)
def bot (p u v x : ℝ) := (v+(u+1)*x)^p + v*u^(p-1)*(1-x)^p
def branch (p u v x : ℝ) := top p u v x / bot p u v x

variable {p u v x : ℝ}

theorem bot_pos (hu : 0 < u) (hv : 0 < v) (hx : x ∈ Icc (0:ℝ) 1) (p : ℝ) :
    0 < bot p u v x := by
  have hx0 := hx.1
  have hx1 := sub_nonneg.mpr hx.2
  unfold bot
  positivity

theorem branch_deriv (hp : 1 < p) (hu : 0 < u) (hv : 0 < v) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (branch p u v)
      ((p*((v+x)^(p-1)+u^(p-1)*x^(p-1))*bot p u v x -
      top p u v x * (p*((u+1)*(v+(u+1)*x)^(p-1) - v*u^(p-1)*(1-x)^(p-1)))) /
      (bot p u v x)^2) x := by
  have hid := hasDerivAt_id' x
  have h₁ : HasDerivAt (top p u v)
      (p*((v+x)^(p-1)+u^(p-1)*x^(p-1))) x := by
    have h := ((hid.const_add v).rpow_const (Or.inr hp.le)).add
      (((hid.rpow_const (Or.inr hp.le)).const_add v).const_mul (u^(p-1)))
    convert h using 1
    ring
  have h₂ : HasDerivAt (bot p u v)
      (p*((u+1)*(v+(u+1)*x)^(p-1)-v*u^(p-1)*(1-x)^(p-1))) x := by
    have h := (((hid.const_mul (u+1)).const_add v).rpow_const (Or.inr hp.le)).add
      (((hid.const_sub 1).rpow_const (Or.inr hp.le)).const_mul (v*u^(p-1)))
    convert h using 1
    ring
  exact h₁.div h₂ (bot_pos hu hv hx p).ne'

theorem branch_zero (hp : 1 < p) (hu : 0 < u) (hv : 0 < v) :
    branch p u v 0 = 1 := by
  have he : top p u v 0 = bot p u v 0 := by
    simp [top,bot,Real.zero_rpow (by linarith : p ≠ 0),mul_comm]
  rw [branch,he]
  exact div_self (bot_pos hu hv (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) p).ne'

theorem branch_inward_zero (hp : 1 < p) (hu : 0 < u) (hv : 0 < v)
    (hw : u*v^(p-1) < v*u^(p-1)) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (branch p u v) d 0 := by
  have hx : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hb := bot_pos hu hv hx p
  have he : top p u v 0 = bot p u v 0 := by
    simp [top,bot,Real.zero_rpow (by linarith : p ≠ 0),mul_comm]
  refine ⟨_,?_,branch_deriv hp hu hv hx⟩
  apply div_pos _ (by positivity)
  rw [he]
  simp only [mul_zero,add_zero,sub_zero,Real.zero_rpow (by linarith : p-1 ≠ 0),Real.one_rpow,mul_one]
  have hp0 : 0 < p := by linarith
  nlinarith only [mul_pos (mul_pos hp0 hb) (sub_pos.mpr hw)]

theorem branch_inward_one (hp : 1 < p) (hu : 0 < u) (hv : 0 < v) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (branch p u v) d 1 := by
  have hx : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hb := bot_pos hu hv hx p
  refine ⟨_,?_,branch_deriv hp hu hv hx⟩
  apply div_neg_of_neg_of_pos _ (by positivity)
  unfold top bot
  simp only [mul_one,sub_self,Real.zero_rpow (by linarith : p-1 ≠ 0),
    Real.zero_rpow (by linarith : p ≠ 0),mul_zero,add_zero,sub_zero,Real.one_rpow]
  have e (z : ℝ) (hz : 0 < z) : z^p = z^(p-1)*z := by
    rw [← Real.rpow_add_one hz.ne',sub_add_cancel]
  rw [e (v+1) (by positivity),e (v+(u+1)) (by positivity)]
  have hp0 : 0 < p := by linarith
  have h : 0 < p*((v+1)^(p-1)+u^(p-1))*(v+(u+1))^(p-1)*u*v := by positivity
  linarith only [h]

/-- The branch attains its maximum in the open interval, and the maximum exceeds one. -/
theorem branch_peak (hp : 1 < p) (hu : 0 < u) (hv : 0 < v)
    (hw : u*v^(p-1) < v*u^(p-1)) :
    ∃ M, 1 < M ∧ IsGreatest (branch p u v '' Icc 0 1) M ∧
      IsGreatest (branch p u v '' Ioo 0 1) M := by
  have hc : ContinuousOn (branch p u v) (Icc 0 1) :=
    fun _ hx => (branch_deriv hp hu hv hx).continuousAt.continuousWithinAt
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  obtain ⟨d,hd,hd'⟩ := branch_inward_zero hp hu hv hw
  obtain ⟨e,he,he'⟩ := branch_inward_one hp hu hv
  have hgt : 1 < branch p u v a := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp hd').mono_left (nhdsGT_le_nhdsNE _)
    obtain ⟨y,hy,h1,h0⟩ := ((ht.eventually (lt_mem_nhds hd)).and
      (((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
        (show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin))).exists
    change (0:ℝ) < slope (branch p u v) 0 y at hy
    rw [slope_def_field,branch_zero hp hu hv,sub_zero] at hy
    exact (sub_pos.mp ((div_pos_iff_of_pos_right h0).mp hy)).trans_le
      (hmax (show y ∈ Icc (0:ℝ) 1 from ⟨h0.le,h1.le⟩))
  have hlt : branch p u v 1 < branch p u v a := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp he').mono_left (nhdsLT_le_nhdsNE _)
    obtain ⟨y,hy,h0,h1⟩ := ((ht.eventually (gt_mem_nhds he)).and
      (((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
        (show ∀ᶠ y in 𝓝[<] (1:ℝ), y < 1 from self_mem_nhdsWithin))).exists
    change slope (branch p u v) 1 y < (0:ℝ) at hy
    rw [slope_def_field] at hy
    have ht' := (div_lt_iff_of_neg (sub_neg.mpr h1)).mp hy
    rw [zero_mul] at ht'
    exact (sub_pos.mp ht').trans_le (hmax (show y ∈ Icc (0:ℝ) 1 from ⟨h0.le,h1.le⟩))
  have hi : a ∈ Ioo (0:ℝ) 1 :=
    ⟨ha.1.lt_of_ne (by intro h; rw [← h,branch_zero hp hu hv] at hgt; exact lt_irrefl _ hgt),
     ha.2.lt_of_ne (fun h => hlt.ne (by rw [h]))⟩
  have H : IsGreatest (branch p u v '' Icc 0 1) (branch p u v a) := by
    refine ⟨⟨a,ha,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hmax hy
  exact ⟨_,hgt,H,⟨a,hi,rfl⟩,fun _ hy => H.2 (image_mono Ioo_subset_Icc_self hy)⟩

end
end StarProof

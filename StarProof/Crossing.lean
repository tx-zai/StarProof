import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! A real-variable crossing theorem. Derivatives away from the zero set are unnecessary. -/
open Set Filter
open scoped Topology
namespace StarProof

def RisesAtZeros (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, a < x → f x = 0 → ∃ d, 0 < d ∧ HasDerivAt f d x

private theorem right_pos {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x)
    (hd : 0 < d) (hz : f x = 0) : ∀ᶠ y in 𝓝[>] x, 0 < f y := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsGT_le_nhdsNE x)
  filter_upwards [ht.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with y hy hxy
  change 0 < slope f x y at hy
  rw [slope_def_field, hz, sub_zero] at hy
  exact (div_pos_iff_of_pos_right (sub_pos.mpr (show x < y from hxy))).mp hy

private theorem left_neg {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x)
    (hd : 0 < d) (hz : f x = 0) : ∀ᶠ y in 𝓝[<] x, f y < 0 := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsLT_le_nhdsNE x)
  filter_upwards [ht.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with y hy hyx
  change 0 < slope f x y at hy
  rw [slope_def_field, hz, sub_zero] at hy
  rcases div_pos_iff.mp hy with h | h
  · exact False.elim (not_le.mpr (sub_neg.mpr (show y < x from hyx)) h.2.le)
  · exact h.1

/-- Once strictly positive, a continuous function all of whose zeros have positive
derivative cannot return to zero. We use the first zero in a compact interval. -/
theorem stays_pos {f : ℝ → ℝ} {a x y : ℝ} (hc : ContinuousOn f (Ici a))
    (hr : RisesAtZeros f a) (hax : a < x) (hxy : x ≤ y) (hx : 0 < f x) :
    0 < f y := by
  by_contra! hy
  have hcont : ContinuousOn f (Icc x y) :=
    hc.mono (fun _ h => hax.le.trans h.1)
  obtain ⟨w,hw,hw0⟩ := intermediate_value_Icc' hxy hcont (show (0 : ℝ) ∈ Icc (f y) (f x) from ⟨hy,hx.le⟩)
  let S := {z ∈ Icc x y | f z = 0}
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hcont continuousOn_const) (fun _ h => h.1)
  obtain ⟨z,hz⟩ := hcomp.exists_isLeast ⟨w,hw,hw0⟩
  have hz0 : f z = 0 := hz.1.2
  have hxz : x < z := lt_of_le_of_ne hz.1.1.1 (fun e => hx.ne' (e.symm ▸ hz0))
  obtain ⟨d,hd,hder⟩ := hr z (hax.trans hxz) hz0
  obtain ⟨v,hv,hxv,hvz⟩ := ((left_neg hder hd hz0).and
    (((eventually_gt_nhds hxz).filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ t in 𝓝[<] z, t < z from self_mem_nhdsWithin))).exists
  have hvy := hvz.le.trans hz.1.1.2
  obtain ⟨u,hu,hu0⟩ := intermediate_value_Icc' hxv.le
    (hcont.mono (Icc_subset_Icc_right hvy)) (show (0 : ℝ) ∈ Icc (f v) (f x) from ⟨hv.le,hx.le⟩)
  exact not_le.mpr (hu.2.trans_lt hvz) (hz.2 (show u ∈ S from ⟨⟨hu.1,hu.2.trans hvy⟩,hu0⟩))

theorem after_zero {f : ℝ → ℝ} {a x y : ℝ} (hc : ContinuousOn f (Ici a))
    (hr : RisesAtZeros f a) (hax : a < x) (hxy : x < y) (hx : f x = 0) :
    0 < f y := by
  obtain ⟨d,hd,hder⟩ := hr x hax hx
  obtain ⟨v,hv,hvy,hxv⟩ := ((right_pos hder hd hx).and
    (((eventually_lt_nhds hxy).filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ t in 𝓝[>] x, x < t from self_mem_nhdsWithin))).exists
  exact stays_pos hc hr (hax.trans hxv) hvy.le hv

structure Crossing (f : ℝ → ℝ) (a t : ℝ) : Prop where
  inside : a < t
  zero : f t = 0
  before : ∀ x, a ≤ x → x < t → f x < 0
  after : ∀ x, t < x → 0 < f x

theorem unique_crossing {f : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn f (Ici a)) (hstart : f a < 0)
    (hfinish : ∃ b, a < b ∧ 0 < f b) (hr : RisesAtZeros f a) :
    ∃! t, Crossing f a t := by
  obtain ⟨b,hb,hfb⟩ := hfinish
  obtain ⟨t,ht,ht0⟩ := intermediate_value_Icc hb.le (hc.mono Icc_subset_Ici_self)
    (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨hstart.le,hfb.le⟩)
  have hat : a < t := ht.1.lt_of_ne (by rintro rfl; exact hstart.ne ht0)
  have before : ∀ x, a ≤ x → x < t → f x < 0 := by
    intro x hax hxt
    rcases hax.eq_or_lt with rfl | hax
    · exact hstart
    by_contra! hn
    apply (lt_irrefl (0 : ℝ))
    calc
      0 < f t := by
        rcases hn.eq_or_lt with he | hp
        · exact after_zero hc hr hax hxt he.symm
        · exact stays_pos hc hr hax hxt.le hp
      _ = 0 := ht0
  have after : ∀ x, t < x → 0 < f x := fun _ h => after_zero hc hr hat h ht0
  refine ⟨t,⟨hat,ht0,before,after⟩,?_⟩
  intro s hs
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim ((before s hs.inside.le h).ne hs.zero)
  · exact h
  · exact False.elim ((after s h).ne' hs.zero)

end StarProof


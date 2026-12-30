import StarProof.UniqueBranch

/-! A one-dimensional envelope theorem. Only continuity of the maximizing
argument and continuity of the partial derivative near the optimizer are used. -/
namespace StarProof
open Filter Set
open scoped Topology

lemma compact_arg_limit {f : ℝ → ℝ → ℝ} {a b : ℝ} {M y : ℝ → ℝ}
    (hM : ContinuousAt M a)
    (hc : ∀ x ∈ Icc (0:ℝ) 1, ContinuousAt (fun t : ℝ × ℝ => f t.1 t.2) (a,x))
    (hy : ∀ᶠ t in 𝓝 a, y t ∈ Icc (0:ℝ) 1 ∧ f t (y t) = M t)
    (huniq : ∀ x ∈ Icc (0:ℝ) 1, f a x = M a → x=b) :
    Tendsto y (𝓝 a) (𝓝 b) := by
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (hy.mono (fun _ h => h.1))
  intro x hx h
  apply huniq x hx
  by_contra he
  have hcont : ContinuousAt (fun t : ℝ × ℝ => f t.1 t.2 - M t.1) (a,x) :=
    (hc x hx).sub (hM.comp continuousAt_fst)
  have hne : ∀ᶠ t in 𝓝 (a,x), f t.1 t.2 ≠ M t.1 := by
    filter_upwards [hcont.eventually (eventually_ne_nhds (sub_ne_zero.mpr he))] with t ht
    exact sub_ne_zero.mp ht
  obtain ⟨s,hs,r,hr,hsr⟩ := mem_nhds_prod_iff.mp hne
  obtain ⟨t,ht,ht',ht''⟩ := ((h.frequently (show ∀ᶠ z in 𝓝 x, z ∈ r from hr)).and_eventually
    ((show ∀ᶠ t in 𝓝 a, t ∈ s from hs).and hy)).exists
  exact (hsr (show (t,y t) ∈ s ×ˢ r from ⟨ht',ht⟩)) ht''.2

lemma moving_slope {f g : ℝ → ℝ → ℝ} {a b : ℝ} {y : ℝ → ℝ}
    (hc : ContinuousAt (fun z : ℝ × ℝ => g z.1 z.2) (a,b))
    (hd : ∀ᶠ z in 𝓝 (a,b), HasDerivAt (fun t => f t z.2) (g z.1 z.2) z.1)
    (hy : Tendsto y (𝓝 a) (𝓝 b)) :
    Tendsto (fun t => slope (fun r => f r (y t)) a t) (𝓝[≠] a) (𝓝 (g a b)) := by
  intro s hs
  have hev : ∀ᶠ z in 𝓝 (a,b), g z.1 z.2 ∈ s := hc hs
  obtain ⟨u,hu,v,hv,huv⟩ := mem_nhds_prod_iff.mp (hd.and hev)
  obtain ⟨l,r,ha,hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  have hm := Ioo_mem_nhds ha.1 ha.2
  have h1 : ∀ᶠ t in 𝓝[≠] a, t ∈ Ioo l r := nhdsWithin_le_nhds hm
  have h2 : ∀ᶠ t in 𝓝[≠] a, y t ∈ v := (hy.mono_left nhdsWithin_le_nhds) hv
  change ∀ᶠ t in 𝓝[≠] a, slope (fun r => f r (y t)) a t ∈ s
  filter_upwards [h1,h2,self_mem_nhdsWithin] with t ht ht' hne
  have hk (z : ℝ) (hz : z ∈ Ioo l r) :
      HasDerivAt (fun r => f r (y t)) (g z (y t)) z ∧ g z (y t) ∈ s :=
    huv (show (z,y t) ∈ u ×ˢ v from ⟨hlr hz,ht'⟩)
  have hstep (i j : ℝ) (hi : i ∈ Ioo l r) (hj : j ∈ Ioo l r) (hij : i < j) :
      slope (fun r => f r (y t)) i j ∈ s := by
    have hsub : Icc i j ⊆ Ioo l r := ordConnected_Ioo.out hi hj
    obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope (fun r => f r (y t)) (fun z => g z (y t)) hij
      (fun z hz => (hk z (hsub hz)).1.continuousAt.continuousWithinAt)
      (fun z hz => (hk z (hsub (Ioo_subset_Icc_self hz))).1)
    rw [slope_def_field,← he]
    exact (hk c (hsub (Ioo_subset_Icc_self hc'))).2
  change slope (fun r => f r (y t)) a t ∈ s
  rcases lt_or_gt_of_ne (show t ≠ a from hne) with h|h
  · rw [slope_comm]; exact hstep _ _ ht ha h
  exact hstep _ _ ha ht h

theorem max_deriv {f g : ℝ → ℝ → ℝ} {M y : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousAt (fun z : ℝ × ℝ => g z.1 z.2) (a,b))
    (hd : ∀ᶠ z in 𝓝 (a,b), HasDerivAt (fun t => f t z.2) (g z.1 z.2) z.1)
    (hy : Tendsto y (𝓝 a) (𝓝 b)) (he : f a b = M a)
    (hmax : ∀ᶠ t in 𝓝 a, f t (y t) = M t ∧ f a (y t) ≤ M a ∧ f t b ≤ M t) :
    HasDerivAt M (g a b) a := by
  have h0 := hasDerivAt_iff_tendsto_slope.mp (show HasDerivAt (fun t => f t b) (g a b) a from
    hd.self_of_nhds)
  have h1 := moving_slope (f:=f) (g:=g) hc hd hy
  have hlo := h0.min h1
  have hhi := h0.max h1
  rw [min_self] at hlo
  rw [max_self] at hhi
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hh : ∀ᶠ t in 𝓝[≠] a,
      min (slope (fun r => f r b) a t) (slope (fun r => f r (y t)) a t) ≤ slope M a t ∧
      slope M a t ≤ max (slope (fun r => f r b) a t) (slope (fun r => f r (y t)) a t) := by
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hne
    simp only [slope_def_field,he,ht.1]
    rcases lt_or_gt_of_ne (show t ≠ a from hne) with h|h
    · have hneg := sub_nonpos.mpr h.le
      exact ⟨min_le_of_right_le (div_le_div_of_nonpos_of_le hneg (sub_le_sub_left ht.2.1 _)),
        le_max_of_le_left (div_le_div_of_nonpos_of_le hneg (sub_le_sub_right ht.2.2 _))⟩
    have hpos := sub_nonneg.mpr h.le
    exact ⟨min_le_of_left_le (div_le_div_of_nonneg_right (sub_le_sub_right ht.2.2 _) hpos),
      le_max_of_le_right (div_le_div_of_nonneg_right (sub_le_sub_left ht.2.1 _) hpos)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hh.mono (fun _ h => h.1))
    (hh.mono (fun _ h => h.2))

end StarProof

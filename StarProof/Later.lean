import StarProof.Tail

namespace StarProof
noncomputable section
open Real Set Filter
open scoped Topology
variable {p c x z w l : ℝ}

theorem seed_ratio (hp' : p ≠ 2) : ∃ c : ℝ, 0 < c ∧ c^(p-1) < c := by
  rcases lt_or_gt_of_ne hp' with h|h
  · exact ⟨2,by norm_num,rpow_lt_self_of_one_lt (by norm_num) (by linarith)⟩
  exact ⟨1/2,by norm_num,rpow_lt_self_of_lt_one (by norm_num) (by norm_num) (by linarith)⟩

theorem seed_shift (hp : 1 < p) (_hc : 0 < c) (h : c^(p-1) < c) :
    ∃ x ∈ Ioo (0:ℝ) 1, (c+x)^p+c*(1-x)^p < c^p+c := by
  let f := fun t : ℝ => (c+t)^p+c*(1-t)^p
  have hid := hasDerivAt_id' (0:ℝ)
  have hd : HasDerivAt f (p*(c^(p-1)-c)) 0 := by
    have he := ((hid.const_add c).rpow_const (Or.inr hp.le)).add
      (((hid.const_sub 1).rpow_const (Or.inr hp.le)).const_mul c)
    convert he using 1
    rw [add_zero,sub_zero,one_rpow]
    ring
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE _)
  have hneg := mul_neg_of_pos_of_neg (zero_lt_one.trans hp) (sub_neg.mpr h)
  obtain ⟨t,ht',h1,h0⟩ := ((ht.eventually (gt_mem_nhds hneg)).and
    (((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin))).exists
  change slope f 0 t < 0 at ht'
  rw [slope_def_field,sub_zero,div_lt_iff₀ h0,zero_mul,sub_neg] at ht'
  exact ⟨t,⟨h0,h1⟩,by simpa only [f,add_zero,sub_zero,one_rpow,mul_one] using ht'⟩

/-- A two-value configuration with a uniform strict improvement over one, independent of graph size. -/
lemma seed_gain (hp : 1 < p) (hp' : p ≠ 2) :
    ∃ c z w l : ℝ, 0 < c ∧ 0 < z ∧ 1 < w ∧ 1 < l ∧ z=c*w ∧
      0 < sideF p l 1 z+c*sideF p l (-1) w := by
  obtain ⟨c,hc,hc'⟩ := seed_ratio hp'
  obtain ⟨x,hx,he⟩ := seed_shift hp hc hc'
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  have D : 0 < (c+x)^p+c*(1-x)^p := by positivity
  obtain ⟨l,hl,hg⟩ := exists_between ((one_lt_div D).mpr he)
  rw [lt_div_iff₀ D] at hg
  let w := 1/x
  have hw : 1 < w := (one_lt_div hx0).mpr hx.2
  have hw0 := zero_lt_one.trans hw
  have e : w*x = 1 := one_div_mul_cancel hx0.ne'
  refine ⟨c,c*w,w,l,hc,mul_pos hc hw0,hw,hl,rfl,?_⟩
  unfold sideF
  rw [show c*w+1=(c+x)*w by linarith only [e],show w+ -1=(1-x)*w by linarith only [e],
    mul_rpow hc.le hw0.le,mul_rpow (by positivity : 0 ≤ c+x) hw0.le,
    mul_rpow hx1.le hw0.le]
  linarith only [mul_lt_mul_of_pos_right hg (rpow_pos_of_pos hw0 p)]

lemma large_trial (hp : 1 < p) (hp' : p ≠ 2) :
    ∃ l : ℝ, 1 < l ∧ ∀ M : ℝ, ∃ n a b z w : ℝ,
      M < n ∧ M < a ∧ M < b ∧ Pair (n-1) a b z w ∧ l < amount p a b z w := by
  obtain ⟨c,z,w,l,hc,hz,hw,hl,hzw,hg⟩ := seed_gain hp hp'
  refine ⟨l,hl,?_⟩
  intro M
  let t := max (max (max 2 M) (M/c))
    ((-(1+1/z*sideF p l 1 z))/(sideF p l 1 z+c*sideF p l (-1) w))+1
  have ht : max (max (max 2 M) (M/c))
      ((-(1+1/z*sideF p l 1 z))/(sideF p l 1 z+c*sideF p l (-1) w)) < t :=
    lt_add_one _
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₁
  obtain ⟨ht2,htM⟩ := max_lt_iff.mp h₃
  rw [div_lt_iff₀ hc] at h₄
  rw [div_lt_iff₀ hg] at h₂
  let a := t+1/z
  let b := t*c
  have ha : t < a := lt_add_of_pos_right _ (by positivity)
  have ht0 : 0 < t := by linarith
  have hb0 : 0 < b := mul_pos ht0 hc
  have h : Pair (a+b+1-1) a b z w := by
    refine ⟨by linarith,ht0.trans ha,hb0,by ring,hw,?_⟩
    unfold a b
    rw [add_mul,one_div_mul_cancel hz.ne',hzw]
    ring
  refine ⟨a+b+1,a,b,z,w,by linarith,htM.trans ha,h₄,h,?_⟩
  rw [amount,lt_div_iff₀ (h.cap_pos p)]
  apply sub_pos.mp
  rw [← level_expand]
  unfold level a b
  linarith only [h₂]

theorem later_all (hp : 1 < p) (hp' : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) :
    ∃ n, start j < n ∧ 0 < gap (Λ p) j n := by
  obtain ⟨l,hl,ht⟩ := large_trial hp hp'
  obtain ⟨N,hN⟩ := fixed_tail hp hp' hl (show 1 ≤ j-1 by omega)
  obtain ⟨n,a,b,z,w,hn,ha,hb,h,he⟩ := ht (max N (start j))
  obtain ⟨hnN,hnj⟩ := max_lt_iff.mp hn
  have hf : Feasible n j := ⟨by omega,hnj⟩
  obtain ⟨X,Y,hg⟩ := top_exists hp hp' hf
  obtain ⟨x,y,hf'⟩ := top_exists hp hp' (hf.lower (show 1 ≤ j-1 by omega) (Nat.sub_le j 1))
  have hja : (j:ℝ) < a := by
    have h0 := (max_lt_iff.mp ha).2; unfold start at h0; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hjb : (j:ℝ) < b := by
    have h0 := (max_lt_iff.mp hb).2; unfold start at h0; linarith [Nat.cast_nonneg (α:=ℝ) j]
  refine ⟨n,hnj,?_⟩
  rw [gap,sub_pos]
  have hmin : min (amount p (U p (j-1) n) (V p (j-1) n) x y) (amount p a b z w) < Λ p j n := by
    rcases lt_or_gt_of_ne hp' with hh|hh
    · rw [min_comm]
      have hv : b < V p j n := by
        simp only [V,if_pos hh]; linarith only [h.total,hja]
      exact hg.between h hf'.toPair hv (V_dec hh (by omega : j-1 < j) n)
    have hv : V p j n < b := by simpa [V,not_lt.mpr hh.le] using hjb
    exact hg.between hf'.toPair h (V_inc hh (by omega : j-1 < j) n) hv
  rwa [hf'.amount_eq,min_eq_left ((hN n hnN).trans he.le)] at hmin

end
end StarProof

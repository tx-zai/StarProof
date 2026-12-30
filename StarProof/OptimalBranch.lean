import StarProof.Level

namespace StarProof
noncomputable section
open Set Real Filter
open scoped Topology
variable {p l m u v z w : ℝ}

structure TopPair (p l m u v z w : ℝ) : Prop extends Pair m u v z w where
  hp : 1 < p
  hl : 1 < l
  eq : level p l u v z w = 0
  bound : ∀ a b, Pair m u v a b → level p l u v a b ≤ 0

lemma top_of_amount (h : Pair m u v z w) (hp : 1 < p) (hl : 1 < height p u v)
    (he : amount p u v z w = height p u v) :
    TopPair p (height p u v) m u v z w :=
  ⟨h,hp,hl,(h.zero_iff _ _).mpr he,fun _ _ h' => (h'.le_iff _ _).mpr (h'.to_height hp)⟩

lemma attained_top (hp : 1 < p) (hu : 0 < u) (hv : 0 < v) (hm : 1 < m)
    (ht : u+v=m) (hl : 1 < height p u v) :
    ∃ z w, TopPair p (height p u v) m u v z w := by
  have hc : ContinuousOn (branch p u v) (Icc 0 1) :=
    fun _ hx => (branch_deriv hp hu hv hx).continuousAt.continuousWithinAt
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  have hg : IsGreatest (branch p u v '' Icc 0 1) (branch p u v a) := by
    refine ⟨⟨a,ha,rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hmax hx
  have he : height p u v = branch p u v a := hg.csSup_eq
  have ha0 : 0 < a := ha.1.lt_of_ne (by
    intro e
    rw [← e,branch_zero hp hu hv] at he
    linarith)
  have ha1 : a < 1 := by
    apply ha.2.lt_of_ne
    intro e
    obtain ⟨d,hd,he'⟩ := branch_inward_one hp hu hv
    have hh := (hasDerivAt_iff_tendsto_slope.mp he').mono_left (nhdsLT_le_nhdsNE _)
    obtain ⟨y,hy,h0,h1⟩ := ((hh.eventually (gt_mem_nhds hd)).and
      (((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
        (show ∀ᶠ y in 𝓝[<] (1:ℝ), y < 1 from self_mem_nhdsWithin))).exists
    change slope (branch p u v) 1 y < (0:ℝ) at hy
    rw [slope_def_field,div_lt_iff_of_neg (sub_neg.mpr h1),zero_mul,sub_pos] at hy
    have hh' : branch p u v y ≤ branch p u v a := hmax
      (show y ∈ Icc (0:ℝ) 1 from ⟨h0.le,h1.le⟩)
    rw [e] at hh'
    exact not_le.mpr hy hh'
  have h := pair_at hm hu hv ht ((one_lt_div ha0).mpr ha1)
  exact ⟨_,_,top_of_amount h hp hl ((h.change p ha0 (mul_one_div_cancel ha0.ne')).trans he.symm)⟩

theorem TopPair.stationary (h : TopPair p l m u v z w) :
    sideL p l 1 z + sideL p l (-1) w = 0 := by
  let f := fun t => level p l u v (z+v*t) (w+u*t)
  have hm : IsLocalMax f 0 := by
    have hc : Continuous (fun t => w+u*t) := by fun_prop
    have hw : 1 < w+u*0 := by simpa using h.hw
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hw)] with t ht
    change level p l u v (z+v*t) (w+u*t) ≤ level p l u v (z+v*0) (w+u*0)
    simp only [mul_zero,add_zero,h.eq]
    apply h.bound
    exact ⟨h.hm,h.hu,h.hv,h.total,ht,by linarith only [h.balance]⟩
  have dz (a b : ℝ) : HasDerivAt (fun t => a+b*t) b 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul b).const_add a)
  have dh (a b d : ℝ) : HasDerivAt (fun t => sideF p l d (a+b*t)) (-p*sideL p l d a*b) 0 := by
    simpa [Function.comp_def] using (sideF_deriv h.hp l d (a+b*0)).comp 0 (dz a b)
  have hd := (((dh z v 1).const_mul u).const_add 1).add ((dh w u (-1)).const_mul v)
  have hh := hm.hasDerivAt_eq_zero hd
  apply mul_left_cancel₀ (mul_pos (mul_pos h.hu h.hv) (zero_lt_one.trans h.hp)).ne'
  linarith only [hh]

theorem Pair.profile_eq (h : Pair m u v z w) (p l : ℝ) :
    (u*(m*z-1))*(profile p l m 1 z + profile p l m (-1) w) = m*level p l u v z w := by
  have hm := zero_lt_one.trans h.hm
  have h1 : 0 < m*w- -1 := by
    linarith only [mul_pos hm (zero_lt_one.trans h.hw)]
  have h2 : 0 < m*z-1 := pos_of_mul_pos_right
    ((h.line.symm ▸ mul_pos h.hv h1) : 0 < u*(m*z-1)) h.hu.le
  rw [mul_add,h.line,mul_assoc v _ (profile _ _ _ (-1) _),profile,profile,mul_div_cancel₀ _ h1.ne']
  rw [← h.line,mul_assoc u,mul_div_cancel₀ _ h2.ne']
  unfold level
  linarith only [h.total]

lemma Pair.factor_pos (h : Pair m u v z w) : 0 < u*(m*z-1) := by
  rw [h.line]
  exact mul_pos h.hv (by linarith [mul_pos (zero_lt_one.trans h.hm) (zero_lt_one.trans h.hw)])

lemma Pair.of_line (h : Pair m u v z w) {a b : ℝ} (hb : origin m (-1) < b)
    (he : u*(m*a-1)=v*(m*b- -1)) : Pair m u v a b := by
  norm_num [origin] at hb
  refine ⟨h.hm,h.hu,h.hv,h.total,hb,?_⟩
  apply mul_left_cancel₀ (zero_lt_one.trans h.hm).ne'
  linarith only [he,h.total]

theorem TopPair.profile_zero (h : TopPair p l m u v z w) :
    profile p l m 1 z + profile p l m (-1) w = 0 := by
  apply mul_left_cancel₀ h.factor_pos.ne'
  rw [h.profile_eq,h.eq,mul_zero,mul_zero]

theorem TopPair.profile_bound (h : TopPair p l m u v z w) (a b : ℝ)
    (_ha : origin m 1 < a) (hb : origin m (-1) < b)
    (he : u*(m*a-1)=v*(m*b- -1)) :
    profile p l m 1 a + profile p l m (-1) b ≤ 0 := by
  have ha := h.of_line hb he
  apply le_of_mul_le_mul_left _ ha.factor_pos
  rw [ha.profile_eq,mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (zero_lt_one.trans h.hm).le (h.bound a b ha)

theorem TopPair.slope_balance (h : TopPair p l m u v z w) :
    u*sideT p l m 1 z + v*sideT p l m (-1) w = 0 := by
  have e := h.eq
  unfold level at e
  have ha := congrArg (fun t => t*m) e
  have hb := congrArg (fun t => t*p*sideL p l 1 z) h.line
  dsimp only at ha hb
  have hw : sideL p l (-1) w = -sideL p l 1 z := by linarith only [h.stationary]
  unfold sideT
  rw [hw]
  linarith only [ha,hb,h.total]

end
end StarProof

import StarProof.Signs

namespace StarProof
noncomputable section
open Set Finset Filter Real
open scoped Topology
variable {p l x : ℝ} {m : ℕ} {y : Leaves m}

def delta (p l t : ℝ) := l*|t|^(p-2) - |t-1|^(p-2)

theorem phi_deriv (hp : 1 < p) (hx : x ≠ 0) :
    HasDerivAt (phi p) ((p-1)*|x|^(p-2)) x := by
  rcases lt_or_gt_of_ne hx with h|h
  · have hd := (((hasDerivAt_id' x).neg).rpow_const
      (p:=p-1) (Or.inl (neg_ne_zero.mpr hx))).neg
    have hh : HasDerivAt (phi p) (-(-1*(p-1)*(-x)^(p-1-1))) x := by
      apply hd.congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds h] with z hz
      exact phi_neg hp hz.le
    rw [abs_of_neg h]
    rwa [show p-1-1=p-2 by ring,neg_one_mul,neg_mul,neg_neg] at hh
  · have hd := (hasDerivAt_id' x).rpow_const (p:=p-1) (Or.inl hx)
    have hh : HasDerivAt (phi p) (1*(p-1)*x^(p-1-1)) x := by
      apply hd.congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds h] with z hz
      exact phi_pos hp hz.le
    rw [abs_of_pos h]
    rwa [one_mul,show p-1-1=p-2 by ring] at hh

theorem slope_deriv (hp : 1 < p) (l : ℝ) (hx : x ≠ 0) (hx' : x ≠ 1) :
    HasDerivAt (slopeTerm p l) ((p-1)*delta p l x) x := by
  have h := ((phi_deriv hp hx).const_mul l).sub
    ((phi_deriv hp (sub_ne_zero.mpr hx')).comp x ((hasDerivAt_id' x).sub_const 1))
  convert h using 1
  unfold delta
  ring

theorem second_nonpos {f g : ℝ → ℝ} {d : ℝ} (hmax : ∀ t, f t ≤ f 0)
    (hd : ∀ t, HasDerivAt f (g t) t) (hder : HasDerivAt g d 0) : d ≤ 0 := by
  have h0 : g 0 = 0 :=
    (IsMaxOn.isLocalMax (s:=Set.univ) (f:=f) (a:=0) (fun t _ => hmax t)
      Filter.univ_mem).hasDerivAt_eq_zero (hd 0)
  by_contra! h
  have ht := (hasDerivAt_iff_tendsto_slope.mp hder).mono_left (nhdsGT_le_nhdsNE _)
  obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.eventually (lt_mem_nhds h))
  have hu0 : 0 < u := hu
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g hu0
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hh : 0 < slope g 0 c := hs hc
  rw [slope_def_field,h0,sub_zero,sub_zero] at hh
  have hg := (div_pos_iff_of_pos_right hc.1).mp hh
  rw [he] at hg
  exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax u))
    (sub_nonneg.mpr hu0.le)) hg

/-- The full second variation, including directions with more than two
nonzero coordinates. -/
theorem Optimal.second (hy : Optimal p y) (hp : 1 < p) (hp' : p ≠ 2)
    (w : Leaves m) (hw : ∑ i, w i = 0) :
    0 ≤ ∑ i, delta p (ratio p y) (y i) * (w i)^2 := by
  let l := ratio p y
  let z := fun (i : Fin m) (t : ℝ) => y i + t*w i
  let f := fun t => 1 + ∑ i, term p l (z i t)
  let g := fun t => ∑ i, -p*slopeTerm p l (z i t)*w i
  have dz (i : Fin m) (t : ℝ) : HasDerivAt (z i) (w i) t := by
    simpa [z] using (((hasDerivAt_id' t).mul_const (w i)).const_add (y i))
  have hf (t : ℝ) : f t ≤ f 0 := by
    have he : f 0 = 0 := by simpa [f,z,l] using hy.eq
    rw [he]
    apply hy.bound (fun i => z i t)
    rw [avg_iff]
    simp only [z,sum_add_distrib,← mul_sum,hw,mul_zero,add_zero,(avg_iff y).mp hy.norm]
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    apply HasDerivAt.const_add
    apply HasDerivAt.sum
    intro i _
    exact (deriv_term hp l (z i t)).comp t (dz i t)
  have hg : HasDerivAt g (∑ i, -p*((p-1)*delta p l (y i)*w i)*w i) 0 := by
    apply HasDerivAt.sum
    intro i _
    have h0 : z i 0 = y i := by simp [z]
    have ha := hy.leaf_sign hp hp' i
    have hs := slope_deriv hp l (show z i 0 ≠ 0 by rw [h0]; rcases ha with h|h <;> linarith)
      (show z i 0 ≠ 1 by rw [h0]; rcases ha with h|h <;> linarith)
    have he := (((hs.comp 0 (dz i 0)).const_mul (-p)).mul_const (w i))
    rw [h0] at he
    exact he
  have h := second_nonpos hf hd hg
  have hp0 : 0 < p := by linarith
  apply nonneg_of_mul_nonneg_right _ (mul_pos hp0 (sub_pos.mpr hp))
  rw [Finset.mul_sum]
  apply neg_nonpos.mp
  rw [← sum_neg_distrib]
  convert h using 1
  apply sum_congr rfl
  intro i _
  dsimp [l]
  ring

end
end StarProof

import StarProof.Envelope
import Mathlib.Tactic.FieldSimp

/-! Realization of each feasible branch by vertex values on the original star graph. -/
namespace StarProof
noncomputable section
open Set Finset

variable {p x M : ℝ} {n k : ℕ}

theorem weighted_le {j : ℕ} {u v : ℝ} (hj : j ≤ n-1)
    (he : u = ((n-1 : ℕ):ℝ)-j) (hv : v = (j:ℝ)) (h : Valid p n M) (a b : ℝ) :
    let μ := (u*a+v*b)/(u+v+1)
    |μ|^p + (u*|a-μ|^p+v*|b-μ|^p) ≤ M * (u*|a|^p+v*|b|^p) := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s:=Finset.univ (α:=Fin (n-1))) (n:=j) (by simpa using hj)
  let y := fun i => if i ∈ s then b else a
  have hsum (g : ℝ → ℝ) : ∑ i, g (y i) = u*g a + v*g b := by
    have hstep (i : Fin (n-1)) : g (y i) = g a + if i ∈ s then g b-g a else 0 := by
      unfold y; split <;> ring
    simp only [hstep,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,Finset.filter_mem_eq_inter,Finset.univ_inter,
      nsmul_eq_mul,hs,he,hv]
    ring
  have hav : average 0 y = (u*a+v*b)/(u+v+1) := by
    have hz : ∑ i, y i = u*a+v*b := hsum (fun t => t)
    rw [average,zero_add,hz,show u+v=((n-1:ℕ):ℝ) by rw [he,hv]; ring]
  have hb := h 0 y
  simp only [zero_sub,abs_neg,sub_zero] at hb
  rw [hsum (fun t => |t-average 0 y|^p),hsum (fun t => |t|^p),hav] at hb
  exact hb

theorem branch_le {j : ℕ} {u v : ℝ} (hj : j ≤ n-1) (hu : 0 < u) (hv : 0 < v)
    (he : u = ((n-1 : ℕ):ℝ)-j) (he' : v = (j:ℝ))
    (hx : x ∈ Ioo (0:ℝ) 1) (h : Valid p n M) : branch p u v x ≤ M := by
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  have hh := weighted_le hj he he' h (v+(u+1)*x) (-(u*(1-x)))
  have hav : (u*(v+(u+1)*x)+v*(-(u*(1-x))))/(u+v+1) = u*x := by
    apply (div_eq_iff (by positivity)).mpr
    ring
  dsimp only at hh
  rw [hav,show v+(u+1)*x-u*x=v+x by ring,show -(u*(1-x))-u*x = -u by ring] at hh
  rw [abs_of_pos (by positivity : 0 < u*x),abs_of_pos (by positivity : 0 < v+x),
    abs_neg,abs_of_pos hu,abs_of_pos (by positivity : 0 < v+(u+1)*x),
    abs_neg,abs_of_pos (by positivity : 0 < u*(1-x)),Real.mul_rpow hu.le hx0.le,
    Real.mul_rpow hu.le hx1.le] at hh
  have hpow : u^p = u^(p-1)*u := by rw [← Real.rpow_add_one hu.ne',sub_add_cancel]
  rw [hpow] at hh
  apply (div_le_iff₀ (bot_pos hu hv (Ioo_subset_Icc_self hx) p)).mpr
  apply le_of_mul_le_mul_left _ hu
  unfold top bot
  linarith only [hh]

theorem envelope_lower (hp : 1 < p) (hp' : p ≠ 2) (hn : 4 ≤ n)
    (hf : Feasible (n:ℝ) k) (h : Valid p n M) : Λ p k n ≤ M := by
  obtain ⟨x,hx,he⟩ := (envelope_peak hp hp' hf).2.1
  rw [← he]
  obtain ⟨hu,hv⟩ := weights p hf.1 hf.2.le
  have hkn : 2*k+1 < n := by exact_mod_cast (show 2*(k:ℝ)+1 < n from hf.2)
  have hc : ((n-1 : ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hk : k ≤ n-1 := by omega
  by_cases ht : p < 2
  · apply branch_le (show n-1-k ≤ n-1 by omega) hu hv _ _ hx h
    · rw [Nat.cast_sub hk]; simp [U,ht]
    · rw [Nat.cast_sub hk,hc]; simp [V,ht]
  · apply branch_le hk hu hv _ _ hx h
    · simp [U,ht,hc]
    · simp [V,ht]

theorem valid_gt_one (hp : 1 < p) (hp' : p ≠ 2) (hn : 4 ≤ n)
    (h : Valid p n M) : 1 < M := by
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  exact (one_peak hp hp' h4).1.trans_le
    (envelope_lower hp hp' hn ⟨le_rfl,by unfold start; norm_num; linarith⟩ h)

end
end StarProof

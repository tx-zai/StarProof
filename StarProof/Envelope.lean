import StarProof.Branch

namespace StarProof
noncomputable section
open Set Real

def U (p : ℝ) (k : ℕ) (n : ℝ) := if p < 2 then (k:ℝ) else n-1-k
def V (p : ℝ) (k : ℕ) (n : ℝ) := if p < 2 then n-1-k else (k:ℝ)
def value (p : ℝ) (k : ℕ) (n : ℝ) := branch p (U p k n) (V p k n)
def Λ (p : ℝ) : Family := fun k n => sSup (value p k n '' Icc 0 1)

variable {p n : ℝ} {k : ℕ}

theorem weights (p : ℝ) (hk : 1 ≤ k) (hn : start k ≤ n) :
    0 < U p k n ∧ 0 < V p k n := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold start at hn
  unfold U V
  split <;> constructor <;> linarith

theorem orientation (hp' : p ≠ 2) (hf : Feasible n k) :
    U p k n * (V p k n)^(p-1) < V p k n * (U p k n)^(p-1) := by
  obtain ⟨hu,hv⟩ := weights p hf.1 hf.2.le
  have h : (k:ℝ) < n-1-k := by have hn := hf.2; unfold start at hn; linarith
  have he : (V p k n)^(p-1-1) < (U p k n)^(p-1-1) := by
    by_cases ht : p < 2
    · apply rpow_lt_rpow_of_neg hu _ (by linarith)
      simpa [U,V,ht] using h
    · apply rpow_lt_rpow hv.le _ (by linarith [lt_of_le_of_ne (le_of_not_gt ht) hp'.symm])
      simpa [U,V,ht] using h
  rw [Real.rpow_sub_one hv.ne',Real.rpow_sub_one hu.ne',div_lt_div_iff₀ hv hu] at he
  rwa [mul_comm (U p k n),mul_comm (V p k n)]

theorem envelope_peak (hp : 1 < p) (hp' : p ≠ 2) (hf : Feasible n k) :
    1 < Λ p k n ∧ IsGreatest (value p k n '' Ioo 0 1) (Λ p k n) := by
  obtain ⟨hu,hv⟩ := weights p hf.1 hf.2.le
  obtain ⟨M,hM,hc,ho⟩ := branch_peak hp hu hv (orientation hp' hf)
  have he : Λ p k n = M := hc.csSup_eq
  rw [he]
  exact ⟨hM,ho⟩

theorem value_one (p n : ℝ) : value p 1 n = oneLeaf p n := by
  funext x
  have h : n-1-1=n-2 := by ring
  by_cases ht : p < 2
  · simp [value,branch,top,bot,U,V,oneLeaf,ht,h,add_assoc,one_add_one_eq_two]
  · simp [value,branch,top,bot,U,V,oneLeaf,ht,h,show n-2+1=n-1 by ring]

theorem one_peak (hp : 1 < p) (hp' : p ≠ 2) (hn : 4 ≤ n) :
    1 < Λ p 1 n ∧ IsGreatest (oneLeaf p n '' Ioo 0 1) (Λ p 1 n) := by
  rw [← value_one]
  exact envelope_peak hp hp' ⟨le_rfl, by unfold start; norm_num; linarith⟩

theorem envelope_continuous (hp : 1 < p) (hk : 1 ≤ k) :
    ContinuousOn (Λ p k) (Ici (start k)) := by
  let S := Ici (start k)
  let K := Icc (0:ℝ) 1
  let F : S → K → ℝ := fun t x => value p k t x
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ p-1 := by linarith
  have hc : Continuous (fun z : S × K => F z.1 z.2) := by
    have hu : Continuous (fun z : S × K => U p k z.1.val) := by
      unfold U; by_cases ht : p < 2 <;> simp only [ht,ite_true,ite_false] <;> fun_prop
    have hv : Continuous (fun z : S × K => V p k z.1.val) := by
      unfold V; by_cases ht : p < 2 <;> simp only [ht,ite_true,ite_false] <;> fun_prop
    unfold F value branch
    apply Continuous.div
    · unfold top; fun_prop (disch := first | right; assumption | assumption)
    · unfold bot; fun_prop (disch := first | right; assumption | assumption)
    · intro z
      obtain ⟨hu',hv'⟩ := weights p hk (show start k ≤ z.1.val from z.1.property)
      exact (bot_pos hu' hv' z.2.property p).ne'
  have hcompact : IsCompact (univ : Set K) := isCompact_univ
  have hsup := hcompact.continuous_sSup (f:=F) hc
  rw [continuousOn_iff_continuous_restrict]
  have he : (Ici (start k)).restrict (Λ p k) = fun t : S => sSup (F t '' univ) := by
    funext t
    change sSup (value p k t.val '' K) = _
    apply congrArg sSup
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,mem_univ _,rfl⟩
    · rintro ⟨x,_,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
  rw [he]
  exact hsup

theorem gap_continuous (hp : 1 < p) (hk : 2 ≤ k) :
    ContinuousOn (gap (Λ p) k) (Ici (start k)) := by
  exact (envelope_continuous hp (show 1 ≤ k by omega)).sub
    ((envelope_continuous hp (show 1 ≤ k-1 by omega)).mono
      (Ici_subset_Ici.mpr (start_mono (Nat.sub_le _ _))))

end
end StarProof

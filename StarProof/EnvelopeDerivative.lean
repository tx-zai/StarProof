import StarProof.Partial
namespace StarProof
noncomputable section
open Real Set Filter
open scoped Topology
variable {p n w z : ℝ} {k : ℕ}

lemma partialW_cont (hp : 1 < p) (hf : Feasible n k) (hw : 1 < w) :
    ContinuousAt (fun x : ℝ × ℝ => partialW p k x.1 x.2) (n,w) := by
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ p-1 := by linarith
  obtain ⟨hu,hv⟩ := weights p hf.1 hf.2.le
  have hu' : ContinuousAt (fun x : ℝ × ℝ => U p k x.1) (n,w) :=
    by
      have hh := (U_deriv p k n).continuousAt.comp (show ContinuousAt Prod.fst (n,w) from continuousAt_fst)
      exact hh
  have hv' : ContinuousAt (fun x : ℝ × ℝ => V p k x.1) (n,w) :=
    by
      have hh := (V_deriv p k n).continuousAt.comp (show ContinuousAt Prod.fst (n,w) from continuousAt_fst)
      exact hh
  have hz : ContinuousAt (fun x : ℝ × ℝ => zAt (U p k x.1) (V p k x.1) x.2) (n,w) :=
    (continuousAt_const.add (hv'.mul continuousAt_snd)).div hu' hu.ne'
  have hcap : ContinuousAt (fun x : ℝ × ℝ => capacity p (U p k x.1) (V p k x.1)
      (zAt (U p k x.1) (V p k x.1) x.2) x.2) (n,w) := by
    unfold capacity
    fun_prop (disch := first | right; assumption | assumption)
  have hD := ((pair_at hf.m_gt hu hv (weights_add p n k) hw).cap_pos p).ne'
  have hc : ContinuousAt (fun x : ℝ × ℝ => fixedW p k x.1 x.2) (n,w) := by
    unfold fixedW amount
    apply ContinuousAt.div _ hcap hD
    fun_prop (disch := first | right; assumption | assumption)
  unfold partialW fractionD
  apply ContinuousAt.div _ hcap hD
  unfold fixedW at hc
  unfold changeNum sideF sideL
  fun_prop (disch := first | right; assumption | assumption)

theorem envelope_deriv (hp : 1 < p) (hp' : p ≠ 2) (hf : Feasible n k)
    (h : TopPair p (Λ p k n) (n-1) (U p k n) (V p k n) z w) :
    HasDerivAt (Λ p k) (partialW p k n w) n := by
  obtain ⟨y,hy,hm⟩ := arg_limit hp hp' hf h
  have hw := h.hw
  apply max_deriv (f:=fixedW p k) (g:=partialW p k) (partialW_cont hp hf hw) _ hy
  · unfold fixedW
    rw [h.zEq,h.amount_eq]
  · filter_upwards [hm,eventually_gt_nhds hf.2] with t ht hne
    obtain ⟨hu,hv⟩ := weights p hf.1 hf.2.le
    obtain ⟨hu',hv'⟩ := weights p hf.1 hne.le
    have htf : Feasible t k := ⟨hf.1,hne⟩
    exact ⟨ht.2,(pair_at hf.m_gt hu hv (weights_add p n k) ht.1).to_height hp,
      (pair_at htf.m_gt hu' hv' (weights_add p t k) hw).to_height hp⟩
  · have hs : ∀ᶠ x : ℝ × ℝ in 𝓝 (n,w), start k < x.1 :=
      (show ContinuousAt Prod.fst (n,w) from continuousAt_fst).eventually (lt_mem_nhds hf.2)
    have ht : ∀ᶠ x : ℝ × ℝ in 𝓝 (n,w), 1 < x.2 :=
      (show ContinuousAt Prod.snd (n,w) from continuousAt_snd).eventually (lt_mem_nhds hw)
    filter_upwards [hs,ht] with t h1 h2
    exact fixedW_deriv hp ⟨hf.1,h1⟩ h2

theorem derivative_high (ht : 2 < p) (hf : Feasible n k)
    (h : TopPair p (Λ p k n) (n-1) (U p k n) (V p k n) z w) :
    HasDerivAt (Λ p k) (sideA p (Λ p k n) 1 z / capacity p (U p k n) (V p k n) z w) n := by
  have he := envelope_deriv h.hp ht.ne' hf h
  unfold partialW fractionD at he
  rw [h.zEq,h.amount_eq] at he
  convert he using 1
  simp [sideA,changeNum,du,dv,not_lt.mpr ht.le]
  ring

theorem derivative_low (ht : p < 2) (hf : Feasible n k)
    (h : TopPair p (Λ p k n) (n-1) (U p k n) (V p k n) z w) :
    HasDerivAt (Λ p k) (sideA p (Λ p k n) (-1) w / capacity p (U p k n) (V p k n) z w) n := by
  have he := envelope_deriv h.hp ht.ne hf h
  unfold partialW fractionD at he
  rw [h.zEq,h.amount_eq] at he
  convert he using 1
  have hw : sideL p (Λ p k n) (-1) w = -sideL p (Λ p k n) 1 z := by linarith only [h.stationary]
  simp [sideA,changeNum,du,dv,ht,hw]
  ring

end
end StarProof

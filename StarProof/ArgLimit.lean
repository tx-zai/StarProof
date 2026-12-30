import StarProof.MaxDerivative

namespace StarProof
noncomputable section
open Set Filter Real
open scoped Topology
variable {p n x z w : ℝ} {k : ℕ}

lemma value_cont_at (hp : 1 < p) (h : Feasible n k) (hx : x ∈ Icc (0:ℝ) 1) :
    ContinuousAt (fun t : ℝ × ℝ => value p k t.1 t.2) (n,x) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < p-1 := by linarith
  have hu : Continuous (U p k) := by
    unfold U; by_cases ht : p < 2 <;> simp only [ht,ite_true,ite_false] <;> fun_prop
  have hv : Continuous (V p k) := by
    unfold V; by_cases ht : p < 2 <;> simp only [ht,ite_true,ite_false] <;> fun_prop
  obtain ⟨hu',hv'⟩ := weights p h.1 h.2.le
  unfold value branch
  apply ContinuousAt.div
  · apply Continuous.continuousAt
    unfold top; fun_prop (disch := first | right; positivity | positivity)
  · apply Continuous.continuousAt
    unfold bot; fun_prop (disch := first | right; positivity | positivity)
  exact (bot_pos hu' hv' hx p).ne'

lemma optimum_interior (hp : 1 < p) (hp' : p ≠ 2) (hf : Feasible n k)
    (hx : x ∈ Icc (0:ℝ) 1) (he : value p k n x = Λ p k n) : x ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hu,hv⟩ := weights p hf.1 hf.2.le
  have hh := (envelope_peak hp hp' hf).1
  refine ⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩
  · intro e
    rw [← e,value,branch_zero hp hu hv] at he
    linarith
  intro e
  rw [e] at he
  obtain ⟨d,hd,he'⟩ := branch_inward_one hp hu hv
  have ht := (hasDerivAt_iff_tendsto_slope.mp he').mono_left (nhdsLT_le_nhdsNE _)
  obtain ⟨y,hy,h0,h1⟩ := ((ht.eventually (gt_mem_nhds hd)).and
    (((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ y in 𝓝[<] (1:ℝ), y < 1 from self_mem_nhdsWithin))).exists
  change slope (value p k n) 1 y < (0:ℝ) at hy
  rw [slope_def_field,div_lt_iff_of_neg (sub_neg.mpr h1),zero_mul,sub_pos,he] at hy
  exact not_le.mpr hy ((envelope_peak hp hp' hf).2.2 ⟨y,⟨h0,h1⟩,rfl⟩)

theorem top_of_value (hp : 1 < p) (hp' : p ≠ 2) (hf : Feasible n k)
    (hx : x ∈ Ioo (0:ℝ) 1) (he : value p k n x = Λ p k n) :
    TopPair p (Λ p k n) (n-1) (U p k n) (V p k n)
      (zAt (U p k n) (V p k n) (1/x)) (1/x) := by
  obtain ⟨hu,hv⟩ := weights p hf.1 hf.2.le
  have h := pair_at hf.m_gt hu hv (weights_add p n k) ((one_lt_div hx.1).mpr hx.2)
  exact top_of_amount h hp (envelope_peak hp hp' hf).1
    ((h.change p hx.1 (mul_one_div_cancel hx.1.ne')).trans he)

theorem unique_value (hp : 1 < p) (hp' : p ≠ 2) (hf : Feasible n k)
    (h : TopPair p (Λ p k n) (n-1) (U p k n) (V p k n) z w)
    (hx : x ∈ Icc (0:ℝ) 1) (he : value p k n x = Λ p k n) : x = 1/w := by
  have ha := top_of_value hp hp' hf (optimum_interior hp hp' hf hx he) he
  rw [(h.unique ha hp').2,one_div_one_div]

theorem arg_limit (hp : 1 < p) (hp' : p ≠ 2) (hf : Feasible n k)
    (h : TopPair p (Λ p k n) (n-1) (U p k n) (V p k n) z w) :
    ∃ y : ℝ → ℝ, Tendsto y (𝓝 n) (𝓝 w) ∧
      ∀ᶠ t in 𝓝 n, 1 < y t ∧
        amount p (U p k t) (V p k t) (zAt (U p k t) (V p k t) (y t)) (y t) = Λ p k t := by
  have ex (t : ℝ) : ∃ x, start k < t → x ∈ Ioo (0:ℝ) 1 ∧ value p k t x = Λ p k t := by
    by_cases ht : start k < t
    · obtain ⟨x,hx,he⟩ := (envelope_peak hp hp' (show Feasible t k from ⟨hf.1,ht⟩)).2.1
      exact ⟨x,fun _ => ⟨hx,he⟩⟩
    exact ⟨0,fun hh => (ht hh).elim⟩
  choose a ha using ex
  have hc : ContinuousAt (Λ p k) n :=
    (envelope_continuous hp hf.1).continuousAt (Ici_mem_nhds hf.2)
  have ht : Tendsto a (𝓝 n) (𝓝 (1/w)) := by
    apply compact_arg_limit (f:=value p k) hc (fun _ hx => value_cont_at hp hf hx) _
      (fun _ hx he => unique_value hp hp' hf h hx he)
    filter_upwards [eventually_gt_nhds hf.2] with t ht
    exact ⟨Ioo_subset_Icc_self (ha t ht).1,(ha t ht).2⟩
  refine ⟨fun t => 1/a t,?_,?_⟩
  · have hh := tendsto_const_nhds (x:=(1:ℝ)) |>.div ht
      (one_div_ne_zero (zero_lt_one.trans h.hw).ne')
    rwa [one_div_one_div] at hh
  filter_upwards [eventually_gt_nhds hf.2] with t ht
  obtain ⟨hx,he⟩ := ha t ht
  have h' := top_of_value hp hp' (show Feasible t k from ⟨hf.1,ht⟩) hx he
  exact ⟨h'.hw,h'.amount_eq⟩

end
end StarProof

import StarProof.Compare

namespace StarProof
noncomputable section
open Set
variable {p n : ℝ} {i j k : ℕ}

theorem weights_add (p n : ℝ) (k : ℕ) : U p k n + V p k n = n-1 := by
  unfold U V
  split <;> ring

theorem Feasible.m_gt (h : Feasible n k) : 1 < n-1 := by
  have hn := h.2
  unfold start at hn
  linarith [show (1:ℝ) ≤ k by exact_mod_cast h.1]

theorem Feasible.lower (h : Feasible n k) (hi : 1 ≤ i) (hik : i ≤ k) : Feasible n i :=
  ⟨hi,(start_mono hik).trans_lt h.2⟩

theorem top_exists (hp : 1 < p) (hp' : p ≠ 2) (h : Feasible n k) :
    ∃ z w, TopPair p (Λ p k n) (n-1) (U p k n) (V p k n) z w := by
  obtain ⟨hu,hv⟩ := weights p h.1 h.2.le
  exact attained_top hp hu hv h.m_gt (weights_add p n k) (envelope_peak hp hp' h).1

theorem V_inc (ht : 2 < p) (h : i < j) (n : ℝ) : V p i n < V p j n := by
  simp [V,not_lt.mpr ht.le,h]

theorem V_dec (ht : p < 2) (h : i < j) (n : ℝ) : V p j n < V p i n := by
  simp [V,ht,h]

/-- Strict quasiconcavity in the branch index, including the equal-multiplicity boundary. -/
theorem peak_endpoint (hp : 1 < p) (hp' : p ≠ 2) (hi : 1 ≤ i)
    (hij : i < j) (hjk : j < k) (hn : start k ≤ n) :
    min (Λ p i n) (Λ p k n) < Λ p j n := by
  have hj : Feasible n j := by
    refine ⟨by omega,lt_of_lt_of_le ?_ hn⟩
    unfold start; linarith [show (j:ℝ)<k by exact_mod_cast hjk]
  obtain ⟨z,w,h⟩ := top_exists hp hp' hj
  by_cases hk : 1 < Λ p k n
  · obtain ⟨x,y,g⟩ := top_exists hp hp' (hj.lower hi hij.le)
    obtain ⟨hu,hv⟩ := weights p (show 1 ≤ k by omega) hn
    obtain ⟨X,Y,g'⟩ := attained_top hp hu hv hj.m_gt (weights_add p n k) hk
    rw [← g.amount_eq,show Λ p k n = amount p (U p k n) (V p k n) X Y from g'.amount_eq.symm]
    rcases lt_or_gt_of_ne hp' with ht|ht
    · rw [min_comm]
      exact h.between g'.toPair g.toPair (V_dec ht hjk n) (V_dec ht hij n)
    exact h.between g.toPair g'.toPair (V_inc ht hij n) (V_inc ht hjk n)
  exact (min_le_right _ _).trans_lt ((le_of_not_gt hk).trans_lt h.hl)

theorem peak_all (hp : 1 < p) (hp' : p ≠ 2) (n : ℝ) (i j k : ℕ) (hi : 1 ≤ i)
    (hij : i < j) (hjk : j < k) (hn : start k < n) :
    min (Λ p i n) (Λ p k n) < Λ p j n := peak_endpoint hp hp' hi hij hjk hn.le

end
end StarProof

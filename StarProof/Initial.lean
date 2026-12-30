import StarProof.Peak

namespace StarProof
noncomputable section
open Finset Set Real

variable {p M z w : ℝ} {m j n : ℕ}

lemma Pair.actual_equal (h : Pair (m:ℝ) j j z w) (hj : 2 ≤ j) (p : ℝ) :
    ∃ y : Leaves m, average 0 y = 1 ∧ ratio p y = amount p j j z w ∧
      Split p y j j z (w-1) := by
  have hm : j+j=m := by exact_mod_cast h.total
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s:=Finset.univ (α:=Fin m)) (n:=j) (by simpa using (show j ≤ m by omega))
  let y := fun i => if i ∈ s then -(w-1) else z+1
  have sc : sᶜ.card = j := by rw [card_compl,Fintype.card_fin,hs]; omega
  obtain ⟨i,hi,k,hk,hik⟩ := Finset.one_lt_card.mp (show 1 < sᶜ.card by omega)
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hsum (g : ℝ → ℝ) : ∑ i, g (y i) = j*g (z+1)+j*g (-(w-1)) := by
    have e := Cubic.two_sum (s:=s) (a:=z+1) (b:=w-1) (y:=y) (fun _ => rfl) g
    rw [hs,show (m:ℝ)-j=j by linarith only [h.total]] at e
    exact e
  have hav : average 0 y = 1 := by
    rw [avg_iff]
    linarith only [hsum (fun t => t),h.total,h.balance]
  refine ⟨y,hav,?_,by omega,by omega,hm,h.hz,sub_pos.mpr h.hw,hsum,
    ⟨i,if_neg (mem_compl.mp hi)⟩,⟨l,if_pos hl⟩,
    fun _ => ⟨i,k,hik,if_neg (mem_compl.mp hi),if_neg (mem_compl.mp hk)⟩⟩
  have hz := h.hz
  have hw := h.hw
  rw [ratio,deviation,input,hav,hsum (fun t => |t-1|^p),hsum (fun t => |t|^p),
    abs_one,one_rpow,add_sub_cancel_right,abs_of_pos hz,show -(w-1)-1= -w by ring,
    abs_neg,abs_of_pos (by linarith : 0 < w),abs_neg,abs_of_pos (sub_pos.mpr hw),
    abs_of_pos (by positivity : 0 < z+1),amount,capacity,add_assoc]
  
theorem equal_lt_best (hp : 1 < p) (hp' : p ≠ 2) (hj : 2 ≤ j)
    (h : Best p (2*j+1) M) : height p j j < M := by
  have hn : 4 ≤ 2*j+1 := by omega
  have hm : 1 < ((2*j+1-1:ℕ):ℝ) := by exact_mod_cast (show 1 < 2*j+1-1 by omega)
  have ht : (j:ℝ)+j = ((2*j+1-1:ℕ):ℝ) := by exact_mod_cast (show j+j = 2*j+1-1 by omega)
  have hj0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hM := valid_gt_one hp hp' hn h.1
  by_contra! hle
  obtain ⟨z,w,ha⟩ := attained_top hp hj0 hj0 hm ht (hM.trans_le hle)
  obtain ⟨y,hy,he,hs⟩ := ha.actual_equal hj p
  rw [ha.amount_eq] at he
  have hopt : Optimal p y := by
    refine ⟨hy,by linarith,?_⟩
    intro t
    apply le_trans _ (hle.trans he.ge)
    by_cases e : t = 0
    · simp [e,ratio,input,zero_rpow (by linarith : p ≠ 0)]; linarith
    exact (div_le_iff₀ (input_pos p e)).mpr ((valid_iff p _ _).mp h.1 t)
  rcases lt_or_gt_of_ne hp' with hp2|hp2
  · exact hs.not_equal hopt (by omega) hp hp2
  exact lt_irrefl _ (hs.direction_high hopt hp2)

lemma start_cast (j : ℕ) : ((2*j+1:ℕ):ℝ) = start j := by
  simp [start]

theorem initial_all (hp : 1 < p) (hp' : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) :
    gap (Λ p) j (start j) < 0 := by
  obtain ⟨i,hi,hB⟩ := best_group_all hp hp' (show 4 ≤ 2*j+1 by omega)
  have he := equal_lt_best hp hp' hj hB
  rw [start_cast] at hi he
  have hU : U p j (start j) = j := by unfold U start; split <;> ring
  have hV : V p j (start j) = j := by unfold V start; split <;> ring
  have hn : Λ p j (start j) = height p j j := by
    change height p (U p j (start j)) (V p j (start j)) = _
    rw [hU,hV]
  rw [← hn] at he
  rw [gap,sub_neg]
  have hij : i < j := by
    have h := hi.2; unfold start at h
    exact_mod_cast (show (i:ℝ)<j by linarith)
  by_cases e : i = j-1
  · rwa [← e]
  have h := peak_endpoint hp hp' hi.1 (show i < j-1 by omega) (show j-1 < j by omega)
    (le_refl (start j))
  rwa [min_eq_right he.le] at h

end
end StarProof

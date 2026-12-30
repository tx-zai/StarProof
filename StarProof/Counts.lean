import StarProof.TwoValues

namespace StarProof
noncomputable section
open Finset Real

/-- Multiplicity decomposition of the normalized leaf values into `Z + 1` and `-b`. -/
structure Split {m : ℕ} (p : ℝ) (y : Leaves m) (u v : ℕ) (Z b : ℝ) : Prop where
  hu : 1 ≤ u
  hv : 1 ≤ v
  count : u+v=m
  hz : 0 < Z
  hb : 0 < b
  sum : ∀ g : ℝ → ℝ, ∑ i, g (y i) = u*g (Z+1) + v*g (-b)
  pos : ∃ i, y i = Z+1
  neg : ∃ j, y j = -b
  pair : 2 ≤ u → ∃ i j, i ≠ j ∧ y i = Z+1 ∧ y j = Z+1

variable {p Z b : ℝ} {m u v : ℕ} {y : Leaves m}

theorem split_of_two (p : ℝ) (htwo :
    ∃ a b : ℝ, 1 < a ∧ 0 < b ∧ (∃ i, y i = a) ∧ (∃ j, y j = -b) ∧
      ∀ k, y k = a ∨ y k = -b) :
    ∃ u v Z b, Split p y u v Z b := by
  obtain ⟨a,b,ha,hb,⟨i,hi⟩,⟨j,hj⟩,h⟩ := htwo
  let s := univ.filter (fun k => y k = -b)
  have hs (k : Fin m) : k ∈ s ↔ y k = -b := by simp [s]
  have ht' : 0 < s.card := card_pos.mpr ⟨j,(hs j).mpr hj⟩
  have hc : s.card < m := by
    have hsub : s ⊂ univ := by
      refine ⟨subset_univ _,?_⟩
      intro hh
      have he := (hs i).mp (hh (mem_univ i))
      linarith
    simpa using card_lt_card hsub
  have hv (k : Fin m) : y k = if k ∈ s then -b else a := by
    split
    · exact (hs k).mp (by assumption)
    · exact (h k).resolve_right (by rw [← hs]; assumption)
  refine ⟨m-s.card,s.card,a-1,b,by omega,ht',by omega,by linarith,hb,?_,
    ⟨i,by rwa [sub_add_cancel]⟩,⟨j,hj⟩,?_⟩
  · intro g
    rw [Nat.cast_sub hc.le,sub_add_cancel]
    exact Cubic.two_sum hv g
  · intro hh
    have hc' : 1 < sᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨k,hk,l,hl,hkl⟩ := Finset.one_lt_card.mp hc'
    exact ⟨k,l,hkl,by rw [hv,if_neg (mem_compl.mp hk),sub_add_cancel],
      by rw [hv,if_neg (mem_compl.mp hl),sub_add_cancel]⟩

theorem Optimal.split (hy : Optimal p y) (hp : 1 < p) (hp' : p ≠ 2) (ht : p < 3) :
    ∃ u v Z b, Split p y u v Z b :=
  split_of_two p (hy.two_values hp hp' ht)

theorem Split.balance (h : Split p y u v Z b) (hy : Optimal p y) :
    (u:ℝ)*Z = v*(b+1)+1 := by
  have he : (u:ℝ)+v = m := by exact_mod_cast h.count
  linarith [h.sum (fun x => x),(avg_iff y).mp hy.norm]

theorem Split.euler (h : Split p y u v Z b) (hy : Optimal p y) (hp : 1 < p) (hp' : p ≠ 2) :
    ∃ L : ℝ, 0 < L ∧ (2 < p → 1 < L) ∧
      L = ratio p y * (Z+1)^(p-1) - Z^(p-1) ∧
      ((m:ℝ)+1)*L = 1-((u:ℝ)*Z^(p-1)-v*(b+1)^(p-1)) ∧
      (2 ≤ u → Z^(p-2) ≤ L) := by
  obtain ⟨L,he,hs⟩ := hy.euler hp
  obtain ⟨i,hi⟩ := h.pos
  have hz := h.hz
  have hb := h.hb
  have hza : 0 < Z+1 := by positivity
  have heq := he i
  rw [hi,over_one hp (by linarith : 1 < Z+1),add_sub_cancel_right] at heq
  have hg : Z^(p-1) < (Z+1)^(p-1) :=
    rpow_lt_rpow hz.le (by linarith) (by linarith)
  have hl : 0 < L := by
    linarith [mul_lt_mul_of_pos_right hy.gt (rpow_pos_of_pos hza (p-1))]
  refine ⟨L,hl,fun ht => hy.gt.trans ((hy.high ht i).trans_eq (he i)),heq.symm,?_,?_⟩
  · rw [h.sum (fun t => phi p (t-1)),add_sub_cancel_right,phi_pos hp hz.le,
      phi_neg hp (by linarith : -b-1 ≤ 0),show -(-b-1)=b+1 by ring] at hs
    linarith
  · intro hu
    obtain ⟨j,k,hjk,hj,hk⟩ := h.pair hu
    have hd := hy.pair hp hp' hjk
    rw [hj,hk,delta,add_sub_cancel_right,abs_of_pos hz,abs_of_pos hza] at hd
    have hd' : Z^(p-2) ≤ ratio p y * (Z+1)^(p-2) := by linarith
    have ha (t : ℝ) (ht : 0 < t) : t^(p-1)=t^(p-2)*t := by
      rw [← Real.rpow_add_one ht.ne',show p-2+1=p-1 by ring]
    rw [ha _ hza,ha _ hz] at heq
    linarith [mul_le_mul_of_nonneg_right hd' hza.le]

end
end StarProof

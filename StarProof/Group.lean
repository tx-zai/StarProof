import StarProof.Equal

namespace StarProof
noncomputable section
open Real Set
variable {p Z b : ℝ} {m u v n : ℕ} {y : Leaves m}

theorem Split.score (h : Split p y u v Z b) (hy : Optimal p y) :
    ∃ x ∈ Ioo (0:ℝ) 1, branch p u v x = ratio p y := by
  have hu : (0:ℝ) < u := by exact_mod_cast h.hu
  have hv : (0:ℝ) < v := by exact_mod_cast h.hv
  have hz := h.hz
  have hb := h.hb
  let x := 1/(b+1)
  have hx : x ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [x]; positivity,
    (div_lt_one (by positivity : 0 < b+1)).mpr (by linarith)⟩
  refine ⟨x,hx,?_⟩
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  let c := (u:ℝ)*x
  have hc : 0 < c := by dsimp [c]; positivity
  have eb : x*(b+1)=1 := one_div_mul_cancel (by positivity)
  have ez : c*Z=v+x := by
    have he := congrArg (fun t => x*t) (h.balance hy)
    dsimp only at he
    unfold c
    linarith only [he,congrArg (fun t => (v:ℝ)*t) eb]
  have ea : c*(Z+1) = v+((u:ℝ)+1)*x := by rw [mul_add,ez]; unfold c; ring
  have ew : c*(-b) = -(u*(1-x)) := by
    dsimp [c]
    rw [show 1-x=x*b by linarith only [eb]]
    ring
  have huq : (u:ℝ)^p = u^(p-1)*(u:ℝ) := by rw [← rpow_add_one hu.ne',sub_add_cancel]
  have e1 : deviation p (c • y) = u * top p u v x := by
    unfold deviation
    rw [avg_scale,hy.norm,mul_one,abs_of_pos hc]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [h.sum (fun t => |c*t-c|^p),show c*(Z+1)-c=v+x by linarith only [ez],
      ew,show -(u*(1-x))-c=-(u:ℝ) by unfold c; ring,abs_neg,abs_of_pos hu,
      abs_of_pos (by positivity : 0 < v+x)]
    unfold top c
    rw [mul_rpow hu.le hx0.le,huq]
    ring
  have e2 : input p (c • y) = u * bot p u v x := by
    simp only [input,Pi.smul_apply,smul_eq_mul]
    rw [h.sum (fun t => |c*t|^p),ea,ew,abs_neg,abs_of_pos (by positivity : 0 < (u:ℝ)*(1-x)),
      abs_of_pos (by positivity : 0 < v+((u:ℝ)+1)*x),mul_rpow hu.le hx1.le,huq]
    unfold bot
    ring
  rw [← ratio_scale p y hc.ne',ratio,e1,e2,mul_div_mul_left _ _ hu.ne']
  rfl

theorem Split.feasible (h : Split p y u v Z b) (hy : Optimal p y) (hm : 3 ≤ m)
    (hp : 1 < p) (hp' : p ≠ 2) :
    ∃ k, Feasible ((m:ℝ)+1) k ∧ ratio p y ≤ Λ p k (m+1) := by
  obtain ⟨x,hx,he⟩ := h.score hy
  have hc : (u:ℝ)+v = m := by exact_mod_cast h.count
  have hcount := h.count
  rcases lt_or_gt_of_ne hp' with ht|ht
  · have hlt : u < v := (h.direction_low hy hp ht).lt_of_ne
      (by intro e; subst v; exact h.not_equal hy hm hp ht)
    have hf : Feasible ((m:ℝ)+1) u := ⟨h.hu,by
      unfold start
      exact_mod_cast (show 2*u+1 < m+1 by omega)⟩
    refine ⟨u,hf,(envelope_peak hp hp' hf).2.2 ⟨x,hx,?_⟩⟩
    simpa only [value,U,V,if_pos ht,show (m:ℝ)+1-1-u=v by linarith] using he
  · have hlt := h.direction_high hy ht
    have hf : Feasible ((m:ℝ)+1) v := ⟨h.hv,by
      unfold start
      exact_mod_cast (show 2*v+1 < m+1 by omega)⟩
    refine ⟨v,hf,(envelope_peak hp hp' hf).2.2 ⟨x,hx,?_⟩⟩
    simpa only [value,U,V,if_neg (not_lt.mpr ht.le),show (m:ℝ)+1-1-v=u by linarith] using he

/-- Equality of the graph optimum and the largest feasible branch value under the two-value reduction. -/
theorem reduced_of_split (hp : 1 < p) (hp' : p ≠ 2)
    (hs : ∀ m : ℕ, 3 ≤ m → ∀ y : Leaves m, Optimal p y → ∃ u v Z b, Split p y u v Z b) :
    Reduced p (Λ p) := by
  refine ⟨fun n hn => (one_peak hp hp' (show (4:ℝ) ≤ n by exact_mod_cast hn)).2,?_⟩
  intro n hn M
  constructor
  · exact fun h k hk => envelope_lower hp hp' hn hk h
  · intro h
    obtain ⟨y,hy⟩ := optimal_exists hp hp' hn
    obtain ⟨u,v,Z,b,hd⟩ := hs (n-1) (by omega) y hy
    obtain ⟨k,hk,hl⟩ := hd.feasible hy (by omega) hp hp'
    have he : ((n-1:ℕ):ℝ)+1=n := by exact_mod_cast (show n-1+1=n by omega)
    rw [he] at hk hl
    exact upper_valid hp (fun w => (hy.max w).trans (hl.trans (h k hk)))

theorem reduced_below_three (hp : 1 < p) (hp' : p ≠ 2) (ht : p < 3) :
    Reduced p (Λ p) :=
  reduced_of_split hp hp' (fun _ _ _ hy => hy.split hp hp' ht)

theorem small_star (hp : 1 < p) (hp' : p ≠ 2) (ht : p < 3)
    (hn : 4 ≤ n) (hn' : n ≤ 5) : Exact p n := by
  rw [(reduced_below_three hp hp' ht).exact_iff hn]
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨⟨le_rfl,by unfold start; norm_num; linarith⟩,?_⟩
  rintro i ⟨hi,hi'⟩
  have hi'' : 2*i+1 < n := by exact_mod_cast (show 2*(i:ℝ)+1 < n from hi')
  rw [show i=1 by omega]

end
end StarProof

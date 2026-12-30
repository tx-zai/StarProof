import StarProof.Cubic
namespace StarProof.Cubic
set_option maxHeartbeats 10000000
set_option maxRecDepth 5000

/-- The rational parameter `19/3` certifies all 56 branch comparisons for `n ≤ 19`. -/
theorem small_cert {n k : ℕ} (hk : 2 ≤ k) (hkn : 2*k+1 < n) (hn : n ≤ 19) :
    Check n k 1 (19/3) := by
  have hk8 : k ≤ 8 := by omega
  interval_cases k <;> (have hlow : _ := hkn; norm_num at hlow; interval_cases n)
  all_goals norm_num [Check,disc,A,B,C,D,num,den]

theorem small_domination {n k : ℕ} (hk : 2 ≤ k) (hkn : 2*k+1 < n)
    (hn : n ≤ 19) {b : ℝ} (hb : 0 ≤ b) : R n k b < R n 1 (19/3) :=
  check_sound (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast (show 0 < k by omega))
    (by norm_num) hb (by norm_num) (small_cert hk hkn hn)

end StarProof.Cubic

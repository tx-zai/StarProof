import StarProof

open StarProof Set

-- Definitions of the star-graph norm, variation, branch values, and threshold conditions.
#print StarProof.average
#print StarProof.centeredNorm
#print StarProof.variation
#print StarProof.starRatios
#print StarProof.starConstant
#print StarProof.candidateNorm
#print StarProof.candidateValues
#print StarProof.Valid
#print StarProof.Best
#print StarProof.oneLeaf
#print StarProof.Exact
#print StarProof.Cutoff
#print StarProof.AllExponents
#print StarProof.U
#print StarProof.V
#print StarProof.branch
#print StarProof.top
#print StarProof.bot
#print StarProof.value
#print StarProof.Λ
#print StarProof.Feasible
#print StarProof.Thresholds
#print StarProof.Crossing
#print StarProof.Remaining

#check StarProof.Cubic.star_three
#check StarProof.Cubic.sharp_three
#check StarProof.best_exists
#check StarProof.Optimal.second
#check StarProof.roots_bound
#check StarProof.Optimal.no_negative_pair_high
#check StarProof.Optimal.two_values_all
#check StarProof.reduced_all
#check StarProof.small_star_all
#check StarProof.unique_parameter
#check StarProof.peak_all
#check StarProof.initial_all
#check StarProof.later_all
#check StarProof.gap_continuous
#check StarProof.envelope_deriv
#check StarProof.negative_slope
#check StarProof.TopPair.slope_high
#check StarProof.TopPair.slope_low
#check StarProof.rises_all
#check StarProof.remaining_proved
#check StarProof.unique_crossing_all
#check StarProof.sharp_threshold
#check StarProof.exact_threshold
#check StarProof.all_exponents
#check StarProof.via_original_obligations
#check StarProof.graph_norm_max
#check StarProof.sharp_norm
#check StarProof.conjecture_3_1

-- Definitional equality with the two explicit norm formulas in Xiang–Zhao Conjecture 3.1.
example (p : ℝ) (hp : 1 < p) (hp' : p ≠ 2) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ n : ℕ, 4 ≤ n →
      (IsGreatest ((fun x : ℝ =>
        (if p < 2 then
          (((n:ℝ)-2+x)^p+((n:ℝ)-2)+x^p) / (((n:ℝ)-2+2*x)^p+((n:ℝ)-2)*(1-x)^p)
        else
          ((1+x)^p+((n:ℝ)-2)^(p-1)*(1+x^p)) /
          ((1+((n:ℝ)-1)*x)^p+((n:ℝ)-2)^(p-1)*(1-x)^p))^(1/p)) '' Ioo 0 1)
          (sSup {r | ∃ (c : ℝ) (y : Fin (n-1) → ℝ), 0 < variation p c y ∧
            centeredNorm p c y / variation p c y = r}) ↔ n ≤ N) :=
  conjecture_3_1 p hp hp'

example : ∀ p : ℝ, 1 < p → p ≠ 2 → ∃ N : ℕ, 5 ≤ N ∧
    ∀ n : ℕ, 4 ≤ n → (Exact p n ↔ n ≤ N) := all_exponents
example : ∀ n : ℕ, 4 ≤ n → (Exact 3 n ↔ n ≤ 19) := Cubic.star_three

#print axioms StarProof.Cubic.star_three
#print axioms StarProof.Cubic.sharp_three
#print axioms StarProof.best_exists
#print axioms StarProof.Optimal.second
#print axioms StarProof.roots_bound
#print axioms StarProof.Optimal.no_negative_pair_high
#print axioms StarProof.Optimal.two_values_all
#print axioms StarProof.reduced_all
#print axioms StarProof.small_star_all
#print axioms StarProof.unique_parameter
#print axioms StarProof.peak_all
#print axioms StarProof.initial_all
#print axioms StarProof.later_all
#print axioms StarProof.gap_continuous
#print axioms StarProof.envelope_deriv
#print axioms StarProof.negative_slope
#print axioms StarProof.TopPair.slope_high
#print axioms StarProof.TopPair.slope_low
#print axioms StarProof.rises_all
#print axioms StarProof.remaining_proved
#print axioms StarProof.unique_crossing_all
#print axioms StarProof.sharp_threshold
#print axioms StarProof.exact_threshold
#print axioms StarProof.all_exponents
#print axioms StarProof.via_original_obligations
#print axioms StarProof.graph_norm_max
#print axioms StarProof.sharp_norm
#print axioms StarProof.conjecture_3_1

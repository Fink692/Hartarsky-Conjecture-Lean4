import Hartarsky.Main
import Hartarsky.SnakeMetric
import Hartarsky.Semantics
import Hartarsky.Examples
import Hartarsky.Clocks

/-!
# Public statement and dependency inspection

The type below uses the original binder order, with the maximum
fully qualified. Its entire proof is one application of the result.
-/
namespace HartarskyAudit

theorem target (r : ℕ) (hr : 3 ≤ r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
        c * ((2 : ℝ) ^ d / (d : ℝ)) ≤ (Hartarsky.M r d : ℝ) ∧
        (Hartarsky.M r d : ℝ) ≤ C * ((2 : ℝ) ^ d / (d : ℝ)) :=
  Hartarsky.conjecture14 r hr

end HartarskyAudit

namespace Hartarsky.Paper

/-- There is a true longest finishing time with both asymptotic bounds.
Only seeds, bit flips, the first completed round and ordinary arithmetic
appear in the assertion after unfolding the definitions in Semantics. -/
theorem via_flips (r : ℕ) (hr : 3 ≤ r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ N : ℕ, 1 ≤ N ∧ ∀ d : ℕ, N ≤ d →
        ∃ t : ℕ, greatest r d t ∧
        c * ((2 : ℝ) ^ d / (d : ℝ)) ≤ (t : ℝ) ∧
        (t : ℝ) ≤ C * ((2 : ℝ) ^ d / (d : ℝ)) := by
  obtain ⟨c,C,hc,hC,N,hN,bound⟩ := HartarskyAudit.target r hr
  exact ⟨c,C,hc,hC,N,hN,fun d hd => ⟨_, (greatest_iff r d _).mpr rfl, bound d hd⟩⟩

end Hartarsky.Paper

#check @Hartarsky.conjecture14
#print Hartarsky.conjecture14
#print HartarskyAudit.target

#print Hartarsky.Q
#print Hartarsky.hamming
#print Hartarsky.neighbours
#print Hartarsky.update
#print Hartarsky.state
#print Hartarsky.Percolates
#print Hartarsky.time
#print Hartarsky.seeds
#print Hartarsky.M
#print Hartarsky.IsThreeSnake
#print Hartarsky.Tri
#print Hartarsky.reach
#print Hartarsky.Paper.toggle
#print Hartarsky.Paper.active
#print Hartarsky.Paper.first
#print Hartarsky.Paper.greatest
#check @Hartarsky.Paper.greatest_iff
#check @Hartarsky.Paper.nontrivial_iff
#check @Hartarsky.Paper.via_flips

#check @Hartarsky.card_cube
#check @Hartarsky.degree
#check @Hartarsky.time_full
#check @Hartarsky.time_erase
#check @Hartarsky.time_le_M
#check @Hartarsky.M_attained
#check @Hartarsky.excluded_fallback
#check @Hartarsky.snake_iff
#check @Hartarsky.long_snake_for
#check @Hartarsky.slow_process_bound
#check @Hartarsky.Layer.same_time
#check @Hartarsky.upper
#check @Hartarsky.common_neighbours_bound
#check @Hartarsky.Arrival.trace
#check @Hartarsky.Arrival.trace_count
#check @Hartarsky.upper_trace
#check @Hartarsky.upper_asymptotic
#check @Hartarsky.lower

#print ActivationTimes.Valid
#print ActivationTimes.Peak
#check @ActivationTimes.unique_maximum
#check @ActivationTimes.explicit_peak
#check @Consumer.two_rounds

#print axioms Consumer.conjecture14
#print axioms Consumer.threshold_zero
#print axioms Consumer.threshold_degree
#print axioms Consumer.two_rounds
#print axioms Consumer.takes_two
#print axioms ActivationTimes.exact_signature
#print axioms ActivationTimes.unique_maximum
#print axioms ActivationTimes.explicit_peak
#print axioms Cue.incident_face
#print axioms Cue.saved_distance
#print axioms Cue.ten_phases
#print axioms Cue.lift_schedule
#print axioms Cue.bridge_separation
#print axioms Hartarsky.card_cube
#print axioms Hartarsky.degree
#print axioms Hartarsky.time_full
#print axioms Hartarsky.time_erase
#print axioms Hartarsky.time_le_M
#print axioms Hartarsky.M_attained
#print axioms Hartarsky.excluded_fallback
#print axioms Hartarsky.snake_iff
#print axioms Hartarsky.IsThreeSnake.distance_two
#print axioms Hartarsky.basis_for
#print axioms Hartarsky.traversal
#print axioms Hartarsky.Schedule.assemble
#print axioms Hartarsky.Schedule.labels
#print axioms Hartarsky.expand_six
#print axioms Hartarsky.long_snake
#print axioms Hartarsky.long_snake_for
#print axioms Hartarsky.Slow.exact_stage
#print axioms Hartarsky.Slow.eventual
#print axioms Hartarsky.slow_process
#print axioms Hartarsky.slow_process_bound
#print axioms Hartarsky.slow_transfer
#print axioms Hartarsky.Layer.same_time
#print axioms Hartarsky.raise_threshold
#print axioms Hartarsky.upper
#print axioms Hartarsky.common_neighbours_bound
#print axioms Hartarsky.Arrival.trace
#print axioms Hartarsky.Arrival.trace_count
#print axioms Hartarsky.upper_trace
#print axioms Hartarsky.upper_asymptotic
#print axioms Hartarsky.lower
#print axioms Hartarsky.conjecture14
#print axioms HartarskyAudit.target
#print axioms Hartarsky.Paper.active_iff
#print axioms Hartarsky.Paper.first_iff
#print axioms Hartarsky.Paper.greatest_iff
#print axioms Hartarsky.Paper.nontrivial_iff
#print axioms Hartarsky.Paper.via_flips

set_option pp.all true in
#check @Hartarsky.conjecture14

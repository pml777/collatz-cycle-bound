import Joined.Forward

/-! The length bound from the two finite tests and convergence below the floor. -/

namespace Collatz.Composite.Arc
noncomputable section
set_option autoImplicit false
open Function
variable {x y i t q h a n j v r ℓ D W K L U m N : ℕ} {b : ℕ → ℕ}

def len : ℕ := 2^28 * 8192
def period : ℕ := 3798934114911
def turns : ℕ := 2396860564955

/-- Only the new edges, as in the actual native computation. -/
def ArcTest : Prop :=
  ∃ c : ℕ → ℕ → ℕ, Pieces (2^71) (2^15) 7 5 65536 q₂ h₂
      (2^28) 8192 12 c ∧ c 8192 0 = lastAnchor

/-- Arbitrary tail table indexed by date on the new circle. We need
    neither a full old grid nor even names for its missing positions. -/
structure Tail (b : ℕ → ℕ) : Prop where
  stop : b period = 4*2^71*2^52
  meet : 4*2^52*lastAnchor + 2^52*2^15 ≤ 2^15*b len
  room : ∀ i, len ≤ i → i < period → b (i+1) < 3*(4*2^71*2^52)
  localcheck : ∀ i, len ≤ i → i < period → LocalTest (2^71) (2^52) 65536
    (3^(revs period turns (i+1)-revs period turns i)) (b i) (b (i+1))

theorem erase_unused {b' : ℕ → ℕ} (e : Tail b)
    (same : ∀ i, len ≤ i → i ≤ period → b i = b' i) : Tail b' where
  stop := by rw [← same _ (by decide) le_rfl]; exact e.stop
  meet := by rw [← same _ le_rfl (by decide)]; exact e.meet
  room := by
    intro i hi hn
    rw [← same _ (by omega) hn]
    exact e.room i hi hn
  localcheck := by
    intro i hi hn
    rw [← same i hi hn.le, ← same _ (by omega) hn]
    exact e.localcheck i hi hn

theorem one_list (old : Tail b) (arc : ArcTest) :
    ∃ B : ℕ → ℕ, PrintedList (2^71) period len (2^15) (2^52) 7 65536 65536
      (revs period turns) B (fun _ => 5) b := by
  obtain ⟨c,p,final⟩ := arc
  have hp := pieces_to_segment p (by decide) (by decide) (by decide) (by decide)
  refine ⟨atDate c (2^28), by decide,hp.up,by decide,by decide,by decide,
    hp.first,old.stop,hp.band,?_,hp.large,hp.check,?_,old.room,old.localcheck⟩
  · intro i hi
    have low : i+1 < q₂ := lt_of_le_of_lt hi (by decide : len < q₂)
    have inside : i+1 ≤ period := le_trans hi (by decide : len ≤ period)
    have det : q₂*turns = period*h₂+1 := by decide
    rw [revs_prefix det low inside, revs_prefix det (by omega : i < q₂)
        (by omega : i ≤ period), (ang_shift (by decide : h₂ < q₂) i).2,
        Nat.add_sub_cancel_left]
    exact hp.link i hi
  · rw [len,at_start (by decide),final]
    exact old.meet

/-- No assumption about a strict inequality at a date or on any block.
    No supposition about edges outside the retained tail. -/
theorem one_circle (old : Tail b) (arc : ArcTest)
    (ret : T^[t] x = x) (pos : 0 < t) (all : ∀ i < t, 2^71 ≤ T^[i] x) :
    t*turns ≤ period*odds t x := by
  obtain ⟨B,p⟩ := one_list old arc
  have circle := p.tour (revs_zero ..)
    (fun i _ => revs_mono (by decide : turns < period) i)
  rw [revs_last (by decide : 0 < period)] at circle
  exact circle.turn ret pos (by decide) all

def Strong (t k : ℕ) : Prop :=
  3^k < 2^t ∧ t*2396860564955 ≤ 3798934114911*k ∧
  3798934114911 ≤ t ∧ 2396860564955 ≤ k ∧ 6195794679866 ≤ t+k

theorem lengths_from_turn (ret : T^[t] x = x) (pos : 0 < t)
    (turn : t*2396860564955 ≤ 3798934114911*odds t x) :
    Strong t (odds t x) := by
  have nz : odds t x ≠ 0 := by omega
  have s := return_sign ret pos
  obtain ⟨u,v⟩ := lengths next_det (strict_det powersH s nz) turn
  exact ⟨s,turn,u,v,by omega⟩

/-- Transfer the relevant printed positions only. -/
def kept (i : ℕ) := printed (proj q₂ period turns i)
theorem kept_tail (old : Test2) : Tail kept where
  stop := by rw [kept,proj_last]; exact start_row
  meet := by
    rw [kept,show proj q₂ period turns len = lastSlot by decide +kernel]
    exact reach
  room := fun i _ _ =>
    (band.band _ (proj_bound (by decide : 0 < q₂) (by decide : 0 < period) turns (i+1))).2
  localcheck := by
    intro i hi hn
    obtain ⟨e,z⟩ := proj_step (by decide : h₂ < q₂) (by decide : turns < period)
      (by decide) (lt_of_lt_of_le (by decide : 0 < len) hi) hn
    rw [z,kept,kept,e]
    exact carry guard old _ (proj_bound (by decide : 0 < q₂) (by decide : 0 < period) turns i)

theorem high_splice (old : Test2) (arc : ArcTest) (ret : T^[t] x = x)
    (pos : 0 < t) (all : ∀ i < t, 2^71 ≤ T^[i] x) :
    Strong t (odds t x) :=
  lengths_from_turn ret pos (one_circle (kept_tail old) arc ret pos all)

theorem splice (old : Test2) (arc : ArcTest) (below : Below (2^71))
    (ret : T^[t] x = x) (pos : 0 < t) (nontrivial : 2 < x) :
    Strong t (odds t x) :=
  high_splice old arc ret pos (fun _ i => high_of_below below ret pos nontrivial t _ i.le)

theorem first_removed (old : Test2) (arc : ArcTest)
    (ret : T^[q₂] x = x) (all : ∀ i < q₂, 2^71 ≤ T^[i] x) : False := by
  have h := (high_splice old arc ret (by decide) all).2.2.1
  exact (by decide : ¬ 3798934114911 ≤ q₂) h

#print axioms erase_unused
#print axioms one_list
#print axioms one_circle
#print axioms lengths_from_turn
#print axioms kept_tail
#print axioms high_splice
#print axioms splice
#print axioms first_removed
end
end Collatz.Composite.Arc

namespace Collatz.Composite
open Function

/-- Inputs for the two tables are explicit. The native programs and
    the verification below 2^71 are outside this theorem. -/
theorem cycle_bound {x t : ℕ} (grid : Test2) (forward : Arc.ArcTest)
    (floor : Below (2^71)) (loop : T^[t] x = x) (ht : 0 < t) (hx : 2 < x) :
    3 ^ odds t x < 2 ^ t ∧
    2396860564955 * t ≤ 3798934114911 * odds t x ∧
    3798934114911 ≤ t ∧ 2396860564955 ≤ odds t x ∧
    6195794679866 ≤ t + odds t x := by
  rw [Nat.mul_comm 2396860564955]
  exact Arc.splice grid forward floor loop ht hx

#print axioms cycle_bound
end Collatz.Composite

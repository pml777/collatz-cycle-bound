import Joined.Orbit
import Joined.Polynomial
import Joined.Projection

/-! Forward tests, their finite masks and jumps, and the join at the endpoint. -/

namespace Collatz.Composite.Arc
noncomputable section
set_option autoImplicit false
open Function
variable {x y i t q h a n j v r ℓ D W K L U m N : ℕ} {b : ℕ → ℕ}

variable {c e f : ℕ}

/-- The mask addressed by one residue s modulo 2U. The extra odd
    multiples of 3 at level zero are intentional. -/
def Mask (U m ℓ s : ℕ) : Prop :=
  let v := 3^ℓ*s
  v/U % 2 = 1 ∧ (ℓ = 0 ∨ v/U % 3 ≠ 0) ∧ 3*(v%U + 3^ℓ*m) < U

theorem short_address (up : 0 < U) (c e : ℕ) :
    e*c%U = e*(c%(2*U))%U ∧
    e*c/U = e*(c%(2*U))/U + 2*e*(c/(2*U)) := by
  have eq : e*c = e*(c%(2*U)) + U*(2*e*(c/(2*U))) := by
    calc
      _ = e * (c%(2*U) + 2*U*(c/(2*U))) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [eq, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ up]
  exact ⟨rfl,rfl⟩

theorem full_address (up : 0 < U)
    (hf : f < U) (eq : 3^ℓ*c = U*x + f) :
    3^ℓ*c/U = x ∧ 3^ℓ*c%U = f := by
  rw [eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hf, Nat.add_comm,
      Nat.add_mul_div_left _ _ up, Nat.div_eq_of_lt hf, zero_add]
  exact ⟨rfl,rfl⟩

theorem mask_covers (up : 0 < U)
    (hf : f < U) (eq : 3^ℓ*c = U*x + f)
    (unit : x%6=1 ∨ x%6=5) (strip : 3*(f+3^ℓ*m)<U) :
    Mask U m ℓ (c%(2*U)) := by
  obtain ⟨d,r⟩ := full_address up hf eq
  obtain ⟨rem,div⟩ := short_address up c (3^ℓ)
  rw [d, mul_assoc 2] at div
  rw [r] at rem
  unfold Mask
  dsimp only
  refine ⟨by omega,?_,by rw [← rem]; exact strip⟩
  rcases ℓ with _ | ℓ
  · exact Or.inl rfl
  · right
    have shift : 2*(3^(ℓ+1)*(c/(2*U)))=6*(3^ℓ*(c/(2*U))) := by
      rw [pow_succ']
      ring
    rw [shift] at div
    omega

/-- The scan can safely take the full quotient only after reading the mask. -/
def MaskScan (D U K m N c : ℕ) : Prop :=
  ∀ ℓ < K, Mask U m ℓ (c%(2*U)) → D ≤ 3^ℓ*c/U → Drops D N (3^ℓ*c/U)

/-- The resulting implication has precisely the arguments of (S4). -/
theorem mask_implies_test (up : 0 < U) (pass : MaskScan D U K m N c) :
    ∀ ℓ < K, ∀ x ≥ D, ∀ f < U, 3^ℓ*c = U*x + f →
        (x%6=1 ∨ x%6=5) → 3*(f+3^ℓ*m)<U → Drops D N x := by
  intro ℓ low x hx f hf eq unit strip
  have h := pass ℓ low (mask_covers up hf eq unit strip)
  rw [(full_address up hf eq).1] at h
  exact h hx

theorem step_integer (g : ℕ) (u : g=1 ∨ g=3) (z : ℕ) :
    g*z ≤ 2*((z+1)/2 + if g=3 then z else 0) ∧
    2*((z+1)/2 + if g=3 then z else 0) < g*z+2 := by
  rcases u with rfl | rfl <;> norm_num <;> omega

end
end Collatz.Composite.Arc

namespace Collatz.Composite.Arc
noncomputable section
set_option autoImplicit false
open Function
variable {x y i t q h a n j v r ℓ D W K L U m N : ℕ} {b : ℕ → ℕ}

/-- One step consumes the low bit, leaving the lift multiplied by 1 or 3. -/
theorem lift_one (r w : ℕ) :
    T (r+2*w) = T r + 3^(r%2)*w := by
  rcases Nat.mod_two_eq_zero_or_one r with h|h
  · have g : (r+2*w)%2=0 := by omega
    rw [T,T,if_pos g,if_pos h,h,pow_zero,one_mul]
    omega
  · have g : (r+2*w)%2≠0 := by omega
    rw [T,T,if_neg g,if_neg (by omega),h,pow_one]
    omega

theorem lift_jump (r J w : ℕ) :
    T^[J] (r+2^J*w) = T^[J] r + 3^(odds J r)*w := by
  induction J generalizing r w with
  | zero => simp [odds]
  | succ J ih =>
    rw [pow_succ', mul_assoc,iterate_succ_apply,iterate_succ_apply,
        lift_one,odds,pow_add]
    rw [show 3^(r%2)*(2^J*w) = 2^J*(3^(r%2)*w) by ring,ih]
    ring

def jump (J x : ℕ) : ℕ :=
  (x / 2^J)*3^(odds J (x % 2^J)) + T^[J] (x % 2^J)

theorem jump_exact (J x : ℕ) : jump J x = T^[J] x := by
  have t := lift_jump (x%2^J) J (x/2^J)
  rw [Nat.mod_add_div] at t
  rw [t]
  unfold jump
  ring

theorem jump_many (J n x : ℕ) : (jump J)^[n] x = T^[n*J] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', jump_exact, ih, Nat.succ_mul, Nat.add_comm,
      iterate_add_apply]

/-- Every checked jump below the floor, or a full-precision fallback
    below it, suffices. No first-hit assertion. -/
def Witness (D N J x : ℕ) : Prop :=
  (∃ n, n*J ≤ N ∧ (jump J)^[n] x < D) ∨ Drops D N x

theorem witness_sound (J : ℕ) (w : Witness D N J x) : Drops D N x := by
  rcases w with ⟨n,lim,low⟩|d
  · rw [jump_many] at low
    exact ⟨n*J,lim,low⟩
  · exact d

theorem jump_width (x a b : ℕ) (guard : x < 2^119)
    (low : a ≤ 531441) (high : b ≤ 531441) :
    x / (2^12) * a + b < 2^127 := by
  have d : x / (2^12) < 2^107 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^12)).2 (by exact guard)
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul d.le low) high) (by decide)

theorem launch_width {c : ℕ} (hc : c < 3*2^71*2^15) (low : ℓ < 7) :
    3^ℓ*c < 2^98 ∧ 3^ℓ*c/(2^15) < 2^119 := by
  have z : 3^ℓ*c < 2^98 := by
    have d := Nat.pow_le_pow_right (by decide : 0<3) (show ℓ ≤ 6 by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul d hc.le) (by decide)
  exact ⟨z, (Nat.div_le_self _ _).trans_lt (z.trans (by decide))⟩

theorem jumps_to_slots {c J : ℕ}
    (seen : ∀ ℓ < K, Mask U m ℓ (c%(2*U)) →
              D ≤ 3^ℓ*c/U → Witness D N J (3^ℓ*c/U)) :
    MaskScan D U K m N c :=
  fun ℓ low mask high => witness_sound J (seen ℓ low mask high)

end
end Collatz.Composite.Arc

namespace Collatz.Composite.Arc
noncomputable section
set_option autoImplicit false
open Function
variable {x y i t q h a n j v r ℓ D W K L U m N : ℕ} {b : ℕ → ℕ}

variable {s z J : ℕ} {c : ℕ → ℕ → ℕ}

def update (q h m i c : ℕ) : ℕ :=
  (c+m+1)/2 + if ang q h i < h then c+m else 0

def atDate (c : ℕ → ℕ → ℕ) (s i : ℕ) := c (i/s) (i%s)

/-- Mathematical interface to the native computation. Every named piece
    must satisfy its own recurrence, band, tests and join. -/
structure Pieces (D U K m N q h s z J : ℕ) (c : ℕ → ℕ → ℕ) : Prop where
  entry : c 0 0 = D*U
  finish : c z 0 < 3*D*U
  band : ∀ b < z, ∀ j < s, c b j < 3*D*U
  step : ∀ b < z, ∀ j < s, c b (j+1) = update q h m (s*b+j) (c b j)
  join : ∀ b < z, c b s ≤ c (b+1) 0
  checks : ∀ b < z, ∀ j < s, ∀ ℓ < K,
    Mask U m ℓ (c b j%(2*U)) →
    D ≤ 3^ℓ*c b j/U → Witness D N J (3^ℓ*c b j/U)

theorem at_offset (hs : 0 < s) (c : ℕ → ℕ → ℕ) (i : ℕ) (hj : j < s) :
    atDate c s (s*i+j) = c i j := by
  rw [atDate,add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hj,
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

theorem at_start (hs : 0 < s) (c : ℕ → ℕ → ℕ) (i : ℕ) :
    atDate c s (s*i) = c i 0 := by
  simpa only [add_zero] using at_offset hs c i (j:=0) hs

theorem decompose (hs : 0 < s) (hi : i < s*z) :
    ∃ b < z, ∃ j < s, i=s*b+j :=
  ⟨i/s, (Nat.div_lt_iff_lt_mul hs).2 (by rwa [mul_comm z]),
   i%s,Nat.mod_lt _ hs,(Nat.div_add_mod i s).symm⟩

theorem advance (p : Pieces D U K m N q h s z J c)
    (hs : 0 < s) (hi : i < s*z) :
    update q h m i (atDate c s i) ≤ atDate c s (i+1) := by
  obtain ⟨b,hb,j,hj,rfl⟩ := decompose hs hi
  rw [at_offset hs c b hj, ← p.step b hb j hj, add_assoc]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj) with eq|lt
  · rw [show j+1=s from eq, ← Nat.mul_succ, at_start hs]
    exact p.join b hb
  · rw [at_offset hs c b lt]

theorem link_update (hh : h < q) (i m c : ℕ) :
    3^(revs q h (i+1) - revs q h i) * (c + m) ≤ 2*update q h m i c := by
  rw [(ang_shift hh i).2, Nat.add_sub_cancel_left, update, wrap]
  by_cases f : ang q h i < h
  · rw [if_pos f,if_pos f,pow_one]
    omega
  · rw [if_neg f,if_neg f,pow_zero,one_mul]
    omega

theorem pieces_to_segment (p : Pieces D U K m N q h s z J c)
    (hs : 0 < s) (up : 0 < U) (hh : h < q) (big : U ≤ 3^(K+1)*m) :
    Segment D U K N (s*z) q h (atDate c s) (fun _ => m) where
  up := up
  first := by simp only [atDate,Nat.zero_div,Nat.zero_mod,p.entry]
  band := by
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with eq|u
    · rw [show i+1=s*z from eq, at_start hs]
      exact p.finish
    obtain ⟨b,hb,j,hj,id⟩ := decompose hs u
    rw [show i+1 = s*b+j from id, at_offset hs c b hj]
    exact p.band b hb j hj
  link := by
    intro i hi
    have r := (link_update hh i m (atDate c s i)).trans
      (Nat.mul_le_mul_left 2 (advance p hs hi))
    rw [(ang_shift hh i).2, Nat.add_sub_cancel_left] at r
    exact r
  large := fun _ _ => big
  check := by
    intro i hi
    obtain ⟨b,hb,j,hj,rfl⟩ := decompose hs hi
    rw [at_offset hs c b hj]
    exact mask_implies_test up (jumps_to_slots (p.checks b hb j hj))

#print axioms at_offset
#print axioms at_start
#print axioms decompose
#print axioms advance
#print axioms link_update
#print axioms pieces_to_segment
end
end Collatz.Composite.Arc

namespace Collatz.Composite.Arc
noncomputable section
set_option autoImplicit false
open Function
variable {x y i t q h a n j v r ℓ D W K L U m N : ℕ} {b : ℕ → ℕ}

def lastSlot : ℕ := 1752228053763
def lastAnchor : ℕ := 161985419971789598399608302
def spare : ℕ := 14368410826058051477747630080

theorem start_row : printed 0 = 4*2^71*2^52 := by decide +kernel

/- Descending factorials keep the evaluation cost polynomial in
    the bit length at this fixed interpolation degree. -/
set_option maxHeartbeats 2000000 in
theorem old_terminal : printed lastSlot = 89052426394581119157173744248410826107 := by
  simp only [printed,approx,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem reach_exact :
    4*2^52*lastAnchor + 2^52*2^15 + spare = 2^15*printed lastSlot := by
  rw [old_terminal]
  decide +kernel

theorem reach : 4*2^52*lastAnchor + 2^52*2^15 ≤ 2^15*printed lastSlot :=
  le_trans (Nat.le_add_right _ _) reach_exact.le

theorem balance : (2^28 * 8192 + 1599910859359) * h₂ + 1 = q₂ * 2396860564955 := by
  decide +kernel

theorem next_det : 3798934114911*H = 2396860564955*P + 1 := by decide +kernel

end
end Collatz.Composite.Arc

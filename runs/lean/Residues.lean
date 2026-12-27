import Std

/-! Arithmetic of the interval and word filters in section 3.
    These lemmas do not assert that a native program visited an entry,
    or that it computed its input words correctly. -/

namespace Residues

/-- After an analytic prefix, stride by width and shorten the last block.
    This covers every positive opening length through N. -/
theorem opening {N r first width : Nat} (hr : r ≤ N) (hw : 0 < width)
    (h : first ≤ r) :
    ∃ i j, first + i*width ≤ N ∧
      j ≤ min (width-1) (N-(first+i*width)) ∧ first + i*width + j = r := by
  refine ⟨(r-first)/width, (r-first)%width, ?_⟩
  have eq := Nat.div_add_mod (r-first) width
  rw [Nat.mul_comm width] at eq
  have lt := Nat.mod_lt (r-first) hw
  omega

/-- Disjoint integer halves cover the block without a missed endpoint. -/
theorem halve {lo hi r : Nat} (h : lo ≤ r) (g : r ≤ hi) :
    (lo ≤ r ∧ r ≤ (lo+hi)/2) ∨ ((lo+hi)/2+1 ≤ r ∧ r ≤ hi) := by omega

/-- A scaled exact sum in the first half of a bin can only give a
    shifted word in the entire closed bin. Here d is a common denominator,
    z is the numerator of the exact scaled sum reduced modulo B, and n is
    the multiple of B used to unwrap the computed words.
    The two inequalities express aggregate unshifted error in (-3,1]. -/
theorem shifted {B tau l r d z n : Nat} (hd : 0 < d) (wide : 6 ≤ tau)
    (hit : 2*z ≤ tau*d)
    (lo : n*B*d + z < (l+r+3)*d)
    (hi : (l+r)*d ≤ n*B*d + z + d) :
    n*B ≤ l+r+2 ∧ l+r+2 ≤ n*B+tau := by
  have lo' := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ z) lo)
  have size := Nat.mul_le_mul_right d wide
  have hh : (l+r+2)*d ≤ (n*B+tau)*d := by
    rw [Nat.add_mul (l+r), Nat.add_mul (n*B)]
    omega
  have hi' := Nat.le_of_mul_le_mul_right hh hd
  omega

/-- Dividing a circular interval of length tau into bins of width tau
    needs only the two endpoint keys, even when the last word wraps. -/
theorem twoKeys {tau count start x : Nat} (ht : 0 < tau) (hx : x ≤ tau) :
    let B := tau*count
    (start+x)%B/tau = start%B/tau ∨
    (start+x)%B/tau = (start+tau)%B/tau := by
  dsimp only
  simp only [Nat.mod_mul_right_div_self]
  have low : start/tau ≤ (start+x)/tau :=
    (Nat.le_div_iff_mul_le ht).2 (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_add_right _ _))
  have up : (start+x)/tau ≤ (start+tau)/tau :=
    (Nat.le_div_iff_mul_le ht).2 (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.add_le_add_left hx _))
  have edge := Nat.add_div_right start ht
  rcases (show (start+x)/tau = start/tau ∨ (start+x)/tau = (start+tau)/tau by omega) with e | e
  · exact Or.inl (congrArg (· % count) e)
  · exact Or.inr (congrArg (· % count) e)

/-- If both tested keys miss, the pair cannot meet the exact inequality.
    Start = 2*B-l-2 is the nonnegative representative before reduction. -/
theorem exclude {B tau count l r d z n : Nat} (hb : B = tau*count)
    (hl : l+2 ≤ 2*B) (hr : r < B) (hd : 0 < d) (wide : 6 ≤ tau)
    (lo : n*B*d + z < (l+r+3)*d) (hi : (l+r)*d ≤ n*B*d + z + d)
    (left : r/tau ≠ (2*B-l-2)%B/tau)
    (right : r/tau ≠ (2*B-l-2+tau)%B/tau) :
    tau*d < 2*z := by
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨h1,h2⟩ := shifted hd wide hit lo hi
  let x := l+r+2-n*B
  have hx : x ≤ tau := by unfold x; omega
  have lift : (2*B-l-2+x) + n*B = r+2*B := by unfold x; omega
  have recover := congrArg (· % B) lift
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr] at recover
  have bins := twoKeys (start := 2*B-l-2) (count := count) (by omega : 0 < tau) hx
  dsimp only at bins
  rw [← hb, recover] at bins
  exact bins.elim left right

#print axioms Residues.opening
#print axioms Residues.halve
#print axioms Residues.exclude
end Residues
